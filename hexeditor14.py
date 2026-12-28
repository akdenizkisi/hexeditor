import re
import os
import json
import urllib.parse
import urllib.request
import gi

gi.require_version("Gtk", "3.0")
from gi.repository import Gtk, Gdk, Pango, PangoCairo


COLOR_CONFIG_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "ct2_hex_colors.json")

DEFAULT_COLOR_RULES = [
    {"name": "Sıfır Bayt (0x00)", "start": 0x00, "end": 0x00, "rgb": [0.45, 0.48, 0.52]},
    {"name": "Sonlandırıcı (0xFF)", "start": 0xFF, "end": 0xFF, "rgb": [0.95, 0.42, 0.45]},
    {"name": "Kontrol / Komut (0xE0-0xFE)", "start": 0xE0, "end": 0xFE, "rgb": [0.98, 0.72, 0.25]},
    {"name": "Yazdırılabilir ASCII (0x20-0x7E)", "start": 0x20, "end": 0x7E, "rgb": [0.45, 0.82, 0.95]},
    {"name": "Diğer / Varsayılan (0x00-0xFF)", "start": 0x00, "end": 0xFF, "rgb": [0.85, 0.87, 0.90]},
]


def parse_hex_or_int(val, default=0) -> int:
    """AI üretimi JSON dosyalarındaki '0x18010', '$18010', '18010' veya int değerlerini güvenle çözer."""
    if isinstance(val, int):
        return max(0, val)
    if isinstance(val, str):
        s = val.strip()
        if not s:
            return default
        if s.lower().startswith("0x") or s.startswith("$"):
            return max(0, int(s.replace("0x", "").replace("0X", "").replace("$", ""), 16))
        try:
            return max(0, int(s, 16))
        except ValueError:
            return default
    return default


def normalize_bookmark_list(raw_list, max_data_len: int | None = None) -> list[dict]:
    """İçe aktarılan veya diskten okunan yer imi listesini standart iç yapıya dönüştürür."""
    if isinstance(raw_list, dict) and "bookmarks" in raw_list:
        raw_list = raw_list["bookmarks"]
    if not isinstance(raw_list, list):
        return []

    limit = (max_data_len - 1) if (max_data_len and max_data_len > 0) else None
    result = []

    for item in raw_list:
        if not isinstance(item, dict):
            continue
        start = parse_hex_or_int(item.get("start", 0))
        end = parse_hex_or_int(item.get("end", start))
        if limit is not None:
            start = min(limit, start)
            end = min(limit, end)
        if start > end:
            start, end = end, start

        stride = int(item.get("stride", 16) or 16)
        stride = max(1, min(64, stride))
        name = str(item.get("name", "")).strip() or f"Blok 0x{start:06X}"
        note = str(item.get("note", "")).strip()

        subs_clean = []
        for sub in item.get("subs", []):
            if not isinstance(sub, dict):
                continue
            s_off = parse_hex_or_int(sub.get("offset", sub.get("start", start)))
            s_end = parse_hex_or_int(sub.get("end", s_off))
            if limit is not None:
                s_off = min(limit, s_off)
                s_end = min(limit, s_end)
            if s_off > s_end:
                s_off, s_end = s_end, s_off
            s_name = str(sub.get("name", "")).strip() or f"Offset 0x{s_off:06X}"
            s_note = str(sub.get("note", "")).strip()
            subs_clean.append({
                "name": s_name,
                "offset": s_off,
                "end": s_end,
                "note": s_note,
            })

        result.append({
            "name": name,
            "start": start,
            "end": end,
            "stride": stride,
            "note": note,
            "subs": subs_clean,
        })

    return result


def serialize_bookmark_list(bookmarks: list[dict]) -> list[dict]:
    """AI agent'ların ve insanların kolayca okuyup üretebileceği sade JSON formatı üretir."""
    out = []
    for bm in bookmarks:
        subs_out = []
        for sub in bm.get("subs", []):
            subs_out.append({
                "name": sub["name"],
                "offset": f"0x{sub['offset']:06X}",
                "end": f"0x{sub.get('end', sub['offset']):06X}",
                "note": sub.get("note", ""),
            })
        out.append({
            "name": bm["name"],
            "start": f"0x{bm['start']:06X}",
            "end": f"0x{bm['end']:06X}",
            "stride": bm.get("stride", 16),
            "note": bm.get("note", ""),
            "subs": subs_out,
        })
    return out


def file_offset_to_cpu(offset: int) -> tuple[int, int]:
    """iNES dosya offset'inden (bank_no, cpu_addr) döndürür."""
    rom_no_hdr = max(0, offset - 0x10)
    bank = rom_no_hdr // 0x2000
    off_in_bank = rom_no_hdr % 0x2000
    if bank == 0x0C:
        base = 0x8000
    elif bank == 0x1E:
        base = 0xC000
    else:
        base = 0xA000
    return bank, base + off_in_bank


def cpu_to_file_offset(cpu_addr: int, current_offset: int) -> int:
    """16-bit NES CPU adresini mevcut banka bağlamına göre iNES dosya offset'ine çevirir."""
    cur_bank, _ = file_offset_to_cpu(current_offset)
    if 0x8000 <= cpu_addr <= 0x9FFF:
        target_bank = 0x0C
    elif 0xC000 <= cpu_addr <= 0xDFFF:
        target_bank = 0x1E
    else:
        target_bank = cur_bank if cur_bank not in (0x0C, 0x1E) else 0x0D
    return 0x10 + (target_bank * 0x2000) + (cpu_addr & 0x1FFF)


class HexDocument:
    MAX_UNDO = 120

    def __init__(self, filepath=None):
        self.filepath = filepath
        self.title = os.path.basename(filepath) if filepath else "Yeni ROM"
        if filepath and os.path.exists(filepath):
            with open(filepath, "rb") as f:
                self.data = bytearray(f.read())
        else:
            self.data = bytearray(256)

        self.cursor = 0
        self.sel_anchor = None
        self.nibble_low = False
        self.dec_buffer = ""
        self.modified = False

        # Hiyerarşik Yer İmleri
        self.bookmarks = self.load_bookmarks()

        self.undo_stack = []
        self.redo_stack = []

    def _bookmark_file_path(self):
        if self.filepath:
            return f"{self.filepath}.bookmarks.json"
        return None

    def load_bookmarks(self):
        bm_path = self._bookmark_file_path()
        if bm_path and os.path.exists(bm_path):
            try:
                with open(bm_path, "r", encoding="utf-8") as f:
                    loaded = json.load(f)
                return normalize_bookmark_list(loaded, len(self.data))
            except Exception:
                pass
        return []

    def save_bookmarks(self):
        bm_path = self._bookmark_file_path()
        if not bm_path:
            return
        try:
            with open(bm_path, "w", encoding="utf-8") as f:
                json.dump(serialize_bookmark_list(self.bookmarks), f, indent=2, ensure_ascii=False)
        except Exception:
            pass

    def clear_input_buffers(self):
        self.nibble_low = False
        self.dec_buffer = ""

    def push_undo(self):
        self.undo_stack.append((bytearray(self.data), self.cursor, self.sel_anchor))
        if len(self.undo_stack) > self.MAX_UNDO:
            self.undo_stack.pop(0)
        self.redo_stack.clear()

    def undo(self):
        if not self.undo_stack:
            return False
        self.redo_stack.append((bytearray(self.data), self.cursor, self.sel_anchor))
        self.data, self.cursor, self.sel_anchor = self.undo_stack.pop()
        self.clear_input_buffers()
        self.modified = True
        return True

    def redo(self):
        if not self.redo_stack:
            return False
        self.undo_stack.append((bytearray(self.data), self.cursor, self.sel_anchor))
        self.data, self.cursor, self.sel_anchor = self.redo_stack.pop()
        self.clear_input_buffers()
        self.modified = True
        return True

    def selection_range(self):
        if self.sel_anchor is None:
            return (self.cursor, self.cursor)
        return (min(self.cursor, self.sel_anchor), max(self.cursor, self.sel_anchor))


class HexCanvas(Gtk.DrawingArea):
    DEFAULT_BYTES_PER_ROW = 16
    HEADER_HEIGHT = 24

    def __init__(self, doc: HexDocument, app_window):
        super().__init__()
        self.doc = doc
        self.win = app_window
        self.show_decimal = False
        self.le16_mode = False
        self.edit_pane = "hex"
        self.row_height = 22
        self.char_width = 9.6
        self.scroll_row = 0

        # Blok içi tablo görünümü parametreleri
        self.table_block = None  # {"name": str, "start": int, "end": int, "stride": int} veya None

        self.vadj = Gtk.Adjustment(value=0, lower=0, upper=1, step_increment=1, page_increment=16, page_size=16)
        self._syncing_adj = False
        self.vadj.connect("value-changed", self.on_vadj_changed)

        self.set_can_focus(True)
        self.add_events(
            Gdk.EventMask.BUTTON_PRESS_MASK
            | Gdk.EventMask.BUTTON_MOTION_MASK
            | Gdk.EventMask.SCROLL_MASK
            | Gdk.EventMask.KEY_PRESS_MASK
            | Gdk.EventMask.FOCUS_CHANGE_MASK
        )
        self.connect("draw", self.on_draw)
        self.connect("button-press-event", self.on_button_press)
        self.connect("motion-notify-event", self.on_motion)
        self.connect("scroll-event", self.on_scroll)
        self.connect("key-press-event", self.on_key_press)
        self.connect("focus-in-event", self.on_focus_in)

    def grid_geometry(self) -> tuple[int, int]:
        """(base_origin, bytes_per_row) döndürür. Tablo modunda blok başlangıcına hizalar."""
        if self.table_block is not None:
            stride = max(1, min(64, int(self.table_block.get("stride", 16))))
            origin = max(0, min(len(self.doc.data) - 1, int(self.table_block["start"])))
            return origin, stride
        return 0, self.DEFAULT_BYTES_PER_ROW

    def addr_to_row_col(self, addr: int) -> tuple[int, int]:
        origin, bpr = self.grid_geometry()
        rel = max(0, addr - origin)
        return rel // bpr, rel % bpr

    def row_col_to_addr(self, row: int, col: int) -> int:
        origin, bpr = self.grid_geometry()
        return origin + row * bpr + col

    def total_rows(self) -> int:
        origin, bpr = self.grid_geometry()
        rem = max(1, len(self.doc.data) - origin)
        return max(1, (rem + bpr - 1) // bpr)

    def on_focus_in(self, widget, event):
        self.win.active_canvas_override = self
        self.win.update_status(self)
        self.win.refresh_bookmark_panel()
        return False

    def on_vadj_changed(self, adj):
        if self._syncing_adj:
            return
        self.scroll_row = int(adj.get_value())
        self.win.sync_split_from(self, sync_cursor=False)
        self.queue_draw()

    def update_scrollbar(self, visible_rows):
        total = self.total_rows()
        self._syncing_adj = True
        self.vadj.set_lower(0)
        self.vadj.set_upper(max(total, visible_rows))
        self.vadj.set_page_size(max(1, visible_rows))
        self.vadj.set_page_increment(max(1, visible_rows - 2))
        self.vadj.set_value(self.scroll_row)
        self._syncing_adj = False

    def decode_char(self, val):
        if self.win.tbl_map:
            mapped = self.win.tbl_map.get(val)
            if mapped is not None:
                return mapped if len(mapped) == 1 else "▪"
            return "."
        return chr(val) if 0x20 <= val <= 0x7E else "."

    def layout_metrics(self):
        _, bpr = self.grid_geometry()
        cw = self.char_width
        x_offset = 12
        prefix_chars = 14 if self.table_block is not None else 9
        x_hex = x_offset + cw * prefix_chars
        group_gaps = (bpr - 1) // 8
        hex_width = cw * (bpr * 3 + group_gaps)
        x_dec = x_hex + hex_width + cw * 2
        if self.show_decimal:
            if self.le16_mode:
                word_count = (bpr + 1) // 2
                dec_width = cw * (word_count * 6 + 2)
            else:
                dec_width = cw * (bpr * 4 + 2)
        else:
            dec_width = 0
        x_ansi = x_dec + dec_width
        return cw, x_offset, x_hex, x_dec, x_ansi

    def on_draw(self, widget, cr):
        alloc = self.get_allocation()
        cr.set_source_rgb(0.11, 0.12, 0.14)
        cr.rectangle(0, 0, alloc.width, alloc.height)
        cr.fill()

        layout = PangoCairo.create_layout(cr)
        font_desc = Pango.FontDescription("Monospace 11")
        layout.set_font_description(font_desc)
        _, logical = layout.get_pixel_extents()
        self.char_width = logical.width if logical.width > 0 else 9.6
        self.row_height = max(20, logical.height + 4)

        origin, bpr = self.grid_geometry()
        cw, x_offset, x_hex, x_dec, x_ansi = self.layout_metrics()
        body_height = max(1, alloc.height - self.HEADER_HEIGHT)
        visible_rows = (body_height // self.row_height) + 1
        self.update_scrollbar(max(1, body_height // self.row_height))

        # Üst Sütun Başlığı Şeridi
        cr.set_source_rgb(0.15, 0.17, 0.20)
        cr.rectangle(0, 0, alloc.width, self.HEADER_HEIGHT)
        cr.fill()

        if self.win.is_split_active() and self.has_focus():
            cr.set_source_rgb(0.20, 0.55, 0.95)
            cr.rectangle(0, 0, alloc.width, 2)
            cr.fill()

        cr.set_source_rgb(0.50, 0.58, 0.68)
        hdr_off_lbl = f"REC / OFFSET" if self.table_block is not None else "OFFSET"
        self._draw_text(cr, layout, hdr_off_lbl, x_offset, 3)

        _, cur_col = self.addr_to_row_col(self.doc.cursor)
        for col in range(bpr):
            extra_gap = (col // 8) * cw
            bx = x_hex + col * 3 * cw + extra_gap
            if col == cur_col:
                cr.set_source_rgb(0.40, 0.78, 1.0)
            else:
                cr.set_source_rgb(0.50, 0.58, 0.68)
            col_lbl = f"+{col:02X}" if self.table_block is not None else f"{col:02X}"
            self._draw_text(cr, layout, col_lbl, bx, 3)

        if self.show_decimal:
            cr.set_source_rgb(0.52, 0.75, 0.58)
            hdr_dec = "LE16 (0-65535)" if self.le16_mode else "DEC (0-255)"
            self._draw_text(cr, layout, hdr_dec, x_dec, 3)

        cr.set_source_rgb(0.50, 0.58, 0.68)
        self._draw_text(cr, layout, self.win.tbl_name, x_ansi, 3)

        cr.set_source_rgb(0.22, 0.25, 0.30)
        cr.rectangle(0, self.HEADER_HEIGHT - 1, alloc.width, 1)
        cr.fill()

        sel_start, sel_end = self.doc.selection_range()
        other_data = self.win.get_diff_peer_data(self)

        main_bm_starts = set()
        sub_bm_offsets = set()
        for bm in self.doc.bookmarks:
            main_bm_starts.add(bm["start"])
            for sub in bm.get("subs", []):
                sub_bm_offsets.add(sub["offset"])

        cur_row_idx, _ = self.addr_to_row_col(self.doc.cursor)
        tbl_end = self.table_block["end"] if self.table_block is not None else None

        for r in range(visible_rows):
            row_idx = self.scroll_row + r
            base_addr = origin + row_idx * bpr
            if base_addr >= len(self.doc.data):
                break

            y = self.HEADER_HEIGHT + r * self.row_height + 3

            if cur_row_idx == row_idx:
                cr.set_source_rgb(0.14, 0.16, 0.19)
                cr.rectangle(0, y - 2, alloc.width, self.row_height)
                cr.fill()

            if self.table_block is not None:
                in_block_row = base_addr <= tbl_end
                cr.set_source_rgb(0.45, 0.80, 0.62) if in_block_row else cr.set_source_rgb(0.38, 0.42, 0.48)
                self._draw_text(cr, layout, f"R{row_idx:03d}|{base_addr:06X}:", x_offset, y)
            else:
                cr.set_source_rgb(0.55, 0.62, 0.70)
                self._draw_text(cr, layout, f"{base_addr:06X}:", x_offset, y)

            for col in range(bpr):
                addr = base_addr + col
                if addr >= len(self.doc.data):
                    break

                val = self.doc.data[addr]
                extra_gap = (col // 8) * cw
                bx = x_hex + col * 3 * cw + extra_gap
                ax = x_ansi + col * cw
                out_of_block = (tbl_end is not None) and (addr > tbl_end)

                is_diff = False
                if other_data is not None:
                    if addr >= len(other_data) or other_data[addr] != val:
                        is_diff = True

                is_le16_pair = (
                    self.show_decimal
                    and self.le16_mode
                    and self.edit_pane == "dec"
                    and addr == self.doc.cursor + 1
                )

                if sel_start <= addr <= sel_end or is_le16_pair:
                    if addr == self.doc.cursor:
                        if self.edit_pane == "hex":
                            cr.set_source_rgb(0.20, 0.48, 0.85)
                        else:
                            cr.set_source_rgb(0.22, 0.36, 0.55)
                    elif is_le16_pair:
                        cr.set_source_rgb(0.18, 0.30, 0.46)
                    else:
                        cr.set_source_rgb(0.22, 0.30, 0.42)
                    cr.rectangle(bx - 2, y - 2, cw * 2 + 4, self.row_height - 2)
                    cr.fill()
                    cr.rectangle(ax - 1, y - 2, cw + 2, self.row_height - 2)
                    cr.fill()
                elif is_diff:
                    cr.set_source_rgb(0.45, 0.16, 0.20)
                    cr.rectangle(bx - 2, y - 2, cw * 2 + 4, self.row_height - 2)
                    cr.fill()
                    cr.rectangle(ax - 1, y - 2, cw + 2, self.row_height - 2)
                    cr.fill()

                if is_diff and sel_start <= addr <= sel_end:
                    cr.set_source_rgb(0.98, 0.35, 0.40)
                    cr.rectangle(bx - 2, y + self.row_height - 6, cw * 2 + 4, 2)
                    cr.fill()

                if addr in main_bm_starts:
                    cr.set_source_rgb(0.25, 0.92, 0.58)
                    cr.rectangle(bx - 2, y - 2, cw * 2 + 4, 2)
                    cr.fill()
                elif addr in sub_bm_offsets:
                    cr.set_source_rgb(0.98, 0.65, 0.20)
                    cr.rectangle(bx - 2, y - 2, cw * 2 + 4, 2)
                    cr.fill()

                r_c, g_c, b_c = self.win.byte_color_lut[val]
                if out_of_block:
                    r_c, g_c, b_c = r_c * 0.45, g_c * 0.45, b_c * 0.45
                cr.set_source_rgb(r_c, g_c, b_c)
                self._draw_text(cr, layout, f"{val:02X}", bx, y)

                ch = self.decode_char(val)
                if out_of_block:
                    cr.set_source_rgb(0.40, 0.42, 0.45)
                elif self.win.tbl_map and val in self.win.tbl_map:
                    cr.set_source_rgb(0.55, 0.92, 0.68)
                else:
                    cr.set_source_rgb(0.88, 0.88, 0.88)
                self._draw_text(cr, layout, ch, ax, y)

            if self.show_decimal:
                if self.le16_mode:
                    word_count = (bpr + 1) // 2
                    for word_idx in range(word_count):
                        addr = base_addr + word_idx * 2
                        if addr >= len(self.doc.data):
                            break
                        lo = self.doc.data[addr]
                        hi = self.doc.data[addr + 1] if (addr + 1) < len(self.doc.data) else 0
                        val16 = lo | (hi << 8)
                        dx = x_dec + word_idx * 6 * cw

                        is_cur_word = (addr == self.doc.cursor) or (
                            self.edit_pane == "hex" and (addr + 1) == self.doc.cursor
                        )
                        if is_cur_word:
                            if self.edit_pane == "dec":
                                cr.set_source_rgb(0.18, 0.56, 0.34)
                            else:
                                cr.set_source_rgb(0.20, 0.34, 0.28)
                            cr.rectangle(dx - 2, y - 2, cw * 5 + 4, self.row_height - 2)
                            cr.fill()

                        if self.edit_pane == "dec" and addr == self.doc.cursor and self.doc.dec_buffer:
                            disp = self.doc.dec_buffer.rjust(5, "_")
                            cr.set_source_rgb(1.0, 0.95, 0.55)
                        else:
                            disp = f"{val16:05d}"
                            cr.set_source_rgb(0.65, 0.86, 0.70)
                        self._draw_text(cr, layout, disp, dx, y)
                else:
                    for col in range(bpr):
                        addr = base_addr + col
                        if addr >= len(self.doc.data):
                            break
                        val = self.doc.data[addr]
                        dx = x_dec + col * 4 * cw

                        if sel_start <= addr <= sel_end:
                            if addr == self.doc.cursor and self.edit_pane == "dec":
                                cr.set_source_rgb(0.18, 0.56, 0.34)
                            elif addr == self.doc.cursor:
                                cr.set_source_rgb(0.20, 0.34, 0.28)
                            else:
                                cr.set_source_rgb(0.22, 0.30, 0.42)
                            cr.rectangle(dx - 2, y - 2, cw * 3 + 4, self.row_height - 2)
                            cr.fill()

                        if self.edit_pane == "dec" and addr == self.doc.cursor and self.doc.dec_buffer:
                            disp = self.doc.dec_buffer.rjust(3, "_")
                            cr.set_source_rgb(1.0, 0.95, 0.55)
                        else:
                            disp = f"{val:03d}"
                            cr.set_source_rgb(0.65, 0.78, 0.65)
                        self._draw_text(cr, layout, disp, dx, y)

        if self == self.win.current_canvas():
            self.win.update_status(self)

    def _draw_text(self, cr, layout, text, x, y):
        layout.set_text(text, -1)
        cr.move_to(x, y)
        PangoCairo.show_layout(cr, layout)

    def hit_test(self, x, y):
        _, bpr = self.grid_geometry()
        cw, x_offset, x_hex, x_dec, x_ansi = self.layout_metrics()
        eff_y = max(0, y - self.HEADER_HEIGHT)
        row = self.scroll_row + int(eff_y // self.row_height)
        pane = "hex"
        col = 0

        if x >= x_ansi:
            pane = "hex"
            col = int((x - x_ansi) // cw)
        elif self.show_decimal and x_dec <= x < x_ansi:
            pane = "dec"
            if self.le16_mode:
                word_idx = int((x - x_dec) // (6 * cw))
                word_count = (bpr + 1) // 2
                word_idx = max(0, min(word_count - 1, word_idx))
                col = word_idx * 2
            else:
                col = int((x - x_dec) // (4 * cw))
        else:
            pane = "hex"
            rel_x = max(0, x - x_hex)
            group_span = 8 * 3 * cw + cw
            group_idx = int(rel_x // group_span)
            rem_in_group = rel_x - group_idx * group_span
            col = group_idx * 8 + int(rem_in_group // (3 * cw))

        col = max(0, min(bpr - 1, col))
        addr = self.row_col_to_addr(row, col)
        addr = max(0, min(len(self.doc.data) - 1, addr))
        return addr, pane

    def on_button_press(self, widget, event):
        self.grab_focus()
        if len(self.doc.data) == 0:
            return

        if event.button == 1:
            addr, pane = self.hit_test(event.x, event.y)
            self.edit_pane = pane
            if event.state & Gdk.ModifierType.SHIFT_MASK:
                if self.doc.sel_anchor is None:
                    self.doc.sel_anchor = self.doc.cursor
            else:
                self.doc.sel_anchor = addr
            self.doc.cursor = addr
            self.doc.clear_input_buffers()
            self.win.sync_split_from(self, sync_cursor=True)
            self.queue_draw()

        elif event.button == 3:
            addr, pane = self.hit_test(event.x, event.y)
            sel_start, sel_end = self.doc.selection_range()
            if not (sel_start <= addr <= sel_end):
                self.edit_pane = pane
                self.doc.cursor = addr
                self.doc.sel_anchor = addr
                self.doc.clear_input_buffers()
                self.queue_draw()
            self.show_context_menu(event)

    def show_context_menu(self, event):
        menu = Gtk.Menu()

        items = [
            ("Ana-Bookmark (Blok) Ekle...", self.win.add_main_bookmark_dialog),
            ("Sub-Bookmark (Alt Offset) Ekle...", self.win.add_sub_bookmark_dialog),
            None,
            ("Kopyala (Hex)  [Ctrl+C]", self.copy_hex),
            ("Kopyala (Decimal)  [Ctrl+Shift+C]", self.copy_decimal),
            ("Yapıştır - Insert  [Ctrl+V]", self.paste_insert),
            ("Yapıştır - Overwrite  [Ctrl+B]", self.paste_overwrite),
            ("Seçimi Doldur...  [Ctrl+R]", self.win.open_fill_dialog),
            ("Seçimi Sıfırla (0x00)  [Del]", self.zero_selection),
            None,
            ("Geri Al  [Ctrl+Z]", self.perform_undo),
            ("Yinele  [Ctrl+Y]", self.perform_redo),
            None,
            ("Offset / CPU Adresine Git...  [Ctrl+G]", self.win.open_goto_dialog),
            ("Bul...  [Ctrl+F]", self.win.open_find_dialog),
            ("Sonrakini Bul  [F3]", self.win.find_next),
            ("A → B Ara...  [Ctrl+Shift+F]", self.win.open_diff_match_dialog),
            ("Sonraki A → B  [Shift+F3]", self.win.find_next_diff_match),
            None,
            ("Sonraki Farka Git (Diff)  [F8]", self.win.jump_next_diff),
        ]

        for entry in items:
            if entry is None:
                menu.append(Gtk.SeparatorMenuItem())
            else:
                label, callback = entry
                mi = Gtk.MenuItem(label=label)
                mi.connect("activate", lambda _, cb=callback: cb())
                menu.append(mi)

        menu.show_all()
        menu.popup_at_pointer(event)

    def on_motion(self, widget, event):
        if event.state & Gdk.ModifierType.BUTTON1_MASK and len(self.doc.data) > 0:
            addr, _ = self.hit_test(event.x, event.y)
            self.doc.cursor = addr
            self.queue_draw()

    def on_scroll(self, widget, event):
        step = 3
        if event.direction == Gdk.ScrollDirection.UP:
            self.scroll_row = max(0, self.scroll_row - step)
        elif event.direction == Gdk.ScrollDirection.DOWN:
            self.scroll_row = min(max(0, self.total_rows() - 5), self.scroll_row + step)
        self.win.sync_split_from(self, sync_cursor=False)
        self.queue_draw()

    def ensure_cursor_visible(self):
        alloc = self.get_allocation()
        body_h = max(1, alloc.height - self.HEADER_HEIGHT)
        vis_rows = max(1, body_h // self.row_height)
        cur_row, _ = self.addr_to_row_col(self.doc.cursor)
        if cur_row < self.scroll_row:
            self.scroll_row = cur_row
        elif cur_row >= self.scroll_row + vis_rows - 1:
            self.scroll_row = max(0, cur_row - vis_rows + 2)

    def zero_selection(self):
        if len(self.doc.data) == 0:
            return
        start, end = self.doc.selection_range()
        self.doc.push_undo()
        for i in range(start, end + 1):
            self.doc.data[i] = 0x00
        self.doc.clear_input_buffers()
        self.doc.modified = True
        self.win.refresh_tab_title(self)
        self.win.sync_split_from(self, sync_cursor=False)
        self.queue_draw()

    def copy_hex(self):
        start, end = self.doc.selection_range()
        chunk = self.doc.data[start : end + 1]
        hex_str = " ".join(f"{b:02X}" for b in chunk)
        cb = Gtk.Clipboard.get(Gdk.SELECTION_CLIPBOARD)
        cb.set_text(hex_str, -1)

    def copy_decimal(self):
        start, end = self.doc.selection_range()
        if self.le16_mode:
            vals = []
            pos = start
            while pos <= end:
                lo = self.doc.data[pos]
                hi = self.doc.data[pos + 1] if (pos + 1) < len(self.doc.data) else 0
                vals.append(str(lo | (hi << 8)))
                pos += 2
            dec_str = " ".join(vals)
        else:
            chunk = self.doc.data[start : end + 1]
            dec_str = " ".join(str(b) for b in chunk)
        cb = Gtk.Clipboard.get(Gdk.SELECTION_CLIPBOARD)
        cb.set_text(dec_str, -1)

    def parse_clipboard_hex(self):
        cb = Gtk.Clipboard.get(Gdk.SELECTION_CLIPBOARD)
        text = cb.wait_for_text()
        if not text:
            return None
        cleaned = re.sub(r"0x", "", text, flags=re.IGNORECASE)
        tokens = re.findall(r"[0-9A-Fa-f]{2}", cleaned)
        if not tokens:
            return None
        return bytearray(int(t, 16) for t in tokens)

    def paste_insert(self):
        parsed = self.parse_clipboard_hex()
        if not parsed:
            return
        self.doc.push_undo()
        pos = self.doc.cursor
        self.doc.data[pos:pos] = parsed
        self.doc.cursor = pos + len(parsed)
        self.doc.sel_anchor = None
        self.doc.clear_input_buffers()
        self.doc.modified = True
        self.win.refresh_tab_title(self)
        self.queue_draw()

    def paste_overwrite(self):
        parsed = self.parse_clipboard_hex()
        if not parsed:
            return
        self.doc.push_undo()
        pos = self.doc.cursor
        self.doc.data[pos : pos + len(parsed)] = parsed
        self.doc.cursor = min(len(self.doc.data) - 1, pos + len(parsed))
        self.doc.sel_anchor = None
        self.doc.clear_input_buffers()
        self.doc.modified = True
        self.win.refresh_tab_title(self)
        self.queue_draw()

    def perform_undo(self):
        if self.doc.undo():
            self.win.refresh_tab_title(self)
            self.ensure_cursor_visible()
            self.queue_draw()

    def perform_redo(self):
        if self.doc.redo():
            self.win.refresh_tab_title(self)
            self.ensure_cursor_visible()
            self.queue_draw()

    def _apply_decimal_digit(self, digit_char: str):
        max_val = 65535 if self.le16_mode else 255
        max_digits = 5 if self.le16_mode else 3
        step = 2 if self.le16_mode else 1

        if not self.doc.dec_buffer:
            self.doc.push_undo()

        candidate = self.doc.dec_buffer + digit_char
        val = int(candidate)

        if val > max_val:
            if self.doc.cursor + step < len(self.doc.data):
                self.doc.cursor += step
                self.doc.dec_buffer = ""
                self.doc.push_undo()
                candidate = digit_char
                val = int(candidate)
            else:
                return

        self.doc.dec_buffer = candidate

        if self.le16_mode:
            self.doc.data[self.doc.cursor] = val & 0xFF
            if self.doc.cursor + 1 < len(self.doc.data):
                self.doc.data[self.doc.cursor + 1] = (val >> 8) & 0xFF
        else:
            self.doc.data[self.doc.cursor] = val & 0xFF

        self.doc.sel_anchor = None
        self.doc.modified = True
        self.win.refresh_tab_title(self)

        if len(self.doc.dec_buffer) >= max_digits:
            self.doc.dec_buffer = ""
            if self.doc.cursor + step < len(self.doc.data):
                self.doc.cursor += step

        self.ensure_cursor_visible()
        self.win.sync_split_from(self, sync_cursor=True)
        self.queue_draw()

    def on_key_press(self, widget, event):
        ctrl = bool(event.state & Gdk.ModifierType.CONTROL_MASK)
        shift = bool(event.state & Gdk.ModifierType.SHIFT_MASK)
        keyname = Gdk.keyval_name(event.keyval)

        if ctrl:
            if keyname in ("c", "C"):
                if shift:
                    self.copy_decimal()
                else:
                    self.copy_hex()
                return True
            elif keyname in ("v", "V"):
                self.paste_insert()
                return True
            elif keyname in ("b", "B"):
                self.paste_overwrite()
                return True
            elif keyname in ("r", "R"):
                self.win.open_fill_dialog()
                return True
            elif keyname in ("z", "Z"):
                self.perform_undo()
                return True
            elif keyname in ("y", "Y"):
                self.perform_redo()
                return True
            elif keyname in ("g", "G"):
                self.win.open_goto_dialog()
                return True
            elif keyname in ("f", "F"):
                if shift:
                    self.win.open_diff_match_dialog()
                else:
                    self.win.open_find_dialog()
                return True
            elif keyname in ("d", "D"):
                self.win.btn_diff.set_active(not self.win.btn_diff.get_active())
                return True
            elif keyname in ("l", "L"):
                self.win.btn_le16.set_active(not self.win.btn_le16.get_active())
                return True
            elif keyname in ("w", "W"):
                self.win.close_document(self)
                return True
            elif keyname == "backslash":
                self.win.btn_split.set_active(not self.win.btn_split.get_active())
                return True
            elif keyname in ("s", "S"):
                if shift:
                    self.win.save_current_as()
                else:
                    self.win.save_current()
                return True

        if keyname == "Delete":
            self.zero_selection()
            return True

        if keyname == "F3":
            if shift:
                self.win.find_next_diff_match()
            else:
                self.win.find_next()
            return True

        if keyname == "F8":
            if shift:
                self.win.jump_prev_diff()
            else:
                self.win.jump_next_diff()
            return True

        if keyname == "Tab" and self.show_decimal:
            self.edit_pane = "dec" if self.edit_pane == "hex" else "hex"
            self.doc.clear_input_buffers()
            self.queue_draw()
            return True

        if keyname in ("Return", "KP_Enter", "Escape"):
            if self.doc.dec_buffer or self.doc.nibble_low:
                self.doc.clear_input_buffers()
                self.queue_draw()
                return True

        _, bpr = self.grid_geometry()
        h_step = 2 if (self.edit_pane == "dec" and self.show_decimal and self.le16_mode) else 1
        moves = {
            "Left": -h_step,
            "Right": h_step,
            "Up": -bpr,
            "Down": bpr,
            "Page_Up": -(bpr * 16),
            "Page_Down": bpr * 16,
        }
        if keyname in moves and len(self.doc.data) > 0:
            if shift and self.doc.sel_anchor is None:
                self.doc.sel_anchor = self.doc.cursor
            self.doc.cursor = max(0, min(len(self.doc.data) - 1, self.doc.cursor + moves[keyname]))
            if not shift:
                self.doc.sel_anchor = None
            self.doc.clear_input_buffers()
            self.ensure_cursor_visible()
            self.win.sync_split_from(self, sync_cursor=True)
            self.queue_draw()
            return True

        if not ctrl and len(self.doc.data) > 0:
            digit_char = None
            if keyname and len(keyname) == 1 and keyname in "0123456789":
                digit_char = keyname
            elif keyname and keyname.startswith("KP_") and len(keyname) == 4 and keyname[3] in "0123456789":
                digit_char = keyname[3]

            if self.edit_pane == "dec" and self.show_decimal:
                if digit_char is not None:
                    self._apply_decimal_digit(digit_char)
                    return True
                elif keyname == "BackSpace" and self.doc.dec_buffer:
                    self.doc.dec_buffer = self.doc.dec_buffer[:-1]
                    val = int(self.doc.dec_buffer) if self.doc.dec_buffer else 0
                    if self.le16_mode:
                        self.doc.data[self.doc.cursor] = val & 0xFF
                        if self.doc.cursor + 1 < len(self.doc.data):
                            self.doc.data[self.doc.cursor + 1] = (val >> 8) & 0xFF
                    else:
                        self.doc.data[self.doc.cursor] = val & 0xFF
                    self.queue_draw()
                    return True
            else:
                hex_char = digit_char if digit_char else (keyname.upper() if keyname and len(keyname) == 1 and keyname.upper() in "ABCDEF" else None)
                if hex_char is not None:
                    if not self.doc.nibble_low:
                        self.doc.push_undo()
                    nibble = int(hex_char, 16)
                    cur = self.doc.data[self.doc.cursor]
                    if not self.doc.nibble_low:
                        self.doc.data[self.doc.cursor] = (nibble << 4) | (cur & 0x0F)
                        self.doc.nibble_low = True
                    else:
                        self.doc.data[self.doc.cursor] = (cur & 0xF0) | nibble
                        self.doc.nibble_low = False
                        if self.doc.cursor < len(self.doc.data) - 1:
                            self.doc.cursor += 1
                    self.doc.sel_anchor = None
                    self.doc.modified = True
                    self.win.refresh_tab_title(self)
                    self.ensure_cursor_visible()
                    self.win.sync_split_from(self, sync_cursor=True)
                    self.queue_draw()
                    return True

        return False


class CT2HexEditor(Gtk.Window):
    def __init__(self):
        super().__init__(title="CT2 ROM Hex Editör")
        self.set_default_size(1420, 800)
        self.connect("delete-event", self.on_window_delete)

        self.drag_dest_set(Gtk.DestDefaults.ALL, [], Gdk.DragAction.COPY)
        self.drag_dest_add_uri_targets()
        self.connect("drag-data-received", self.on_drag_data_received)

        self.tbl_map = {}
        self.rev_tbl_map = {}
        self.tbl_name = "ASCII"
        self.last_search_bytes = None
        self.last_diff_pair = None

        self.color_rules = self.load_color_rules()
        self.byte_color_lut = [(0.85, 0.87, 0.90)] * 256
        self.rebuild_color_lut()

        self.all_canvases = []
        self.tab_labels = {}
        self.active_canvas_override = None
        self.split_right_canvas = None
        self._updating_bm_tree = False

        vbox = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=0)
        self.add(vbox)

        # Araç Çubuğu
        toolbar = Gtk.Toolbar()
        vbox.pack_start(toolbar, False, False, 0)

        btn_open = Gtk.ToolButton(label="ROM Aç")
        btn_open.connect("clicked", self.on_open_clicked)
        toolbar.insert(btn_open, -1)

        btn_save = Gtk.ToolButton(label="Kaydet (Ctrl+S)")
        btn_save.connect("clicked", lambda _: self.save_current())
        toolbar.insert(btn_save, -1)

        btn_save_as = Gtk.ToolButton(label="Farklı Kaydet")
        btn_save_as.connect("clicked", lambda _: self.save_current_as())
        toolbar.insert(btn_save_as, -1)

        toolbar.insert(Gtk.SeparatorToolItem(), -1)

        btn_tbl = Gtk.ToolButton(label=".tbl Yükle")
        btn_tbl.connect("clicked", self.on_load_tbl_clicked)
        toolbar.insert(btn_tbl, -1)

        btn_colors = Gtk.ToolButton(label="Renkler")
        btn_colors.connect("clicked", lambda _: self.open_color_editor_dialog())
        toolbar.insert(btn_colors, -1)

        self.btn_dec = Gtk.ToggleToolButton(label="Decimal")
        self.btn_dec.connect("toggled", self.on_toggle_decimal)
        toolbar.insert(self.btn_dec, -1)

        self.btn_le16 = Gtk.ToggleToolButton(label="LE 16-bit (Ctrl+L)")
        self.btn_le16.connect("toggled", self.on_toggle_le16)
        toolbar.insert(self.btn_le16, -1)

        toolbar.insert(Gtk.SeparatorToolItem(), -1)

        btn_find = Gtk.ToolButton(label="Bul (Ctrl+F)")
        btn_find.connect("clicked", lambda _: self.open_find_dialog())
        toolbar.insert(btn_find, -1)

        btn_diff_match = Gtk.ToolButton(label="A→B Ara (Ctrl+Shift+F)")
        btn_diff_match.connect("clicked", lambda _: self.open_diff_match_dialog())
        toolbar.insert(btn_diff_match, -1)

        toolbar.insert(Gtk.SeparatorToolItem(), -1)

        self.btn_diff = Gtk.ToggleToolButton(label="Diff Vurgula (Ctrl+D)")
        self.btn_diff.connect("toggled", self.on_toggle_diff)
        toolbar.insert(self.btn_diff, -1)

        btn_next_diff = Gtk.ToolButton(label="Sonraki Fark (F8)")
        btn_next_diff.connect("clicked", lambda _: self.jump_next_diff())
        toolbar.insert(btn_next_diff, -1)

        self.btn_split = Gtk.ToggleToolButton(label="Split View (Ctrl+\\)")
        self.btn_split.connect("toggled", self.on_toggle_split_view)
        toolbar.insert(self.btn_split, -1)

        toolbar.insert(Gtk.SeparatorToolItem(), -1)

        self.btn_bm_panel = Gtk.ToggleToolButton(label="Yer İmleri")
        self.btn_bm_panel.set_active(True)
        self.btn_bm_panel.connect("toggled", self.on_toggle_bookmark_panel)
        toolbar.insert(self.btn_bm_panel, -1)

        # Ana Dış Bölünme: Sol (Hex Editör / Split View) | Sağ (Yer İmleri Paneli)
        self.outer_paned = Gtk.Paned(orientation=Gtk.Orientation.HORIZONTAL)
        vbox.pack_start(self.outer_paned, True, True, 0)

        self.paned = Gtk.Paned(orientation=Gtk.Orientation.HORIZONTAL)
        self.outer_paned.pack1(self.paned, resize=True, shrink=False)

        self.notebook = Gtk.Notebook()
        self.notebook.set_scrollable(True)
        self.notebook.connect("switch-page", self.on_switch_page)
        self.paned.pack1(self.notebook, resize=True, shrink=False)

        # Sağ Split Konteyneri (2. ROM karşılaştırması için)
        self.right_box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=0)
        self.right_header = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=6)
        self.right_header.set_border_width(4)
        self.right_title_lbl = Gtk.Label(label="")
        self.right_title_lbl.set_xalign(0)
        btn_close_split = Gtk.Button(label="×")
        btn_close_split.set_relief(Gtk.ReliefStyle.NONE)
        btn_close_split.connect("clicked", lambda _: self.btn_split.set_active(False))
        self.right_header.pack_start(self.right_title_lbl, True, True, 4)
        self.right_header.pack_end(btn_close_split, False, False, 0)
        self.right_box.pack_start(self.right_header, False, False, 0)
        self.right_box.pack_start(Gtk.Separator(orientation=Gtk.Orientation.HORIZONTAL), False, False, 0)

        # Sağ Yan Panel: Hiyerarşik Yer İmleri (Ana Blok & Sub-Bookmark)
        self.bm_sidebar = self._build_bookmark_sidebar()
        self.outer_paned.pack2(self.bm_sidebar, resize=False, shrink=False)
        self.outer_paned.set_position(1070)

        # Durum Çubuğu
        self.statusbar = Gtk.Statusbar()
        vbox.pack_start(self.statusbar, False, False, 0)

        self.add_document(HexDocument())

    def _build_bookmark_sidebar(self) -> Gtk.Box:
        box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=4)
        box.set_size_request(330, -1)
        box.set_border_width(6)

        hdr = Gtk.Label()
        hdr.set_markup("<b>Yer İmleri (Blok / Alt Offset)</b>")
        hdr.set_xalign(0)
        box.pack_start(hdr, False, False, 2)

        # Satır 1: Ekleme Butonları
        btn_row1 = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=4)
        btn_add_main = Gtk.Button(label="+ Ana Blok")
        btn_add_main.set_tooltip_text("Seçili aralığı Ana-Bookmark (Blok) olarak kaydeder")
        btn_add_main.connect("clicked", lambda _: self.add_main_bookmark_dialog())

        btn_add_sub = Gtk.Button(label="+ Sub-Offset")
        btn_add_sub.set_tooltip_text("Seçili Ana Blok altına mevcut offset'i alt yer imi olarak ekler")
        btn_add_sub.connect("clicked", lambda _: self.add_sub_bookmark_dialog())

        btn_row1.pack_start(btn_add_main, True, True, 0)
        btn_row1.pack_start(btn_add_sub, True, True, 0)
        box.pack_start(btn_row1, False, False, 0)

        # Satır 2: Düzenle, Sil ve Tablo Görünümü
        btn_row2 = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=4)
        btn_edit_bm = Gtk.Button(label="Düzenle")
        btn_edit_bm.connect("clicked", lambda _: self.edit_selected_bookmark())

        btn_del_bm = Gtk.Button(label="Sil")
        btn_del_bm.connect("clicked", lambda _: self.delete_selected_bookmark())

        self.btn_table_view = Gtk.ToggleButton(label="Tablo Görünümü")
        self.btn_table_view.set_tooltip_text("Seçili Ana-Bookmark bloğunu belirlenen sütun genişliğine (stride) göre hizalar")
        self.btn_table_view.connect("toggled", self.on_toggle_table_view)

        btn_row2.pack_start(btn_edit_bm, True, True, 0)
        btn_row2.pack_start(btn_del_bm, True, True, 0)
        btn_row2.pack_start(self.btn_table_view, True, True, 0)
        box.pack_start(btn_row2, False, False, 0)

        # Satır 3: İçe / Dışa Aktar
        btn_row3 = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=4)
        btn_import = Gtk.Button(label="İçe Aktar (JSON)")
        btn_import.set_tooltip_text("AI agent veya yedekten oluşturulan yer imi JSON dosyasını yükler")
        btn_import.connect("clicked", lambda _: self.import_bookmarks_dialog())

        btn_export = Gtk.Button(label="Dışa Aktar (JSON)")
        btn_export.set_tooltip_text("Tüm yer imlerini AI-dostu sade JSON formatında dışa aktarır")
        btn_export.connect("clicked", lambda _: self.export_bookmarks_dialog())

        btn_row3.pack_start(btn_import, True, True, 0)
        btn_row3.pack_start(btn_export, True, True, 0)
        box.pack_start(btn_row3, False, False, 0)

        # Ağaç Görünümü: [Başlık, Adres/Aralık Metni, main_idx, sub_idx (-1 ise Ana Blok)]
        self.bm_store = Gtk.TreeStore(str, str, int, int)
        self.bm_tree = Gtk.TreeView(model=self.bm_store)
        self.bm_tree.set_headers_visible(True)
        self.bm_tree.set_enable_tree_lines(True)

        col_name = Gtk.TreeViewColumn("Başlık", Gtk.CellRendererText(), text=0)
        col_name.set_resizable(True)
        col_name.set_expand(True)
        self.bm_tree.append_column(col_name)

        renderer_addr = Gtk.CellRendererText()
        renderer_addr.set_property("family", "Monospace")
        col_addr = Gtk.TreeViewColumn("Offset / Blok", renderer_addr, text=1)
        col_addr.set_resizable(True)
        self.bm_tree.append_column(col_addr)

        sel = self.bm_tree.get_selection()
        sel.set_mode(Gtk.SelectionMode.SINGLE)
        sel.connect("changed", self.on_bookmark_selection_changed)
        self.bm_tree.connect("row-activated", self.on_bookmark_row_activated)

        scrolled = Gtk.ScrolledWindow()
        scrolled.set_policy(Gtk.PolicyType.AUTOMATIC, Gtk.PolicyType.AUTOMATIC)
        scrolled.add(self.bm_tree)
        box.pack_start(scrolled, True, True, 0)

        # Alt Kısım: Seçili Yer İminin Not / Açıklama Önizlemesi
        note_hdr = Gtk.Label()
        note_hdr.set_markup("<b>Not / Açıklama:</b>")
        note_hdr.set_xalign(0)
        box.pack_start(note_hdr, False, False, 2)

        self.bm_note_buffer = Gtk.TextBuffer()
        self.bm_note_view = Gtk.TextView(buffer=self.bm_note_buffer)
        self.bm_note_view.set_editable(False)
        self.bm_note_view.set_cursor_visible(False)
        self.bm_note_view.set_wrap_mode(Gtk.WrapMode.WORD_CHAR)
        self.bm_note_view.set_left_margin(6)
        self.bm_note_view.set_right_margin(6)
        self.bm_note_view.set_top_margin(4)
        self.bm_note_view.set_bottom_margin(4)

        note_scroll = Gtk.ScrolledWindow()
        note_scroll.set_policy(Gtk.PolicyType.NEVER, Gtk.PolicyType.AUTOMATIC)
        note_scroll.set_size_request(-1, 95)
        note_scroll.add(self.bm_note_view)
        box.pack_start(note_scroll, False, False, 0)

        return box

    def on_toggle_bookmark_panel(self, button):
        if button.get_active():
            self.bm_sidebar.show_all()
        else:
            self.bm_sidebar.hide()

    def _get_selected_bm_indices(self) -> tuple[int, int]:
        sel = self.bm_tree.get_selection()
        model, tree_iter = sel.get_selected()
        if tree_iter is None:
            return -1, -1
        return model[tree_iter][2], model[tree_iter][3]

    def _update_note_preview(self, m_idx: int, s_idx: int):
        canvas = self.current_canvas()
        if not canvas or not (0 <= m_idx < len(canvas.doc.bookmarks)):
            self.bm_note_buffer.set_text("")
            return
        bm = canvas.doc.bookmarks[m_idx]
        if s_idx == -1:
            stride = bm.get("stride", 16)
            header = f"[Blok: 0x{bm['start']:06X} - 0x{bm['end']:06X} | Sütun: {stride}B]\n"
            note = bm.get("note", "").strip()
            self.bm_note_buffer.set_text(header + (note if note else "(Açıklama yok)"))
        else:
            subs = bm.get("subs", [])
            if 0 <= s_idx < len(subs):
                sub = subs[s_idx]
                rel = sub["offset"] - bm["start"]
                header = f"[Offset: 0x{sub['offset']:06X} | Blok İçi: +0x{rel:X}]\n"
                note = sub.get("note", "").strip()
                self.bm_note_buffer.set_text(header + (note if note else "(Açıklama yok)"))
            else:
                self.bm_note_buffer.set_text("")

    def on_toggle_table_view(self, button):
        canvas = self.current_canvas()
        if not canvas:
            return
        if button.get_active():
            m_idx, _ = self._get_selected_bm_indices()
            if m_idx == -1 and canvas.doc.bookmarks:
                m_idx = 0
            if 0 <= m_idx < len(canvas.doc.bookmarks):
                bm = canvas.doc.bookmarks[m_idx]
                canvas.table_block = {
                    "name": bm["name"],
                    "start": bm["start"],
                    "end": bm["end"],
                    "stride": bm.get("stride", 16),
                }
                canvas.doc.cursor = max(0, min(len(canvas.doc.data) - 1, bm["start"]))
                canvas.doc.sel_anchor = None
                canvas.scroll_row = 0
                canvas.ensure_cursor_visible()
            else:
                button.set_active(False)
                return
        else:
            canvas.table_block = None
            canvas.ensure_cursor_visible()

        canvas.queue_draw()
        canvas.grab_focus()

    def refresh_bookmark_panel(self):
        self._updating_bm_tree = True
        self.bm_store.clear()
        self.bm_note_buffer.set_text("")
        canvas = self.current_canvas()
        if not canvas:
            self._updating_bm_tree = False
            return

        self.btn_table_view.set_active(canvas.table_block is not None)

        for m_idx, bm in enumerate(canvas.doc.bookmarks):
            start = bm["start"]
            end = bm["end"]
            stride = bm.get("stride", 16)
            has_note = " *" if bm.get("note") else ""
            if end > start:
                addr_str = f"{start:06X}-{end:06X} [{stride}B]"
            else:
                addr_str = f"{start:06X} [{stride}B]"
            parent_iter = self.bm_store.append(None, [f"{bm['name']}{has_note}", addr_str, m_idx, -1])

            for s_idx, sub in enumerate(bm.get("subs", [])):
                s_off = sub["offset"]
                rel = s_off - start
                rel_str = f"+0x{rel:X}" if rel >= 0 else f"-0x{abs(rel):X}"
                sub_note_mark = " *" if sub.get("note") else ""
                sub_addr_str = f"{s_off:06X} ({rel_str})"
                self.bm_store.append(parent_iter, [f"↳ {sub['name']}{sub_note_mark}", sub_addr_str, m_idx, s_idx])

        self.bm_tree.expand_all()
        self._updating_bm_tree = False

    def _jump_to_bookmark_indices(self, m_idx: int, s_idx: int):
        canvas = self.current_canvas()
        if not canvas or not (0 <= m_idx < len(canvas.doc.bookmarks)):
            return
        bm = canvas.doc.bookmarks[m_idx]
        self._update_note_preview(m_idx, s_idx)

        # Tablo görünümü aktifse seçilen Ana-Bookmark'ın bloğuna geçiş yap
        if self.btn_table_view.get_active():
            canvas.table_block = {
                "name": bm["name"],
                "start": bm["start"],
                "end": bm["end"],
                "stride": bm.get("stride", 16),
            }
            canvas.scroll_row = 0

        if s_idx == -1:
            start = max(0, min(len(canvas.doc.data) - 1, bm["start"]))
            end = max(start, min(len(canvas.doc.data) - 1, bm["end"]))
            canvas.doc.sel_anchor = start if end > start else None
            canvas.doc.cursor = end if end > start else start
        else:
            subs = bm.get("subs", [])
            if not (0 <= s_idx < len(subs)):
                return
            sub = subs[s_idx]
            s_off = max(0, min(len(canvas.doc.data) - 1, sub["offset"]))
            s_end = max(s_off, min(len(canvas.doc.data) - 1, sub.get("end", s_off)))
            canvas.doc.sel_anchor = s_off if s_end > s_off else None
            canvas.doc.cursor = s_end if s_end > s_off else s_off

        canvas.doc.clear_input_buffers()
        canvas.ensure_cursor_visible()
        self.sync_split_from(canvas, sync_cursor=True)
        canvas.queue_draw()
        canvas.grab_focus()

    def on_bookmark_selection_changed(self, selection):
        if self._updating_bm_tree:
            return
        model, tree_iter = selection.get_selected()
        if tree_iter is not None:
            m_idx = model[tree_iter][2]
            s_idx = model[tree_iter][3]
            self._jump_to_bookmark_indices(m_idx, s_idx)

    def on_bookmark_row_activated(self, treeview, path, column):
        model = treeview.get_model()
        tree_iter = model.get_iter(path)
        if tree_iter is not None:
            m_idx = model[tree_iter][2]
            s_idx = model[tree_iter][3]
            self._jump_to_bookmark_indices(m_idx, s_idx)

    def _create_note_textview(self, initial_text: str = "") -> tuple[Gtk.ScrolledWindow, Gtk.TextBuffer]:
        buf = Gtk.TextBuffer()
        buf.set_text(initial_text)
        tv = Gtk.TextView(buffer=buf)
        tv.set_wrap_mode(Gtk.WrapMode.WORD_CHAR)
        tv.set_left_margin(6)
        tv.set_right_margin(6)
        tv.set_top_margin(4)
        tv.set_bottom_margin(4)
        sc = Gtk.ScrolledWindow()
        sc.set_policy(Gtk.PolicyType.NEVER, Gtk.PolicyType.AUTOMATIC)
        sc.set_size_request(320, 80)
        sc.add(tv)
        return sc, buf

    def add_main_bookmark_dialog(self):
        canvas = self.current_canvas()
        if not canvas or len(canvas.doc.data) == 0:
            return

        sel_start, sel_end = canvas.doc.selection_range()

        dialog = Gtk.Dialog(
            title="Ana-Bookmark (Blok) Ekle",
            parent=self,
            flags=Gtk.DialogFlags.MODAL,
        )
        dialog.add_buttons(Gtk.STOCK_CANCEL, Gtk.ResponseType.CANCEL, "Kaydet", Gtk.ResponseType.OK)
        dialog.set_default_response(Gtk.ResponseType.OK)

        box = dialog.get_content_area()
        box.set_spacing(8)
        box.set_border_width(12)

        grid = Gtk.Grid()
        grid.set_row_spacing(6)
        grid.set_column_spacing(8)

        entry_name = Gtk.Entry()
        entry_name.set_placeholder_text("Blok adı (örn: Oyuncu Stat Tablosu)")
        entry_name.set_width_chars(30)
        entry_name.set_activates_default(True)

        entry_start = Gtk.Entry()
        entry_start.set_text(f"{sel_start:06X}")
        entry_start.set_width_chars(10)

        entry_end = Gtk.Entry()
        entry_end.set_text(f"{sel_end:06X}")
        entry_end.set_width_chars(10)

        spin_stride = Gtk.SpinButton.new_with_range(1, 64, 1)
        spin_stride.set_value(16)

        note_sc, note_buf = self._create_note_textview("")

        grid.attach(Gtk.Label(label="Blok Başlığı:", xalign=0), 0, 0, 1, 1)
        grid.attach(entry_name, 1, 0, 1, 1)
        grid.attach(Gtk.Label(label="Başlangıç Offset (Hex):", xalign=0), 0, 1, 1, 1)
        grid.attach(entry_start, 1, 1, 1, 1)
        grid.attach(Gtk.Label(label="Bitiş Offset (Hex):", xalign=0), 0, 2, 1, 1)
        grid.attach(entry_end, 1, 2, 1, 1)
        grid.attach(Gtk.Label(label="Tablo Genişliği (Bayt):", xalign=0), 0, 3, 1, 1)
        grid.attach(spin_stride, 1, 3, 1, 1)
        grid.attach(Gtk.Label(label="Not / Açıklama:", xalign=0, yalign=0), 0, 4, 1, 1)
        grid.attach(note_sc, 1, 4, 1, 1)

        box.add(grid)
        dialog.show_all()

        if dialog.run() == Gtk.ResponseType.OK:
            try:
                s_val = int(entry_start.get_text().strip().replace("0x", "").replace("$", ""), 16)
                e_val = int(entry_end.get_text().strip().replace("0x", "").replace("$", ""), 16)
                s_val = max(0, min(len(canvas.doc.data) - 1, s_val))
                e_val = max(0, min(len(canvas.doc.data) - 1, e_val))
                if s_val > e_val:
                    s_val, e_val = e_val, s_val
                stride_val = int(spin_stride.get_value())
                title = entry_name.get_text().strip() or f"Blok 0x{s_val:06X}"
                note_txt = note_buf.get_text(note_buf.get_start_iter(), note_buf.get_end_iter(), False).strip()

                canvas.doc.bookmarks.append({
                    "name": title,
                    "start": s_val,
                    "end": e_val,
                    "stride": stride_val,
                    "note": note_txt,
                    "subs": [],
                })
                canvas.doc.save_bookmarks()
                self.refresh_bookmark_panel()
                canvas.queue_draw()
            except ValueError:
                pass

        dialog.destroy()
        canvas.grab_focus()

    def add_sub_bookmark_dialog(self):
        canvas = self.current_canvas()
        if not canvas or len(canvas.doc.data) == 0:
            return

        if not canvas.doc.bookmarks:
            msg = Gtk.MessageDialog(
                transient_for=self,
                flags=Gtk.DialogFlags.MODAL,
                message_type=Gtk.MessageType.INFO,
                buttons=Gtk.ButtonsType.OK,
                text="Önce en az bir Ana-Bookmark (Blok) oluşturmalısınız.",
            )
            msg.run()
            msg.destroy()
            return

        sel_start, sel_end = canvas.doc.selection_range()

        default_main_idx = 0
        sel = self.bm_tree.get_selection()
        model, tree_iter = sel.get_selected()
        if tree_iter is not None:
            default_main_idx = model[tree_iter][2]
        else:
            for idx, bm in enumerate(canvas.doc.bookmarks):
                if bm["start"] <= sel_start <= bm["end"]:
                    default_main_idx = idx
                    break

        dialog = Gtk.Dialog(
            title="Sub-Bookmark (Blok İçi Offset) Ekle",
            parent=self,
            flags=Gtk.DialogFlags.MODAL,
        )
        dialog.add_buttons(Gtk.STOCK_CANCEL, Gtk.ResponseType.CANCEL, "Kaydet", Gtk.ResponseType.OK)
        dialog.set_default_response(Gtk.ResponseType.OK)

        box = dialog.get_content_area()
        box.set_spacing(8)
        box.set_border_width(12)

        grid = Gtk.Grid()
        grid.set_row_spacing(6)
        grid.set_column_spacing(8)

        combo_parent = Gtk.ComboBoxText()
        for bm in canvas.doc.bookmarks:
            combo_parent.append_text(f"{bm['name']} ({bm['start']:06X}-{bm['end']:06X})")
        combo_parent.set_active(default_main_idx)

        entry_name = Gtk.Entry()
        entry_name.set_placeholder_text("Alt öğe adı (örn: Tsubasa Şut Gücü)")
        entry_name.set_width_chars(30)
        entry_name.set_activates_default(True)

        entry_off = Gtk.Entry()
        entry_off.set_text(f"{sel_start:06X}")
        entry_off.set_width_chars(10)

        entry_end = Gtk.Entry()
        entry_end.set_text(f"{sel_end:06X}")
        entry_end.set_width_chars(10)

        note_sc, note_buf = self._create_note_textview("")

        grid.attach(Gtk.Label(label="Bağlı Ana Blok:", xalign=0), 0, 0, 1, 1)
        grid.attach(combo_parent, 1, 0, 1, 1)
        grid.attach(Gtk.Label(label="Alt Yer İmi Adı:", xalign=0), 0, 1, 1, 1)
        grid.attach(entry_name, 1, 1, 1, 1)
        grid.attach(Gtk.Label(label="Offset (Hex):", xalign=0), 0, 2, 1, 1)
        grid.attach(entry_off, 1, 2, 1, 1)
        grid.attach(Gtk.Label(label="Bitiş Offset (Hex):", xalign=0), 0, 3, 1, 1)
        grid.attach(entry_end, 1, 3, 1, 1)
        grid.attach(Gtk.Label(label="Not / Açıklama:", xalign=0, yalign=0), 0, 4, 1, 1)
        grid.attach(note_sc, 1, 4, 1, 1)

        box.add(grid)
        dialog.show_all()

        if dialog.run() == Gtk.ResponseType.OK:
            m_idx = combo_parent.get_active()
            try:
                o_val = int(entry_off.get_text().strip().replace("0x", "").replace("$", ""), 16)
                e_val = int(entry_end.get_text().strip().replace("0x", "").replace("$", ""), 16)
                o_val = max(0, min(len(canvas.doc.data) - 1, o_val))
                e_val = max(o_val, min(len(canvas.doc.data) - 1, e_val))
                title = entry_name.get_text().strip() or f"Offset 0x{o_val:06X}"
                note_txt = note_buf.get_text(note_buf.get_start_iter(), note_buf.get_end_iter(), False).strip()

                if 0 <= m_idx < len(canvas.doc.bookmarks):
                    canvas.doc.bookmarks[m_idx].setdefault("subs", []).append({
                        "name": title,
                        "offset": o_val,
                        "end": e_val,
                        "note": note_txt,
                    })
                    canvas.doc.save_bookmarks()
                    self.refresh_bookmark_panel()
                    canvas.queue_draw()
            except ValueError:
                pass

        dialog.destroy()
        canvas.grab_focus()

    def edit_selected_bookmark(self):
        canvas = self.current_canvas()
        if not canvas:
            return
        m_idx, s_idx = self._get_selected_bm_indices()
        if not (0 <= m_idx < len(canvas.doc.bookmarks)):
            return

        bm = canvas.doc.bookmarks[m_idx]
        is_sub = s_idx != -1
        target_obj = bm["subs"][s_idx] if is_sub else bm

        dialog = Gtk.Dialog(
            title="Sub-Bookmark Düzenle" if is_sub else "Ana-Bookmark Düzenle",
            parent=self,
            flags=Gtk.DialogFlags.MODAL,
        )
        dialog.add_buttons(Gtk.STOCK_CANCEL, Gtk.ResponseType.CANCEL, "Güncelle", Gtk.ResponseType.OK)
        dialog.set_default_response(Gtk.ResponseType.OK)

        box = dialog.get_content_area()
        box.set_spacing(8)
        box.set_border_width(12)

        grid = Gtk.Grid()
        grid.set_row_spacing(6)
        grid.set_column_spacing(8)

        entry_name = Gtk.Entry()
        entry_name.set_text(target_obj["name"])
        entry_name.set_width_chars(30)
        entry_name.set_activates_default(True)

        s_key = "offset" if is_sub else "start"
        entry_start = Gtk.Entry()
        entry_start.set_text(f"{target_obj[s_key]:06X}")
        entry_start.set_width_chars(10)

        entry_end = Gtk.Entry()
        entry_end.set_text(f"{target_obj.get('end', target_obj[s_key]):06X}")
        entry_end.set_width_chars(10)

        note_sc, note_buf = self._create_note_textview(target_obj.get("note", ""))

        grid.attach(Gtk.Label(label="Başlık:", xalign=0), 0, 0, 1, 1)
        grid.attach(entry_name, 1, 0, 1, 1)
        grid.attach(Gtk.Label(label="Başlangıç Offset (Hex):", xalign=0), 0, 1, 1, 1)
        grid.attach(entry_start, 1, 1, 1, 1)
        grid.attach(Gtk.Label(label="Bitiş Offset (Hex):", xalign=0), 0, 2, 1, 1)
        grid.attach(entry_end, 1, 2, 1, 1)

        row_note = 3
        if not is_sub:
            spin_stride = Gtk.SpinButton.new_with_range(1, 64, 1)
            spin_stride.set_value(target_obj.get("stride", 16))
            grid.attach(Gtk.Label(label="Tablo Genişliği (Bayt):", xalign=0), 0, 3, 1, 1)
            grid.attach(spin_stride, 1, 3, 1, 1)
            row_note = 4

        grid.attach(Gtk.Label(label="Not / Açıklama:", xalign=0, yalign=0), 0, row_note, 1, 1)
        grid.attach(note_sc, 1, row_note, 1, 1)

        box.add(grid)
        dialog.show_all()

        if dialog.run() == Gtk.ResponseType.OK:
            try:
                s_val = int(entry_start.get_text().strip().replace("0x", "").replace("$", ""), 16)
                e_val = int(entry_end.get_text().strip().replace("0x", "").replace("$", ""), 16)
                s_val = max(0, min(len(canvas.doc.data) - 1, s_val))
                e_val = max(s_val, min(len(canvas.doc.data) - 1, e_val))
                target_obj["name"] = entry_name.get_text().strip() or target_obj["name"]
                target_obj[s_key] = s_val
                target_obj["end"] = e_val
                target_obj["note"] = note_buf.get_text(note_buf.get_start_iter(), note_buf.get_end_iter(), False).strip()
                if not is_sub:
                    target_obj["stride"] = int(spin_stride.get_value())
                    if canvas.table_block is not None:
                        canvas.table_block["start"] = s_val
                        canvas.table_block["end"] = e_val
                        canvas.table_block["stride"] = target_obj["stride"]

                canvas.doc.save_bookmarks()
                self.refresh_bookmark_panel()
                self._update_note_preview(m_idx, s_idx)
                canvas.queue_draw()
            except ValueError:
                pass

        dialog.destroy()
        canvas.grab_focus()

    def delete_selected_bookmark(self):
        canvas = self.current_canvas()
        if not canvas:
            return
        m_idx, s_idx = self._get_selected_bm_indices()
        if 0 <= m_idx < len(canvas.doc.bookmarks):
            if s_idx == -1:
                canvas.doc.bookmarks.pop(m_idx)
                if canvas.table_block is not None:
                    canvas.table_block = None
            else:
                subs = canvas.doc.bookmarks[m_idx].get("subs", [])
                if 0 <= s_idx < len(subs):
                    subs.pop(s_idx)
            canvas.doc.save_bookmarks()
            self.refresh_bookmark_panel()
            canvas.queue_draw()

    def export_bookmarks_dialog(self):
        canvas = self.current_canvas()
        if not canvas:
            return
        dialog = Gtk.FileChooserDialog(
            title="Yer İmlerini Dışa Aktar (JSON)",
            parent=self,
            action=Gtk.FileChooserAction.SAVE,
        )
        dialog.set_do_overwrite_confirmation(True)
        dialog.add_buttons(Gtk.STOCK_CANCEL, Gtk.ResponseType.CANCEL, Gtk.STOCK_SAVE, Gtk.ResponseType.OK)
        base_name = os.path.splitext(canvas.doc.title)[0]
        dialog.set_current_name(f"{base_name}_bookmarks.json")

        if dialog.run() == Gtk.ResponseType.OK:
            out_path = dialog.get_filename()
            try:
                payload = serialize_bookmark_list(canvas.doc.bookmarks)
                with open(out_path, "w", encoding="utf-8") as f:
                    json.dump(payload, f, indent=2, ensure_ascii=False)
            except Exception as e:
                err = Gtk.MessageDialog(
                    transient_for=self,
                    flags=Gtk.DialogFlags.MODAL,
                    message_type=Gtk.MessageType.ERROR,
                    buttons=Gtk.ButtonsType.OK,
                    text=f"Dışa aktarma hatası: {e}",
                )
                err.run()
                err.destroy()
        dialog.destroy()
        canvas.grab_focus()

    def import_bookmarks_dialog(self):
        canvas = self.current_canvas()
        if not canvas:
            return
        dialog = Gtk.FileChooserDialog(
            title="Yer İmlerini İçe Aktar (JSON)",
            parent=self,
            action=Gtk.FileChooserAction.OPEN,
        )
        dialog.add_buttons(Gtk.STOCK_CANCEL, Gtk.ResponseType.CANCEL, Gtk.STOCK_OPEN, Gtk.ResponseType.OK)
        flt = Gtk.FileFilter()
        flt.set_name("JSON Dosyaları (*.json)")
        flt.add_pattern("*.json")
        dialog.add_filter(flt)

        if dialog.run() == Gtk.ResponseType.OK:
            in_path = dialog.get_filename()
            try:
                with open(in_path, "r", encoding="utf-8") as f:
                    raw_data = json.load(f)
                imported = normalize_bookmark_list(raw_data, len(canvas.doc.data))
                if not imported:
                    raise ValueError("Geçerli yer imi kaydı bulunamadı.")

                if canvas.doc.bookmarks:
                    mode_dlg = Gtk.MessageDialog(
                        transient_for=self,
                        flags=Gtk.DialogFlags.MODAL,
                        message_type=Gtk.MessageType.QUESTION,
                        buttons=Gtk.ButtonsType.NONE,
                        text=f"{len(imported)} Ana-Bookmark içe aktarılacak.",
                    )
                    mode_dlg.format_secondary_text("Mevcut yer imleriyle birleştirilsin mi yoksa üzerine mi yazılsın?")
                    mode_dlg.add_buttons(
                        "İptal", Gtk.ResponseType.CANCEL,
                        "Üzerine Yaz", Gtk.ResponseType.NO,
                        "Birleştir (Ekle)", Gtk.ResponseType.YES,
                    )
                    ans = mode_dlg.run()
                    mode_dlg.destroy()
                    if ans == Gtk.ResponseType.YES:
                        canvas.doc.bookmarks.extend(imported)
                    elif ans == Gtk.ResponseType.NO:
                        canvas.doc.bookmarks = imported
                else:
                    canvas.doc.bookmarks = imported

                canvas.doc.save_bookmarks()
                self.refresh_bookmark_panel()
                canvas.queue_draw()
            except Exception as e:
                err = Gtk.MessageDialog(
                    transient_for=self,
                    flags=Gtk.DialogFlags.MODAL,
                    message_type=Gtk.MessageType.ERROR,
                    buttons=Gtk.ButtonsType.OK,
                    text=f"İçe aktarma hatası: {e}",
                )
                err.run()
                err.destroy()

        dialog.destroy()
        canvas.grab_focus()

    def on_drag_data_received(self, widget, drag_context, x, y, data, info, time):
        uris = data.get_uris()
        for uri in uris:
            parsed = urllib.parse.urlparse(uri)
            if parsed.scheme == "file":
                filepath = urllib.request.url2pathname(parsed.path)
                if os.path.isfile(filepath):
                    if filepath.lower().endswith(".tbl"):
                        self.load_tbl_file(filepath)
                    else:
                        self.add_document(HexDocument(filepath))

    def _wrap_canvas_with_scrollbar(self, canvas: HexCanvas) -> Gtk.Box:
        hbox = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=0)
        scrollbar = Gtk.Scrollbar(orientation=Gtk.Orientation.VERTICAL, adjustment=canvas.vadj)
        hbox.pack_start(canvas, True, True, 0)
        hbox.pack_end(scrollbar, False, False, 0)
        hbox.show_all()
        return hbox

    def _extract_canvas(self, widget) -> HexCanvas | None:
        if isinstance(widget, HexCanvas):
            return widget
        if isinstance(widget, Gtk.Box):
            for child in widget.get_children():
                if isinstance(child, HexCanvas):
                    return child
        return None

    def load_color_rules(self):
        if os.path.exists(COLOR_CONFIG_PATH):
            try:
                with open(COLOR_CONFIG_PATH, "r", encoding="utf-8") as f:
                    loaded = json.load(f)
                if isinstance(loaded, list) and len(loaded) > 0:
                    return loaded
            except Exception:
                pass
        return [dict(r, rgb=list(r["rgb"])) for r in DEFAULT_COLOR_RULES]

    def save_color_rules(self):
        try:
            with open(COLOR_CONFIG_PATH, "w", encoding="utf-8") as f:
                json.dump(self.color_rules, f, indent=2, ensure_ascii=False)
        except Exception:
            pass

    def rebuild_color_lut(self):
        lut = [(0.85, 0.87, 0.90)] * 256
        for b in range(256):
            for rule in self.color_rules:
                if rule["start"] <= b <= rule["end"]:
                    rgb = rule["rgb"]
                    lut[b] = (float(rgb[0]), float(rgb[1]), float(rgb[2]))
                    break
        self.byte_color_lut = lut

    def open_color_editor_dialog(self):
        dialog = Gtk.Dialog(
            title="Bayt Renklendirme Düzenleyici",
            parent=self,
            flags=Gtk.DialogFlags.MODAL,
        )
        dialog.set_default_size(560, 420)
        dialog.add_buttons(
            "Varsayılanlara Sıfırla", Gtk.ResponseType.REJECT,
            "Kapat", Gtk.ResponseType.CLOSE,
        )

        content = dialog.get_content_area()
        content.set_spacing(8)
        content.set_border_width(12)

        info_lbl = Gtk.Label(
            label="Kurallar yukarıdan aşağıya öncelik sırasıyla uygulanır. Eşleşen ilk kural bayt rengini belirler:"
        )
        info_lbl.set_xalign(0)
        content.pack_start(info_lbl, False, False, 0)

        scrolled = Gtk.ScrolledWindow()
        scrolled.set_policy(Gtk.PolicyType.NEVER, Gtk.PolicyType.AUTOMATIC)
        rules_vbox = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6)
        scrolled.add(rules_vbox)
        content.pack_start(scrolled, True, True, 0)

        def refresh_rules_ui():
            for child in rules_vbox.get_children():
                rules_vbox.remove(child)

            for idx, rule in enumerate(self.color_rules):
                row = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=6)

                name_entry = Gtk.Entry()
                name_entry.set_text(rule["name"])
                name_entry.set_width_chars(22)
                name_entry.connect("changed", lambda e, i=idx: self._on_rule_name_changed(i, e.get_text()))

                start_entry = Gtk.Entry()
                start_entry.set_text(f"{rule['start']:02X}")
                start_entry.set_width_chars(4)
                start_entry.connect("focus-out-event", lambda e, _, i=idx: self._on_rule_range_changed(i, "start", e))

                dash_lbl = Gtk.Label(label="-")

                end_entry = Gtk.Entry()
                end_entry.set_text(f"{rule['end']:02X}")
                end_entry.set_width_chars(4)
                end_entry.connect("focus-out-event", lambda e, _, i=idx: self._on_rule_range_changed(i, "end", e))

                rgba = Gdk.RGBA(rule["rgb"][0], rule["rgb"][1], rule["rgb"][2], 1.0)
                color_btn = Gtk.ColorButton.new_with_rgba(rgba)
                color_btn.connect("color-set", lambda btn, i=idx: self._on_rule_color_set(i, btn.get_rgba()))

                btn_up = Gtk.Button(label="↑")
                btn_up.set_sensitive(idx > 0)
                btn_up.connect("clicked", lambda _, i=idx: move_rule(i, -1))

                btn_down = Gtk.Button(label="↓")
                btn_down.set_sensitive(idx < len(self.color_rules) - 1)
                btn_down.connect("clicked", lambda _, i=idx: move_rule(i, 1))

                btn_del = Gtk.Button(label="Sil")
                btn_del.set_sensitive(len(self.color_rules) > 1)
                btn_del.connect("clicked", lambda _, i=idx: delete_rule(i))

                row.pack_start(name_entry, True, True, 0)
                row.pack_start(start_entry, False, False, 0)
                row.pack_start(dash_lbl, False, False, 0)
                row.pack_start(end_entry, False, False, 0)
                row.pack_start(color_btn, False, False, 0)
                row.pack_start(btn_up, False, False, 0)
                row.pack_start(btn_down, False, False, 0)
                row.pack_start(btn_del, False, False, 0)
                rules_vbox.pack_start(row, False, False, 0)

            rules_vbox.show_all()

        def move_rule(index, delta):
            target = index + delta
            if 0 <= target < len(self.color_rules):
                self.color_rules[index], self.color_rules[target] = self.color_rules[target], self.color_rules[index]
                self.apply_color_changes()
                refresh_rules_ui()

        def delete_rule(index):
            if len(self.color_rules) > 1:
                self.color_rules.pop(index)
                self.apply_color_changes()
                refresh_rules_ui()

        add_box = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=6)
        new_name = Gtk.Entry()
        new_name.set_placeholder_text("Kural adı (ör. Sabit 0x10)")
        new_start = Gtk.Entry()
        new_start.set_placeholder_text("Baş (10)")
        new_start.set_width_chars(6)
        new_end = Gtk.Entry()
        new_end.set_placeholder_text("Bit (10)")
        new_end.set_width_chars(6)
        new_color = Gtk.ColorButton.new_with_rgba(Gdk.RGBA(0.40, 0.90, 0.55, 1.0))
        btn_add = Gtk.Button(label="+ Kural Ekle")

        def on_add_rule(_):
            s_raw = new_start.get_text().strip().replace("0x", "").replace("$", "")
            e_raw = new_end.get_text().strip().replace("0x", "").replace("$", "") or s_raw
            try:
                s_val = max(0, min(255, int(s_raw, 16)))
                e_val = max(0, min(255, int(e_raw, 16)))
                if s_val > e_val:
                    s_val, e_val = e_val, s_val
                c = new_color.get_rgba()
                title = new_name.get_text().strip() or f"Özel (0x{s_val:02X}-0x{e_val:02X})"
                self.color_rules.insert(
                    0,
                    {"name": title, "start": s_val, "end": e_val, "rgb": [round(c.red, 3), round(c.green, 3), round(c.blue, 3)]},
                )
                new_name.set_text("")
                new_start.set_text("")
                new_end.set_text("")
                self.apply_color_changes()
                refresh_rules_ui()
            except ValueError:
                pass

        btn_add.connect("clicked", on_add_rule)
        add_box.pack_start(new_name, True, True, 0)
        add_box.pack_start(new_start, False, False, 0)
        add_box.pack_start(new_end, False, False, 0)
        add_box.pack_start(new_color, False, False, 0)
        add_box.pack_start(btn_add, False, False, 0)
        content.pack_start(add_box, False, False, 0)

        refresh_rules_ui()
        dialog.show_all()

        while True:
            resp = dialog.run()
            if resp == Gtk.ResponseType.REJECT:
                self.color_rules = [dict(r, rgb=list(r["rgb"])) for r in DEFAULT_COLOR_RULES]
                self.apply_color_changes()
                refresh_rules_ui()
            else:
                break

        dialog.destroy()
        cur = self.current_canvas()
        if cur:
            cur.grab_focus()

    def _on_rule_name_changed(self, idx, text):
        if 0 <= idx < len(self.color_rules):
            self.color_rules[idx]["name"] = text
            self.save_color_rules()

    def _on_rule_range_changed(self, idx, field, entry):
        if 0 <= idx < len(self.color_rules):
            raw = entry.get_text().strip().replace("0x", "").replace("$", "")
            try:
                val = max(0, min(255, int(raw, 16)))
                self.color_rules[idx][field] = val
                if self.color_rules[idx]["start"] > self.color_rules[idx]["end"]:
                    self.color_rules[idx]["start"], self.color_rules[idx]["end"] = (
                        self.color_rules[idx]["end"],
                        self.color_rules[idx]["start"],
                    )
                entry.set_text(f"{self.color_rules[idx][field]:02X}")
                self.apply_color_changes()
            except ValueError:
                entry.set_text(f"{self.color_rules[idx][field]:02X}")
        return False

    def _on_rule_color_set(self, idx, rgba):
        if 0 <= idx < len(self.color_rules):
            self.color_rules[idx]["rgb"] = [round(rgba.red, 3), round(rgba.green, 3), round(rgba.blue, 3)]
            self.apply_color_changes()

    def apply_color_changes(self):
        self.rebuild_color_lut()
        self.save_color_rules()
        for c in self.all_canvases:
            c.queue_draw()

    def open_fill_dialog(self):
        canvas = self.current_canvas()
        if not canvas or len(canvas.doc.data) == 0:
            return

        start, end = canvas.doc.selection_range()
        count = end - start + 1

        dialog = Gtk.Dialog(
            title=f"Seçimi Doldur ({count} bayt) [Ctrl+R]",
            parent=self,
            flags=Gtk.DialogFlags.MODAL,
        )
        dialog.add_buttons(Gtk.STOCK_CANCEL, Gtk.ResponseType.CANCEL, "Uygula", Gtk.ResponseType.OK)
        dialog.set_default_response(Gtk.ResponseType.OK)

        box = dialog.get_content_area()
        box.set_spacing(8)
        box.set_border_width(12)

        radio_hex = Gtk.RadioButton.new_with_label_from_widget(None, "Hex Deseni (örn: 00 veya 10 20)")
        radio_dec8 = Gtk.RadioButton.new_with_label_from_widget(radio_hex, "8-bit Decimal (örn: 25 veya 12 34)")
        radio_le16 = Gtk.RadioButton.new_with_label_from_widget(radio_hex, "16-bit Little-Endian Decimal (örn: 300)")

        entry = Gtk.Entry()
        entry.set_activates_default(True)
        entry.set_width_chars(24)

        box.add(radio_hex)
        box.add(radio_dec8)
        box.add(radio_le16)
        box.add(entry)
        dialog.show_all()

        if dialog.run() == Gtk.ResponseType.OK:
            raw = entry.get_text().strip()
            pattern = bytearray()
            if radio_hex.get_active():
                cleaned = re.sub(r"0x", "", raw, flags=re.IGNORECASE)
                tokens = re.findall(r"[0-9A-Fa-f]{2}", cleaned)
                pattern = bytearray(int(t, 16) for t in tokens)
            elif radio_dec8.get_active():
                nums = re.findall(r"\d+", raw)
                pattern = bytearray(int(n) & 0xFF for n in nums)
            else:
                nums = re.findall(r"\d+", raw)
                for n in nums:
                    v16 = int(n) & 0xFFFF
                    pattern.append(v16 & 0xFF)
                    pattern.append((v16 >> 8) & 0xFF)

            if pattern:
                canvas.doc.push_undo()
                plen = len(pattern)
                for i in range(count):
                    canvas.doc.data[start + i] = pattern[i % plen]
                canvas.doc.clear_input_buffers()
                canvas.doc.modified = True
                self.refresh_tab_title(canvas)
                self.sync_split_from(canvas, sync_cursor=False)
                canvas.queue_draw()

        dialog.destroy()
        canvas.grab_focus()

    def open_diff_match_dialog(self):
        canvas = self.current_canvas()
        peer = self.get_diff_peer_canvas(canvas) if canvas else None
        if not canvas or not peer:
            msg = Gtk.MessageDialog(
                transient_for=self,
                flags=Gtk.DialogFlags.MODAL,
                message_type=Gtk.MessageType.INFO,
                buttons=Gtk.ButtonsType.OK,
                text="A → B araması için en az 2 ROM açık olmalıdır.",
            )
            msg.run()
            msg.destroy()
            return

        dialog = Gtk.Dialog(
            title="A → B Dizisi Bul (Ctrl+Shift+F)",
            parent=self,
            flags=Gtk.DialogFlags.MODAL,
        )
        dialog.add_buttons(Gtk.STOCK_CANCEL, Gtk.ResponseType.CANCEL, "Bul", Gtk.ResponseType.OK)
        dialog.set_default_response(Gtk.ResponseType.OK)

        box = dialog.get_content_area()
        box.set_spacing(8)
        box.set_border_width(12)

        radio_hex = Gtk.RadioButton.new_with_label_from_widget(None, "Hex Bayt Dizisi (örn: 10 A1 20 -> 15 A1 25)")
        radio_dec8 = Gtk.RadioButton.new_with_label_from_widget(radio_hex, "8-bit Decimal Dizisi (örn: 12 25 -> 18 30)")
        radio_le16 = Gtk.RadioButton.new_with_label_from_widget(radio_hex, "16-bit Little-Endian Decimal (örn: 300 450 -> 500 600)")

        grid = Gtk.Grid()
        grid.set_row_spacing(6)
        grid.set_column_spacing(8)

        lbl_a = Gtk.Label(label=f"1. ROM ({canvas.doc.title}) [A]:")
        lbl_a.set_xalign(0)
        entry_a = Gtk.Entry()
        entry_a.set_width_chars(26)

        lbl_b = Gtk.Label(label=f"2. ROM ({peer.doc.title}) [B]:")
        lbl_b.set_xalign(0)
        entry_b = Gtk.Entry()
        entry_b.set_width_chars(26)
        entry_b.set_activates_default(True)

        grid.attach(lbl_a, 0, 0, 1, 1)
        grid.attach(entry_a, 1, 0, 1, 1)
        grid.attach(lbl_b, 0, 1, 1, 1)
        grid.attach(entry_b, 1, 1, 1, 1)

        box.add(radio_hex)
        box.add(radio_dec8)
        box.add(radio_le16)
        box.add(grid)
        dialog.show_all()

        def parse_input(raw_text):
            raw = raw_text.strip()
            if not raw:
                return None
            if radio_hex.get_active():
                cleaned = re.sub(r"0x", "", raw, flags=re.IGNORECASE)
                tokens = re.findall(r"[0-9A-Fa-f]{2}", cleaned)
                return bytes(int(t, 16) for t in tokens) if tokens else None
            elif radio_dec8.get_active():
                nums = re.findall(r"\d+", raw)
                return bytes(int(n) & 0xFF for n in nums) if nums else None
            else:
                nums = re.findall(r"\d+", raw)
                buf = bytearray()
                for n in nums:
                    v16 = int(n) & 0xFFFF
                    buf.append(v16 & 0xFF)
                    buf.append((v16 >> 8) & 0xFF)
                return bytes(buf) if buf else None

        if dialog.run() == Gtk.ResponseType.OK:
            seq_a = parse_input(entry_a.get_text())
            seq_b = parse_input(entry_b.get_text())
            if seq_a and seq_b:
                self.last_diff_pair = (seq_a, seq_b)
                self.find_next_diff_match(start_from_cursor=True)

        dialog.destroy()
        canvas.grab_focus()

    def find_next_diff_match(self, start_from_cursor=False):
        canvas = self.current_canvas()
        peer = self.get_diff_peer_canvas(canvas) if canvas else None
        if not canvas or not peer or not self.last_diff_pair:
            return

        seq_a, seq_b = self.last_diff_pair
        len_a = len(seq_a)
        len_b = len(seq_b)
        d1 = canvas.doc.data
        d2 = peer.doc.data

        max_start = min(len(d1) - len_a, len(d2) - len_b)
        if max_start < 0:
            return

        start_pos = canvas.doc.cursor if start_from_cursor else canvas.doc.cursor + 1
        found = -1

        pos = max(0, start_pos)
        while pos <= max_start:
            idx = d1.find(seq_a, pos, max_start + len_a)
            if idx == -1:
                break
            if d2[idx : idx + len_b] == seq_b:
                found = idx
                break
            pos = idx + 1

        if found == -1 and start_pos > 0:
            pos = 0
            limit = min(start_pos, max_start + 1)
            while pos < limit:
                idx = d1.find(seq_a, pos, limit + len_a - 1)
                if idx == -1 or idx >= limit:
                    break
                if d2[idx : idx + len_b] == seq_b:
                    found = idx
                    break
                pos = idx + 1

        if found != -1:
            canvas.doc.sel_anchor = found
            canvas.doc.cursor = found + len_a - 1
            canvas.doc.clear_input_buffers()
            canvas.ensure_cursor_visible()

            peer.doc.sel_anchor = found
            peer.doc.cursor = found + len_b - 1
            peer.doc.clear_input_buffers()
            peer.scroll_row = min(max(0, peer.total_rows() - 1), canvas.scroll_row)
            peer.ensure_cursor_visible()

            canvas.queue_draw()
            peer.queue_draw()

    def on_window_delete(self, widget, event):
        dirty_canvases = [c for c in self.all_canvases if c.doc.modified]
        if not dirty_canvases:
            Gtk.main_quit()
            return False

        names = "\n".join(f"• {c.doc.title}" for c in dirty_canvases)
        dialog = Gtk.MessageDialog(
            transient_for=self,
            flags=Gtk.DialogFlags.MODAL,
            message_type=Gtk.MessageType.WARNING,
            buttons=Gtk.ButtonsType.NONE,
            text=f"{len(dirty_canvases)} ROM dosyasında kaydedilmemiş değişiklik var:",
        )
        dialog.format_secondary_text(f"{names}\n\nÇıkmadan önce kaydetmek ister misiniz?")
        dialog.add_buttons(
            "Kaydetmeden Çık", Gtk.ResponseType.NO,
            "İptal", Gtk.ResponseType.CANCEL,
            "Tümünü Kaydet ve Çık", Gtk.ResponseType.YES,
        )
        resp = dialog.run()
        dialog.destroy()

        if resp == Gtk.ResponseType.NO:
            Gtk.main_quit()
            return False
        elif resp == Gtk.ResponseType.YES:
            for c in dirty_canvases:
                if not self.save_document(c):
                    return True
            Gtk.main_quit()
            return False
        return True

    def is_split_active(self):
        return self.split_right_canvas is not None

    def current_canvas(self):
        if self.active_canvas_override and self.active_canvas_override in self.all_canvases:
            return self.active_canvas_override
        page_idx = self.notebook.get_current_page()
        if page_idx < 0:
            return None
        return self._extract_canvas(self.notebook.get_nth_page(page_idx))

    def get_diff_peer_canvas(self, canvas):
        if len(self.all_canvases) < 2:
            return None
        if self.split_right_canvas is not None:
            if canvas == self.split_right_canvas:
                page_idx = self.notebook.get_current_page()
                return self._extract_canvas(self.notebook.get_nth_page(page_idx)) if page_idx >= 0 else None
            return self.split_right_canvas
        cur_idx = self.all_canvases.index(canvas)
        peer_idx = 1 if cur_idx == 0 else 0
        return self.all_canvases[peer_idx]

    def get_diff_peer_data(self, canvas):
        if not self.btn_diff.get_active() and not self.is_split_active():
            return None
        peer = self.get_diff_peer_canvas(canvas)
        return peer.doc.data if peer else None

    def _build_tab_header(self, canvas):
        hbox = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=6)
        lbl = Gtk.Label(label=canvas.doc.title)
        self.tab_labels[canvas] = lbl

        btn_close = Gtk.Button(label="×")
        btn_close.set_relief(Gtk.ReliefStyle.NONE)
        btn_close.set_focus_on_click(False)
        btn_close.connect("clicked", lambda _, c=canvas: self.close_document(c))

        hbox.pack_start(lbl, True, True, 0)
        hbox.pack_end(btn_close, False, False, 0)
        hbox.show_all()
        return hbox

    def add_document(self, doc: HexDocument):
        canvas = HexCanvas(doc, self)
        canvas.show_decimal = self.btn_dec.get_active()
        canvas.le16_mode = self.btn_le16.get_active()
        self.all_canvases.append(canvas)

        container = self._wrap_canvas_with_scrollbar(canvas)
        tab_header = self._build_tab_header(canvas)
        idx = self.notebook.append_page(container, tab_header)
        self.notebook.show_all()
        self.notebook.set_current_page(idx)
        self.active_canvas_override = canvas
        self.refresh_bookmark_panel()
        canvas.grab_focus()

    def refresh_tab_title(self, canvas):
        mark = "*" if canvas.doc.modified else ""
        text = f"{mark}{canvas.doc.title}"
        if canvas in self.tab_labels:
            self.tab_labels[canvas].set_text(text)
        if canvas == self.split_right_canvas:
            self.right_title_lbl.set_text(f"Karşılaştırma: {text}")

    def close_document(self, canvas):
        if canvas not in self.all_canvases:
            return

        if canvas.doc.modified:
            dialog = Gtk.MessageDialog(
                transient_for=self,
                flags=Gtk.DialogFlags.MODAL,
                message_type=Gtk.MessageType.WARNING,
                buttons=Gtk.ButtonsType.NONE,
                text=f"'{canvas.doc.title}' dosyasında kaydedilmemiş değişiklikler var.",
            )
            dialog.format_secondary_text("Kapatmadan önce değişiklikleri kaydetmek ister misiniz?")
            dialog.add_buttons(
                "Kaydetmeden Kapat", Gtk.ResponseType.NO,
                "İptal", Gtk.ResponseType.CANCEL,
                "Kaydet", Gtk.ResponseType.YES,
            )
            resp = dialog.run()
            dialog.destroy()

            if resp == Gtk.ResponseType.CANCEL or resp == Gtk.ResponseType.DELETE_EVENT:
                return
            elif resp == Gtk.ResponseType.YES:
                if not self.save_document(canvas):
                    return

        if canvas == self.split_right_canvas:
            self.btn_split.set_active(False)

        parent_box = canvas.get_parent()
        page_num = self.notebook.page_num(parent_box)
        if page_num != -1:
            self.notebook.remove_page(page_num)

        self.all_canvases.remove(canvas)
        self.tab_labels.pop(canvas, None)
        if self.active_canvas_override == canvas:
            self.active_canvas_override = None

        if len(self.all_canvases) == 0:
            self.add_document(HexDocument())
        else:
            cur = self.current_canvas()
            if cur:
                self.refresh_bookmark_panel()
                cur.grab_focus()
                cur.queue_draw()

    def on_toggle_split_view(self, button):
        active = button.get_active()
        if active:
            if len(self.all_canvases) < 2:
                button.set_active(False)
                return

            cur_idx = self.notebook.get_current_page()
            right_page_idx = 1 if cur_idx == 0 else 0
            right_container = self.notebook.get_nth_page(right_page_idx)
            right_canvas = self._extract_canvas(right_container)
            if not right_canvas:
                button.set_active(False)
                return

            self.notebook.remove_page(right_page_idx)
            self.split_right_canvas = right_canvas
            mark = "*" if right_canvas.doc.modified else ""
            self.right_title_lbl.set_text(f"Karşılaştırma: {mark}{right_canvas.doc.title}")
            self.right_box.pack_start(right_container, True, True, 0)
            self.paned.pack2(self.right_box, resize=True, shrink=False)
            self.paned.show_all()

            alloc = self.paned.get_allocation()
            self.paned.set_position(max(300, alloc.width // 2))

            left_canvas = self._extract_canvas(self.notebook.get_nth_page(self.notebook.get_current_page()))
            if left_canvas:
                right_canvas.scroll_row = left_canvas.scroll_row
                right_canvas.doc.cursor = min(len(right_canvas.doc.data) - 1, left_canvas.doc.cursor)
                left_canvas.queue_draw()
                right_canvas.queue_draw()
        else:
            if self.split_right_canvas is not None:
                rc = self.split_right_canvas
                right_container = rc.get_parent()
                self.split_right_canvas = None
                self.right_box.remove(right_container)
                self.paned.remove(self.right_box)

                tab_header = self._build_tab_header(rc)
                self.refresh_tab_title(rc)
                self.notebook.append_page(right_container, tab_header)
                self.notebook.show_all()

                cur = self._extract_canvas(self.notebook.get_nth_page(self.notebook.get_current_page()))
                if cur:
                    self.active_canvas_override = cur
                    self.refresh_bookmark_panel()
                    cur.grab_focus()
                    cur.queue_draw()

    def sync_split_from(self, source_canvas, sync_cursor=False):
        if self.split_right_canvas is None:
            return
        left_canvas = self._extract_canvas(self.notebook.get_nth_page(self.notebook.get_current_page()))
        target = self.split_right_canvas if source_canvas == left_canvas else left_canvas
        if not target or target == source_canvas:
            return

        target.scroll_row = min(max(0, target.total_rows() - 1), source_canvas.scroll_row)
        if sync_cursor and len(target.doc.data) > 0:
            target.doc.cursor = min(len(target.doc.data) - 1, source_canvas.doc.cursor)
            target.doc.sel_anchor = None
            target.doc.clear_input_buffers()
            target.ensure_cursor_visible()
        target.queue_draw()

    def on_toggle_decimal(self, button):
        active = button.get_active()
        for canvas in self.all_canvases:
            canvas.show_decimal = active
            if not active:
                canvas.edit_pane = "hex"
            canvas.doc.clear_input_buffers()
            canvas.queue_draw()

    def on_toggle_le16(self, button):
        active = button.get_active()
        if active and not self.btn_dec.get_active():
            self.btn_dec.set_active(True)
        for canvas in self.all_canvases:
            canvas.le16_mode = active
            canvas.doc.clear_input_buffers()
            canvas.queue_draw()

    def on_toggle_diff(self, button):
        for canvas in self.all_canvases:
            canvas.queue_draw()

    def jump_next_diff(self):
        canvas = self.current_canvas()
        peer = self.get_diff_peer_canvas(canvas) if canvas else None
        if not canvas or not peer:
            return

        if not self.btn_diff.get_active():
            self.btn_diff.set_active(True)

        d1 = canvas.doc.data
        d2 = peer.doc.data
        if len(d1) == 0:
            return

        def is_diff_at(idx):
            if idx >= len(d1) or idx >= len(d2):
                return True
            return d1[idx] != d2[idx]

        pos = canvas.doc.cursor
        while pos < len(d1) and is_diff_at(pos):
            pos += 1

        found = -1
        for i in range(pos, len(d1)):
            if is_diff_at(i):
                found = i
                break
        if found == -1:
            for i in range(0, min(canvas.doc.cursor + 1, len(d1))):
                if is_diff_at(i):
                    found = i
                    break

        if found != -1:
            end_block = found
            while end_block + 1 < len(d1) and is_diff_at(end_block + 1):
                end_block += 1
            canvas.doc.sel_anchor = found
            canvas.doc.cursor = end_block
            canvas.doc.clear_input_buffers()
            canvas.ensure_cursor_visible()
            self.sync_split_from(canvas, sync_cursor=True)
            canvas.queue_draw()

    def jump_prev_diff(self):
        canvas = self.current_canvas()
        peer = self.get_diff_peer_canvas(canvas) if canvas else None
        if not canvas or not peer:
            return

        if not self.btn_diff.get_active():
            self.btn_diff.set_active(True)

        d1 = canvas.doc.data
        d2 = peer.doc.data

        def is_diff_at(idx):
            if idx >= len(d1) or idx >= len(d2):
                return True
            return d1[idx] != d2[idx]

        pos = canvas.doc.cursor
        while pos >= 0 and is_diff_at(pos):
            pos -= 1

        found = -1
        for i in range(pos, -1, -1):
            if is_diff_at(i):
                found = i
                break
        if found == -1:
            for i in range(len(d1) - 1, max(canvas.doc.cursor - 1, -1), -1):
                if is_diff_at(i):
                    found = i
                    break

        if found != -1:
            start_block = found
            while start_block - 1 >= 0 and is_diff_at(start_block - 1):
                start_block -= 1
            canvas.doc.sel_anchor = start_block
            canvas.doc.cursor = found
            canvas.doc.clear_input_buffers()
            canvas.ensure_cursor_visible()
            self.sync_split_from(canvas, sync_cursor=True)
            canvas.queue_draw()

    def on_load_tbl_clicked(self, widget):
        dialog = Gtk.FileChooserDialog(
            title="Karakter Tablosu (.tbl) Seç",
            parent=self,
            action=Gtk.FileChooserAction.OPEN,
        )
        dialog.add_buttons(Gtk.STOCK_CANCEL, Gtk.ResponseType.CANCEL, Gtk.STOCK_OPEN, Gtk.ResponseType.OK)
        flt = Gtk.FileFilter()
        flt.set_name("TBL Dosyaları (*.tbl)")
        flt.add_pattern("*.tbl")
        dialog.add_filter(flt)

        if dialog.run() == Gtk.ResponseType.OK:
            self.load_tbl_file(dialog.get_filename())
        dialog.destroy()

    def load_tbl_file(self, filepath):
        new_map = {}
        new_rev = {}
        with open(filepath, "r", encoding="utf-8", errors="replace") as f:
            for line in f:
                line = line.rstrip("\r\n")
                if "=" not in line or line.startswith(";"):
                    continue
                hex_part, char_part = line.split("=", 1)
                hex_part = hex_part.strip()
                if len(hex_part) == 2:
                    try:
                        bval = int(hex_part, 16)
                        new_map[bval] = char_part
                        if len(char_part) == 1 and char_part not in new_rev:
                            new_rev[char_part] = bval
                    except ValueError:
                        pass
        self.tbl_map = new_map
        self.rev_tbl_map = new_rev
        self.tbl_name = os.path.basename(filepath)
        for c in self.all_canvases:
            c.queue_draw()

    def open_goto_dialog(self):
        canvas = self.current_canvas()
        if not canvas:
            return

        dialog = Gtk.Dialog(title="Offset / CPU Adresine Git (Ctrl+G)", parent=self, flags=Gtk.DialogFlags.MODAL)
        dialog.add_buttons(Gtk.STOCK_CANCEL, Gtk.ResponseType.CANCEL, "Git", Gtk.ResponseType.OK)
        dialog.set_default_response(Gtk.ResponseType.OK)

        box = dialog.get_content_area()
        box.set_spacing(8)
        box.set_border_width(12)

        lbl = Gtk.Label(label="Dosya Offset'i (örn: 18010) veya NES CPU Adresi (örn: $A120):")
        lbl.set_xalign(0)
        entry = Gtk.Entry()
        entry.set_activates_default(True)

        box.add(lbl)
        box.add(entry)
        dialog.show_all()

        if dialog.run() == Gtk.ResponseType.OK:
            raw_in = entry.get_text().strip()
            is_cpu = raw_in.startswith("$")
            raw = raw_in.replace("0x", "").replace("$", "")
            try:
                val = int(raw, 16)
                addr = cpu_to_file_offset(val, canvas.doc.cursor) if is_cpu else val
                if 0 <= addr < len(canvas.doc.data):
                    canvas.doc.cursor = addr
                    canvas.doc.sel_anchor = None
                    canvas.doc.clear_input_buffers()
                    canvas.ensure_cursor_visible()
                    self.sync_split_from(canvas, sync_cursor=True)
                    canvas.queue_draw()
            except ValueError:
                pass
        dialog.destroy()
        canvas.grab_focus()

    def open_find_dialog(self):
        canvas = self.current_canvas()
        if not canvas:
            return

        dialog = Gtk.Dialog(title="Bul (Ctrl+F)", parent=self, flags=Gtk.DialogFlags.MODAL)
        dialog.add_buttons(Gtk.STOCK_CANCEL, Gtk.ResponseType.CANCEL, "Bul", Gtk.ResponseType.OK)
        dialog.set_default_response(Gtk.ResponseType.OK)

        box = dialog.get_content_area()
        box.set_spacing(8)
        box.set_border_width(12)

        radio_hex = Gtk.RadioButton.new_with_label_from_widget(None, "Hex Dizisi (örn: 10 A1 20)")
        radio_le16 = Gtk.RadioButton.new_with_label_from_widget(radio_hex, "16-bit Little-Endian Decimal (örn: 41232)")
        radio_txt = Gtk.RadioButton.new_with_label_from_widget(
            radio_hex, f"Metin ({self.tbl_name})"
        )
        entry = Gtk.Entry()
        entry.set_activates_default(True)
        entry.set_width_chars(28)

        box.add(radio_hex)
        box.add(radio_le16)
        box.add(radio_txt)
        box.add(entry)
        dialog.show_all()

        if dialog.run() == Gtk.ResponseType.OK:
            query = entry.get_text().strip()
            if radio_hex.get_active():
                cleaned = re.sub(r"0x", "", query, flags=re.IGNORECASE)
                tokens = re.findall(r"[0-9A-Fa-f]{2}", cleaned)
                if tokens:
                    self.last_search_bytes = bytes(int(t, 16) for t in tokens)
                    self.find_next(start_from_cursor=True)
            elif radio_le16.get_active():
                nums = re.findall(r"\d+", query)
                buf = bytearray()
                for n_str in nums:
                    val16 = int(n_str) & 0xFFFF
                    buf.append(val16 & 0xFF)
                    buf.append((val16 >> 8) & 0xFF)
                if buf:
                    self.last_search_bytes = bytes(buf)
                    self.find_next(start_from_cursor=True)
            else:
                if query:
                    if self.rev_tbl_map:
                        encoded = [self.rev_tbl_map[ch] for ch in query if ch in self.rev_tbl_map]
                        self.last_search_bytes = bytes(encoded)
                    else:
                        self.last_search_bytes = query.encode("ascii", errors="ignore")
                    if self.last_search_bytes:
                        self.find_next(start_from_cursor=True)

        dialog.destroy()
        canvas.grab_focus()

    def find_next(self, start_from_cursor=False):
        canvas = self.current_canvas()
        if not canvas or not self.last_search_bytes:
            return
        data = canvas.doc.data
        start_pos = canvas.doc.cursor if start_from_cursor else canvas.doc.cursor + 1
        idx = data.find(self.last_search_bytes, start_pos)
        if idx == -1 and start_pos > 0:
            idx = data.find(self.last_search_bytes, 0)
        if idx != -1:
            canvas.doc.sel_anchor = idx
            canvas.doc.cursor = idx + len(self.last_search_bytes) - 1
            canvas.doc.clear_input_buffers()
            canvas.ensure_cursor_visible()
            self.sync_split_from(canvas, sync_cursor=True)
            canvas.queue_draw()

    def on_open_clicked(self, widget):
        dialog = Gtk.FileChooserDialog(
            title="NES ROM Seç", parent=self, action=Gtk.FileChooserAction.OPEN
        )
        dialog.add_buttons(Gtk.STOCK_CANCEL, Gtk.ResponseType.CANCEL, Gtk.STOCK_OPEN, Gtk.ResponseType.OK)
        if dialog.run() == Gtk.ResponseType.OK:
            self.add_document(HexDocument(dialog.get_filename()))
        dialog.destroy()

    def save_document(self, canvas):
        if not canvas:
            return False
        if not canvas.doc.filepath:
            return self.save_document_as(canvas)
        with open(canvas.doc.filepath, "wb") as f:
            f.write(canvas.doc.data)
        canvas.doc.modified = False
        canvas.doc.save_bookmarks()
        self.refresh_tab_title(canvas)
        return True

    def save_document_as(self, canvas):
        if not canvas:
            return False
        dialog = Gtk.FileChooserDialog(
            title="Farklı Kaydet", parent=self, action=Gtk.FileChooserAction.SAVE
        )
        dialog.set_do_overwrite_confirmation(True)
        dialog.add_buttons(Gtk.STOCK_CANCEL, Gtk.ResponseType.CANCEL, Gtk.STOCK_SAVE, Gtk.ResponseType.OK)
        if canvas.doc.filepath:
            dialog.set_filename(canvas.doc.filepath)
        else:
            dialog.set_current_name("ct2_edited.nes")

        saved = False
        if dialog.run() == Gtk.ResponseType.OK:
            new_path = dialog.get_filename()
            canvas.doc.filepath = new_path
            canvas.doc.title = os.path.basename(new_path)
            with open(new_path, "wb") as f:
                f.write(canvas.doc.data)
            canvas.doc.modified = False
            canvas.doc.save_bookmarks()
            self.refresh_tab_title(canvas)
            saved = True
        dialog.destroy()
        return saved

    def save_current(self):
        self.save_document(self.current_canvas())

    def save_current_as(self):
        self.save_document_as(self.current_canvas())

    def on_switch_page(self, notebook, page, page_num):
        canvas = self._extract_canvas(page)
        if not canvas:
            return
        self.active_canvas_override = canvas
        if self.split_right_canvas is not None:
            canvas.queue_draw()
            self.split_right_canvas.queue_draw()
        self.update_status(canvas)
        self.refresh_bookmark_panel()

    def update_status(self, canvas=None):
        canvas = canvas or self.current_canvas()
        if not canvas or len(canvas.doc.data) == 0:
            return
        addr = canvas.doc.cursor
        val = canvas.doc.data[addr]
        lo = val
        hi = canvas.doc.data[addr + 1] if (addr + 1) < len(canvas.doc.data) else 0
        val16_le = lo | (hi << 8)
        bank, cpu_addr = file_offset_to_cpu(addr)

        pane_lbl = "DEC-LE16" if (canvas.edit_pane == "dec" and canvas.le16_mode) else (
            "DEC-8" if canvas.edit_pane == "dec" else "HEX"
        )

        sel_start, sel_end = canvas.doc.selection_range()
        sel_len = sel_end - sel_start + 1
        sel_info = f" | Seçili: {sel_len}B" if sel_len > 1 else ""

        tbl_info = ""
        if canvas.table_block is not None:
            tb = canvas.table_block
            tbl_info = f" | Tablo: [{tb['name']} @ {tb['stride']}B]"

        char_tbl = self.tbl_map.get(val, "")
        char_info = f" | TBL: '{char_tbl}'" if char_tbl else ""

        diff_info = ""
        other_data = self.get_diff_peer_data(canvas)
        if other_data is not None:
            if addr < len(other_data):
                other_val = other_data[addr]
                if other_val != val:
                    diff_info = f" | Diff: 0x{val:02X} != 0x{other_val:02X}"
            else:
                diff_info = " | Diff: EOF sonrası"

        msg = (
            f"[{canvas.doc.title}] ({pane_lbl}) Offset: 0x{addr:06X} ({addr}) | "
            f"Bank: 0x{bank:02X} | CPU: ${cpu_addr:04X} | "
            f"8-bit: 0x{val:02X} ({val}) | LE16: {val16_le} (0x{val16_le:04X})"
            f"{sel_info}{tbl_info}{char_info}{diff_info}"
        )
        ctx = self.statusbar.get_context_id("info")
        self.statusbar.pop(ctx)
        self.statusbar.push(ctx, msg)


if __name__ == "__main__":
    win = CT2HexEditor()
    win.show_all()
    Gtk.main()