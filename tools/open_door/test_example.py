# SPDX-License-Identifier: Apache-2.0
"""Unit tests for example.py, without Lean."""

from __future__ import annotations

import contextlib
import hashlib
import io
import pathlib
import tempfile
import unittest
from unittest import mock

from tools.open_door import example, listing, long_code, shifted


KEEP_WORDS = [
    0xA9BE7BFD, 0x910003FD, 0xFD000FE8, 0xFD400008,
    0xF9000BF3, 0xAA0103F3, 0xD63F0040, 0xFD000268,
    0xF9400BF3, 0xFD400FE8, 0xA8C27BFD, 0xD65F03C0,
]

DOWN_WORDS = [
    0xB40000E0, 0xA9BF7BF3, 0xAA0003F3, 0xD1000400,
    0x97FFFFFC, 0x8B130000, 0xA8C17BF3, 0xD65F03C0,
]

TEXT_SIZE_WORDS = [
    0xB40000E0, 0xA9BF7BFD, 0x910003FD, 0x94000009,
    0x91000400, 0xA8C17BFD, 0xD65F03C0, 0xD2800000,
    0xD65F03C0,
]


class ExampleCall(unittest.TestCase):
    def assertRefused(self, name, words, start, desc, expected_line: int, *substrings: str):
        with self.assertRaises(ValueError) as ctx:
            example.write(name, words, start, desc)
        msg = str(ctx.exception)
        self.assertIn(f"line {expected_line}", msg)
        # Single sentence check (no newlines)
        self.assertNotIn("\n", msg)
        for sub in substrings:
            self.assertIn(sub.lower(), msg.lower())

    def test_a_long_function_in_blocks(self):
        """Above LONG instructions, and only without further code, Lean is asked for blocks of the list."""
        words = list(range(1, long_code.LONG + 2))
        short = example.write("f", words[:-1], 0x5A0, "x0 = 1\n")
        long = example.write("f", words, 0x5A0, "x0 = 1\n")
        other = example.write("f", words, 0x5A0, "x0 = 1\ncode 0x3000 = d65f03c0\n")
        for text in (short, other):
            self.assertIn("def words_ :", text)
            self.assertIn("theorem checked : Platform.Linked.valid mapping page sites stopPC = true := by decide +kernel", text)
            self.assertNotIn("PlatformWords", text)
            self.assertNotIn("code_linked", text)
        self.assertIn("import CertiFFI.Card.Entry.CallSafety.PlatformWords\n", long)
        self.assertNotIn("words_ ", long.replace("code_words ", ""))
        self.assertIn(f"def sites : List Nat := Platform.Linked.sitesFrom {0x5A0} {len(words)}", long)
        self.assertIn("(ret := stopPC) code_linked", long)
        self.assertIn(":= Steps.f.decoded.trans ", long)
        self.assertIn("(alignedBoth_of_listing (t := OpenDoor.f.listing) (w := OpenDoor.f.width) OpenDoor.f.aligned) l", long)
        self.assertNotIn("alignedBoth_of_listing", short)
        self.assertIn("  header.aligned_everywhere (by decide +kernel) l\n", short)
        found = [int(x, 16) for line in long.splitlines() if line.startswith("def code_") and ":= [" in line for x in line.split(":= [")[1][:-1].split(", ")]
        self.assertEqual(found, words)

    def test_deterministic_same_text_twice(self):
        desc = (
            "x0 = 0x100000000\n"
            "x1 = 0x100000008\n"
            "x2 = 0x600\n"
            "sp = 0x100001000\n"
            "stack 544\n"
            "u64 0x100000000 = 0x7ff8000000000042\n"
            "write 0x100000000 8\n"
            "write 0x100000008 8\n"
            "code 0x600 = d65f03c0\n"
        )
        t1 = example.write("keep", KEEP_WORDS, 0x5A0, desc)
        t2 = example.write("keep", KEEP_WORDS, 0x5A0, desc)
        self.assertEqual(t1, t2)

    def test_no_forbidden_constructs_and_one_hole_per_line(self):
        desc = (
            "x0 = 0x100000000\n"
            "sp = 0x2000\n"
            "stack 528\n"
            "u8 0x100000000 = 0x61, 0x62, 0x63, 0x64, 0\n"
            "code 0x10000100 = 0\n"
        )
        text = example.write("text_size", TEXT_SIZE_WORDS, 0x100000D0, desc)
        for bad in ("sorry", "admit", "native_decide", "bv_decide", "axiom ", "unsafe ", "#print", "#eval"):
            self.assertNotIn(bad, text)
        hole_lines = [ln for ln in text.splitlines() if "?_" in ln]
        # Exclude the module docstring line mentioning `?_`
        code_hole_lines = [ln for ln in hole_lines if not ln.strip().startswith("Everything that follows") and not ln.strip().startswith("/-!")]
        self.assertGreater(len(code_hole_lines), 0)
        for ln in code_hole_lines:
            # Strip trailing comment when counting holes
            code_part = ln.split("--", 1)[0]
            self.assertEqual(code_part.count("?_"), 1, f"expected 1 hole on line: {ln}")
            self.assertIn("--", ln, f"expected plain-English comment on hole line: {ln}")
        self.assertIn("theorem Example.can_hold", text)
        self.assertIn("theorem Example.runs", text)

    def test_sp_not_multiple_of_16(self):
        desc = "x0 = 100\nsp = 0x2008\nstack 1600\n"
        self.assertRefused("down", DOWN_WORDS, 0x80000818, desc, 2, "multiple of 16")

    def test_stack_size_not_multiple_of_16(self):
        desc = "sp = 0x2000\nstack 520\n"
        self.assertRefused("down", DOWN_WORDS, 0x80000818, desc, 2, "multiple of 16")

    def test_sp_too_low_for_stack(self):
        desc = "sp = 0x200\nstack 528\n"
        self.assertRefused("down", DOWN_WORDS, 0x80000818, desc, 2, "too low")

    def test_stack_without_sp(self):
        desc = "x0 = 10\nstack 544\n"
        self.assertRefused("down", DOWN_WORDS, 0x80000818, desc, 2, "sp")

    def test_overlapping_memory_areas(self):
        desc = (
            "u64 0x100000000 = 1, 2\n"
            "u32 0x10000000c = 3\n"
        )
        self.assertRefused("keep", KEEP_WORDS, 0x5A0, desc, 2, "overlaps")

    def test_overlapping_write_areas(self):
        desc = (
            "write 0x100000000 16\n"
            "write 0x100000008 8\n"
        )
        self.assertRefused("keep", KEEP_WORDS, 0x5A0, desc, 2, "overlaps")

    def test_stack_overlaps_write(self):
        desc = (
            "write 0x100000000 16\n"
            "sp = 0x100000220\n"
            "stack 544\n"
        )
        self.assertRefused("keep", KEEP_WORDS, 0x5A0, desc, 3, "overlaps", "stack")

    def test_stack_overlaps_memory(self):
        desc = (
            "u64 0x100000000 = 5\n"
            "sp = 0x100000220\n"
            "stack 544\n"
        )
        self.assertRefused("keep", KEEP_WORDS, 0x5A0, desc, 3, "overlaps", "stack")

    def test_u64_and_write_same_range_allowed(self):
        desc = (
            "u64 0x100000000 = 5\n"
            "write 0x100000000 8\n"
        )
        text = example.write("keep", KEEP_WORDS, 0x5A0, desc)
        self.assertIn("theorem read_0", text)
        self.assertIn("theorem write_0", text)

    def test_memory_on_main_code_page(self):
        desc = "u64 0x800 = 5\n"
        self.assertRefused("keep", KEEP_WORDS, 0x5A0, desc, 1, "code")

    def test_write_on_main_code_page(self):
        desc = "write 0x900 8\n"
        self.assertRefused("keep", KEEP_WORDS, 0x5A0, desc, 1, "code")

    def test_stack_on_main_code_page(self):
        desc = "sp = 0x1000\nstack 544\n"
        self.assertRefused("keep", KEEP_WORDS, 0x5A0, desc, 2, "code")

    def test_range_on_extra_code_page(self):
        desc = (
            "code 0x7000 = d65f03c0\n"
            "write 0x7800 8\n"
        )
        self.assertRefused("keep", KEEP_WORDS, 0x5A0, desc, 2, "code")

    def test_extra_code_on_earlier_data_page(self):
        desc = (
            "write 0x7800 8\n"
            "code 0x7000 = d65f03c0\n"
        )
        self.assertRefused("keep", KEEP_WORDS, 0x5A0, desc, 2, "code")

    def test_number_too_large_u8(self):
        desc = "u8 0x100000000 = 1, 256\n"
        self.assertRefused("text_size", TEXT_SIZE_WORDS, 0x100000D0, desc, 1, "too large")

    def test_number_too_large_u16(self):
        desc = f"u16 0x100000000 = {1 << 16}\n"
        self.assertRefused("text_size", TEXT_SIZE_WORDS, 0x100000D0, desc, 1, "too large")

    def test_number_too_large_u32(self):
        desc = "u32 0x100000000 = 0x100000000\n"
        self.assertRefused("text_size", TEXT_SIZE_WORDS, 0x100000D0, desc, 1, "too large")

    def test_number_too_large_u64(self):
        desc = "u64 0x100000000 = 0x10000000000000000\n"
        self.assertRefused("text_size", TEXT_SIZE_WORDS, 0x100000D0, desc, 1, "too large")

    def test_number_too_large_register(self):
        desc = "x0 = 0x10000000000000000\n"
        self.assertRefused("down", DOWN_WORDS, 0x80000818, desc, 1, "too large")

    def test_number_too_large_code_word(self):
        desc = "code 0x600 = 1d65f03c0\n"
        self.assertRefused("keep", KEEP_WORDS, 0x5A0, desc, 1, "too large")

    def test_number_too_large_address(self):
        desc = "write 0x1000000000000 8\n"
        self.assertRefused("keep", KEEP_WORDS, 0x5A0, desc, 1, "too large")

    def test_code_word_twice_against_main(self):
        desc = "code 0x5a4 = d65f03c0\n"
        self.assertRefused("keep", KEEP_WORDS, 0x5A0, desc, 1, "twice")

    def test_code_word_twice_between_code_lines(self):
        desc = (
            "code 0x600 = d65f03c0, d65f03c0\n"
            "code 0x604 = d65f03c0\n"
        )
        self.assertRefused("keep", KEEP_WORDS, 0x5A0, desc, 2, "twice")

    def test_register_set_twice(self):
        desc = "x0 = 1\nx0 = 2\n"
        self.assertRefused("down", DOWN_WORDS, 0x80000818, desc, 2, "twice")

    def test_sp_set_twice(self):
        desc = "sp = 0x2000\nsp = 0x3000\n"
        self.assertRefused("down", DOWN_WORDS, 0x80000818, desc, 2, "twice")

    def test_stack_set_twice(self):
        desc = "sp = 0x2000\nstack 544\nstack 544\n"
        self.assertRefused("down", DOWN_WORDS, 0x80000818, desc, 3, "twice")

    def test_x30_refused(self):
        desc = "x30 = 0x5000\n"
        self.assertRefused("down", DOWN_WORDS, 0x80000818, desc, 1, "x30")

    def test_unaligned_code_addr(self):
        desc = "code 0x602 = d65f03c0\n"
        self.assertRefused("keep", KEEP_WORDS, 0x5A0, desc, 1, "multiple of 4")

    def test_comments_and_blank_lines_ignored(self):
        desc = (
            "\n"
            "# comment line\n"
            "x0 = 100  # inline comment\n"
            "-- another comment\n"
            "sp = 0x2000 -- inline dash comment\n"
            "stack 1600\n"
        )
        text = example.write("down", DOWN_WORDS, 0x80000818, desc)
        self.assertIn("theorem reg_x0 : start.regs.gpr[0] = 0x64#64", text)
        self.assertIn("theorem stack_given : StackGiven 1600", text)

    def test_no_stack_function(self):
        desc = "x0 = 42\nu32 0x100000000 = 1, 2\n"
        text = example.write("down", DOWN_WORDS, 0x80000818, desc)
        self.assertIn("fun h => absurd stack_eq h", text)
        self.assertIn("theorem read_0_elem", text)

    def test_multiple_disjoint_write_and_ro_pages(self):
        desc = (
            "sp = 0x2000\n"
            "stack 544\n"
            "write 0x100000000 8\n"
            "write 0x200000000 16\n"
            "u64 0x300000000 = 7\n"
            "u64 0x400000000 = 9\n"
        )
        text = example.write("keep", KEEP_WORDS, 0x5A0, desc)
        self.assertIn("abbrev writableRange", text)
        self.assertIn("theorem writable_pages_0", text)
        self.assertIn("theorem writable_pages_1", text)
        self.assertIn("theorem writable_pages_2", text)
        self.assertIn("theorem write_0", text)
        self.assertIn("theorem write_1", text)
        self.assertIn("theorem read_0", text)
        self.assertIn("theorem read_1", text)


    TEXT = "x0 = 0x64\nsp = 0x2000  -- the top\nstack 1600\n"

    def command(self, folder, start=TEXT):
        (pathlib.Path(folder) / "down.elf").write_bytes(b"no program")
        (pathlib.Path(folder) / "down.start").write_text(start)
        out = io.StringIO()
        with mock.patch.object(listing, "read", lambda path, name: ("digest", 0x80000818, DOWN_WORDS, {})), contextlib.redirect_stdout(out):
            example.main(["--elf", f"{folder}/down.elf", "--function", "down", "--start", f"{folder}/down.start", "--dir", folder])
        return out.getvalue(), (pathlib.Path(folder) / "OpenDoor/down/Example.lean").read_text()

    def test_the_command_writes_the_file_and_names_the_holes(self):
        with tempfile.TemporaryDirectory() as folder:
            said, text = self.command(folder)
        lines = text.split("\n")
        named = [int(n) for n in said.split("lines ")[1].split(".")[0].split(", ")]
        self.assertEqual(len(named), 31)
        self.assertEqual(named, [i for i, line in enumerate(lines, 1) if "?_ --" in line])
        self.assertIn("  sp = 0x2000  -- the top", lines)          # The text stands in the file, so nobody has to guess it later.

    def test_an_example_that_is_there_stays(self):
        with tempfile.TemporaryDirectory() as folder:
            self.command(folder)
            file = pathlib.Path(folder) / "OpenDoor/down/Example.lean"
            file.write_text("my work")
            with self.assertRaises(SystemExit) as stop:
                self.command(folder)
            self.assertIn("is there already", str(stop.exception))
            self.assertEqual(file.read_text(), "my work")

    def test_a_wrong_text_leaves_no_file(self):
        with tempfile.TemporaryDirectory() as folder:
            with self.assertRaises(SystemExit) as stop:
                self.command(folder, "sp = 0x2008\n")
            self.assertIn("ERROR: line 1: sp", str(stop.exception))
            self.assertFalse((pathlib.Path(folder) / "OpenDoor").exists())
            for bad in ("x0 = 1 -- /- open\n", "x0 = 1 -- -/ shut\n"):
                with self.assertRaises(SystemExit) as stop:
                    self.command(folder, bad)
                self.assertIn("must not contain", str(stop.exception))

    def test_the_example_stands_where_the_load_says(self):
        text = example.write("down", DOWN_WORDS, 0x80000818, self.TEXT)
        self.assertIn("theorem placed_base : load_.Placed base", text)
        self.assertLess(text.index("abbrev load_ : Load"), text.index("theorem placed_base"))
        self.assertIn("does not stand at 0x80000818", text)

    def test_no_raised_limits(self):
        text = example.write("down", DOWN_WORDS, 0x80000818, self.TEXT)
        self.assertNotIn("maxRecDepth", text)
        self.assertNotIn("maxHeartbeats", text)
        self.assertEqual(text.count("/-"), text.count("-/"))


    def test_the_guard_has_a_line_of_its_own(self):
        """With `guard` in the header `nofun` proves nothing there: a guard is somewhere, and Lean must compare its place with the code."""
        text = example.write("down", DOWN_WORDS, 0x80000818, self.TEXT)
        self.assertIn("theorem outside_ok : OutsideCode 0 (guardData base header.guard guard)", text)
        self.assertEqual(text.count("using small_ok), outside_ok,"), 2)
        self.assertNotIn("using small_ok), nofun,", text)

    def test_the_claim_is_the_one_that_this_file_knows(self):
        """`example.py` writes down what `Example` and `CertifiedJoint` ask for, and the fields of `Held`. If one of them changes, fill three new files (down, text_size, keep), let Lean read them, and only then
        put the new number here."""
        text = (pathlib.Path(__file__).parents[2] / "CertiFFI/Card/Entry/CallSafety/JointClaim.lean").read_text(encoding="utf-8")
        parts = [text[text.index(name):].split("\n\n")[0] for name in ("def Example (load", "structure CertifiedJoint", "structure Held")]
        self.assertEqual(hashlib.sha256("".join(parts).encode()).hexdigest()[:16], "1a4c7aacac65ae41")

class Holes(unittest.TestCase):
    def test_a_mark_in_the_authors_text_is_no_hole(self):
        self.assertEqual(example.holes_of("import A\n/-! mine:\nx0 = 1 # why ?_\n-/\ntheorem a := ?_\n-- ?_\ntheorem b := by\n  exact ?_\n"), [5, 8])
        self.assertEqual(example.holes_of("a := ?_\nb\n"), [1])


if __name__ == "__main__":
    unittest.main()
