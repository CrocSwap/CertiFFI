# SPDX-License-Identifier: Apache-2.0
"""Tests of jump_table.py (without Lean): the forms that GCC writes for a `switch`, and what is refused. The words are from `gcc -O0`, `-O2` and `-Os` on own C."""
import contextlib
import io
from pathlib import Path
import struct
import tempfile
import unittest
from unittest import mock

from . import jump_table, listing, paths, shifted
from .test_constants import AT, filled
from .test_open_door import PC as FIXED, program as static
from .test_shifted import TEXT, add_imm, adrp, program

PC, TAB = 0x80000670, 0x800006E0
BR, RET = 0xD61F0060, 0xD65F03C0
ADRP, ADD, LDRB, ADR, SXTB = 0x90000003, 0x911B8063, 0x38604863, 0x10000060, 0x8B238803
CODE = (0x7100141F, 0x54000069, 0xAA0103E0, RET, ADRP, ADD, LDRB, ADR, SXTB, BR, *(0xAA0203E0, RET) * 6)
BYTES = bytes([2, 4, 6, 8, 10, 0])
LANDS = (12, 14, 16, 18, 20, 10)


def read(words=CODE, tables=(("tab", TAB, BYTES),), at=None):
    rows, _ = listing.rows_of("pick", words)
    return jump_table.read(rows, PC, words.index(BR) if at is None else at, tables, listing.Facts.writes)


def swap(i, word):
    return (*CODE[:i], word, *CODE[i + 1:])


class JumpTableTests(unittest.TestCase):
    def test_bytes(self):
        self.assertEqual(read(), jump_table.Jump("tab", TAB, 1, LANDS))

    def test_only_the_named_table_that_the_code_reads(self):
        self.assertEqual(read(tables=(("other", TAB + 64, bytes(4)), ("tab", TAB, BYTES))).table, "tab")
        with self.assertRaisesRegex(jump_table.Unread, "reads a table at 0x800006e0, with entries of 1 byte. Name it"):
            read(tables=(("other", TAB + 64, bytes(4)),))

    def test_halfwords_and_words(self):
        half, word = b"".join(b.to_bytes(2, "little") for b in BYTES), b"".join(b.to_bytes(4, "little") for b in BYTES)
        ldrh = swap(6, 0x78605863)                                                      # ldrh w3, [x3, w0, uxtw #1]
        self.assertEqual(read((*ldrh[:8], 0x8B23A803, *ldrh[9:]), (("tab", TAB, half),)).lands, LANDS)      # add x3, x0, w3, sxth #2
        ldr = swap(6, 0xB8605863)                                                       # ldr w3, [x3, w0, uxtw #2]
        self.assertEqual(read((*ldr[:8], 0x8B23C803, *ldr[9:]), (("tab", TAB, word),)).lands, LANDS)        # add x3, x0, w3, sxtw #2
        with self.assertRaisesRegex(ValueError, "has 11 bytes, but the load for the jump at instruction 9 reads entries of 2"):
            read((*ldrh[:8], 0x8B23A803, *ldrh[9:]), (("tab", TAB, half[:-1]),))
        with self.assertRaisesRegex(jump_table.Unread, "not scaled by the 2 bytes"):
            read(swap(6, 0x78604863))

    def test_backwards(self):
        """An entry with a sign leads to a place before the base address."""
        self.assertEqual(read(tables=(("tab", TAB, bytes([0, 256 - 8])),)).lands, (10, 2))
        lsl = swap(8, 0x8B030803)                                                       # add x3, x0, x3, lsl #2: no sign
        self.assertEqual(read(lsl).lands, LANDS)
        with self.assertRaisesRegex(ValueError, "entry 1 of the table tab leads the jump at instruction 9 to 0x80000a78, outside of the function"):
            read(lsl, (("tab", TAB, bytes([0, 256 - 8])),))

    def test_a_landing_outside(self):
        with self.assertRaisesRegex(ValueError, r"entry 6 of the table tab .* outside of the function \(0x80000670 to 0x800006c8\). Is the table as long as you say"):
            read(tables=(("tab", TAB, BYTES + b"\x0c"),))
        self.assertEqual(read(tables=(("tab", TAB, BYTES + b"\x0b"),)).lands[-1], 21)     # the last instruction

    def test_the_address_moved_out_of_a_loop(self):
        """ADRP and ADD stand before the loop, and the way back leads to the load."""
        words = (0x90000004, 0x911B8084, 0x38604883, *CODE[7:10], *(0xAA0203E0 if k % 2 == 0 else 0x14000000 | 2 - (6 + k) & 0x3FFFFFF for k in range(16)))
        rows, _ = listing.rows_of("pick", words)
        self.assertIn(2, jump_table.Reader(rows, PC, listing.Facts.writes).joins)
        self.assertEqual(read(words, (("tab", TAB, bytes([0, 2, 4])),)), jump_table.Jump("tab", TAB, 1, (6, 8, 10)))
        twice = (*words[:-2], 0xD2800004, words[-1])                                    # mov x4, #0 in one case: no longer the same everywhere
        self.assertFalse(read(twice, (("tab", TAB, bytes([0, 2, 4])),)).seen)

    def test_a_table_that_only_the_author_knows(self):
        """The address of the table is an argument here. In real code it stands in a saved register or on the stack."""
        words = (*CODE[:4], 0xD503201F, 0xD503201F, 0x38604883, *CODE[7:])                 # ldrb w3, [x4, w0, uxtw]
        self.assertEqual(read(words), jump_table.Jump("tab", TAB, 1, LANDS, False))
        with self.assertRaisesRegex(jump_table.Unread, "doesn't say which one. Name it with"):
            read(words, ())
        with self.assertRaisesRegex(jump_table.Unread, "tab and two fit: give --cut"):
            read(words, (("tab", TAB, BYTES), ("two", TAB + 8, bytes(2))))
        with self.assertRaisesRegex(jump_table.Unread, "outside of the function"):
            read(words, (("tab", TAB, b"\x7f"),))
        self.assertIn("DOES NOT SAY WHICH TABLE", jump_table.told(9, read(words), PC))

    def test_no_table(self):
        with self.assertRaisesRegex(jump_table.Unread, "x3 is an argument"):
            read((BR, RET))
        with self.assertRaisesRegex(jump_table.Unread, "instruction 0 is none that is known here"):
            read((0xF9400003, BR))                                                      # ldr x3, [x0]
        with self.assertRaisesRegex(jump_table.Unread, "does not come from a table"):
            read((ADR | 3, BR, RET, RET))
        with self.assertRaisesRegex(jump_table.Unread, "changes in a loop"):
            read((0x91001063, BR, 0x17FFFFFE))                                          # add x3, x3, #4; br x3; b back

    def test_adr_in_a_file_at_any_address(self):
        """Only into the function itself, and only where jumps through a register may stand."""
        words = (*CODE[:4], 0xD503201F, 0xD503201F, 0xD503201F, *CODE[7:])
        self.assertEqual(shifted.alone("pick", words, PC, registers=True), [])
        for wrong, how in ((words, dict(registers=False)), ((*words[:7], 0x10000200, *words[8:]), dict(registers=True)),      # adr to the end of the function
                           ((*words[:7], 0x30000060, *words[8:]), dict(registers=True)), ((*words[:7], 0x90000000, *words[8:]), dict(registers=True)),
                           ((*words[:7], 0x10FFFF00, *words[8:]), dict(registers=True))):                                      # one byte off; adrp; before the function
            with self.assertRaisesRegex(ValueError, "instruction 7 of pick takes an address in the program file"):
                shifted.alone("pick", wrong, PC, **how)

    def test_what_paths_says(self):
        said = jump_table.told(9, read(), PC)
        self.assertIn("through the table tab at 0x800006e0, 6 entries of 1 byte. From the file, entry -> instruction: 0 -> 12, 1 -> 14, 2 -> 16, 3 -> 18, 4 -> 20, 5 -> 10.", said)
        self.assertIn("lands := [0x800006a0, 0x800006a8, 0x800006b0, 0x800006b8, 0x800006c0, 0x80000698]", said)
        self.assertNotIn("DOES NOT SAY", said)


class WholeToolTests(unittest.TestCase):
    """`paths` on a small program, at any address and at a fixed one: the author names only the place and the length of the table."""
    PLACES = {3: (TEXT, AT), 2: (FIXED, FIXED + 4 * len(CODE))}      # Load address free, or fixed: where the function and its table stand

    def words(self, kind):
        code, table = self.PLACES[kind]
        return (*CODE[:4], adrp(3, (table >> 12) - (code >> 12)), add_imm(3, 3, table & 0xFFF), *CODE[6:])

    def go(self, kind, *more, raw=BYTES, change=None):
        words = [*self.words(kind)]
        if change:
            words[change[0]] = change[1]
        with tempfile.TemporaryDirectory() as folder:
            elf, out = Path(folder) / "p.elf", io.StringIO()
            raw = raw.ljust(8, b"\0")
            elf.write_bytes(filled(program(words), (AT, raw)) if kind == 3 else static({"f": words, "tab": struct.unpack("<2I", raw)}))
            with mock.patch("sys.argv", ["paths", "--elf", str(elf), "--function", "f", *more, "--out", folder]), contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
                try:
                    paths.main()
                except SystemExit as stop:
                    return str(stop), ""
            return out.getvalue(), (Path(folder) / "OpenDoor/f/Paths.lean").read_text(encoding="utf-8")

    def test_a_way_starts_at_each_landing(self):
        for kind, (code, table) in self.PLACES.items():
            with self.subTest(kind=kind):
                said, text = self.go(kind, "--constant", f"tab={table:#x}:6")
                self.assertIn("from 0 to the jump into the function whose address is in x3 at 9, instructions 0 1 4 5 6 7 8; 1 -> 4", said)
                self.assertIn(f"lands := [{', '.join(f'{code + 4 * j:#x}' for j in LANDS)}]", said)
                for j in LANDS:
                    self.assertIn(f"from {j} to return at {j + 1}, instructions {j} {j + 1}; no branch", said)
                by_hand = [x for j in LANDS for x in ("--cut", str(j))]
                self.assertEqual(self.go(kind, "--constant", f"tab={table:#x}:6", *by_hand)[1], text)
                self.assertEqual([x for x in text.splitlines() if x.startswith("namespace path")], [f"namespace path{k}" for k in range(8)])
                self.assertEqual(text.count("theorem body"), 9)         # The eight ways, and the beginning that two of them share (after0).

    def test_what_is_refused(self):
        for kind, (_, table) in self.PLACES.items():
            with self.subTest(kind=kind):
                self.assertIn("entry 5 of the table tab leads the jump at instruction 9 to", self.go(kind, "--constant", f"tab={table:#x}:6", raw=BYTES[:-1] + b"\x0c")[0])
                self.assertIn("outside of the function", self.go(kind, "--constant", f"tab={table:#x}:7", raw=BYTES + b"\x80")[0])
        self.assertIn("instruction 7 of f (ADR) takes the address", self.go(3, "--constant", f"tab={AT:#x}:6", change=(7, 0x10000200))[0])
        table = self.PLACES[2][1]
        self.assertIn(f"Not read as a jump through a table: it reads a table at {table:#x}, with entries of 1 byte. Name it with --constant NAME={table:#x}:BYTES", self.go(2)[0])


class CallsBehindASwitch(unittest.TestCase):
    """The case at 14 ends with a plain jump to another function, `g`, which stands right behind. `listing` must name it, or `paths` refuses the option for it."""
    def file(self, folder, kind, at=15, raw=BYTES, change={}):
        code, _ = WholeToolTests.PLACES[kind]
        table = AT if kind == 3 else FIXED + 4 * len(CODE) + 4
        words = [*CODE[:4], adrp(3, (table >> 12) - (code >> 12)), add_imm(3, 3, table & 0xFFF), *CODE[6:]]
        words[at] = 0x14000000 | len(CODE) - at                                         # b g
        for i, word in change.items():
            words[i] = word
        raw, elf = raw.ljust(8, b"\0"), Path(folder) / "p.elf"
        if kind == 3:
            g = struct.pack("<IBBHQQ", 3, 0x12, 0, 1, code + 4 * len(CODE), 4)
            elf.write_bytes(filled(program([*words, RET], size=4 * len(CODE), symbols=(g,)), (AT, raw)))
        else:
            elf.write_bytes(static({"f": words, "g": (RET,), "tab": struct.unpack("<2I", raw)}))
        return elf, table

    def calls(self, kind, asked, **more):
        with tempfile.TemporaryDirectory() as folder:
            elf, table = self.file(folder, kind, **more)
            report, _ = listing.describe(str(elf), "f", asked=[x.format(table) for x in asked])
            self.assertEqual([c.get("unreached", False) for c in report["calls"]], [c["index"] in report["unreached"] for c in report["calls"]])
            return [(c["index"], c["names"], c["tail"]) for c in report["calls"]], report["unreached"]

    def paths(self, *more, **how):
        with tempfile.TemporaryDirectory() as folder:
            elf, table = self.file(folder, 3, **how)
            out = io.StringIO()
            with mock.patch("sys.argv", ["paths", "--elf", str(elf), "--function", "f", *(x.format(table) for x in more), "--out", folder]), contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
                try:
                    paths.main()
                except SystemExit as stop:
                    return str(stop)
            return out.getvalue()

    def test_the_table_leads_to_the_call(self):
        for kind in (3, 2):
            with self.subTest(kind=kind):
                self.assertEqual(self.calls(kind, ["tab={:#x}:6"]), ([(15, ["g"], True)], []))

    def test_without_the_whole_table(self):
        # At any address each call in the code needs its option, so it is named. In a program with fixed addresses nobody asks for it.
        for kind, asked, found in ((3, ["tab={:#x}:1"], [(15, ["g"], True)]), (2, ["tab={:#x}:1"], []), (2, [], [])):
            with self.subTest(kind=kind, asked=asked):
                calls, unreached = self.calls(kind, asked)
                self.assertEqual(calls, found)
                self.assertIn(15, unreached)

    def test_the_last_instruction(self):
        self.assertEqual(self.calls(3, ["tab={:#x}:1"], at=21)[0], [(21, ["g"], True)])

    def test_a_table_that_does_not_fit_is_for_paths_to_refuse(self):
        wrong = BYTES[:-1] + b"\x0e"
        self.assertEqual(self.calls(3, ["tab={:#x}:6"], raw=wrong)[0], [(15, ["g"], True)])
        self.assertIn("entry 5 of the table tab leads the jump at instruction 9 to", self.paths("--constant", "tab={:#x}:6", "--assumed", "g", raw=wrong))

    def test_paths_takes_the_option_and_no_other(self):
        said = self.paths("--constant", "tab={:#x}:6", "--assumed", "g")
        self.assertNotIn("ERROR", said)
        self.assertIn("lands := [", said)
        self.assertIn("leaves the function by a plain branch", self.paths("--constant", "tab={:#x}:6"))
        # A table that is too short: the option is still taken, and without it the call is refused as before.
        self.assertNotIn("no call of it", self.paths("--constant", "tab={:#x}:1", "--assumed", "g"))
        said = self.paths("--constant", "tab={:#x}:1")
        self.assertIn("instruction 15 of f leaves the function by a plain branch", said)
        self.assertNotIn("reaches", said)
        self.assertIn("--assumed h: no call of it in f", self.paths("--constant", "tab={:#x}:6", "--assumed", "g", "--assumed", "h"))

    def test_a_brk_behind_a_switch(self):
        brk, given = 0xD4200020, ("--constant", "tab={:#x}:6", "--assumed", "g")
        # Two cases are `mov; ret` (16, 18). In one of them a BRK stands in place of the return, or the case begins with it.
        for at in (17, 16):
            with self.subTest(at=at):
                said = self.paths(*given, change={at: brk})
                self.assertIn(f"TRAP: instruction {at} of f is BRK #1. A way leads there. The statement must leave out every call that gets there.", said)
                self.assertIn("lands := [", said)
                self.assertNotIn("ERROR", said)
                self.assertEqual("A way starts at each of these places, but not at 16, which is a BRK. Your proof must show that the jump doesn't go there." in said, at == 16)
                self.assertIn(f"instruction {at}: BRK #1 raises a breakpoint exception. There is no step, so no way can start here", self.paths(*given, "--cut", str(at), change={at: brk}))
        # Where no entry leads that the author names: the table may have more, so the reader is told.
        said = self.paths(*given, raw=bytes([2, 4, 6, 6, 10, 0]), change={18: brk, 19: brk})
        self.assertIn("TRAP: instruction 18 of f is BRK #1. A way may lead there: the jump at 9 goes through a table, and only the entries named with --constant were looked at. The statement", said)
        self.assertIn("So this result doesn't say that f never stops at a trap", said)
        self.assertNotIn("OUT: ", said.replace("LEFT OUT: ", ""))
        # Only a part of the table: nobody knows where the jump leads.
        said = self.paths("--constant", "tab={:#x}:5", "--assumed", "g", raw=bytes([2, 4, 6, 8, 99]), change={17: brk})
        self.assertIn("nobody here knows where to: --never does not help. If it is the jump of a `switch`, give its whole table with --constant", said)

    def test_code_without_a_switch_is_read_as_before(self):
        # b +3; b g, which no way reaches; ret; ret
        rows, _ = listing.rows_of("f", (0x14000003, 0x14000010, RET, RET))
        self.assertEqual(listing.Facts(rows, every_call=True).tails, [])


if __name__ == "__main__":
    unittest.main()
