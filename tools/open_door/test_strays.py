# SPDX-License-Identifier: Apache-2.0
"""Tests for calls to which no way through the code leads. Each wrong program differs in one instruction from one that is accepted, and there the call must stay refused."""
from pathlib import Path
import contextlib
import io
import tempfile
import unittest

from . import listing, paths, shifted, test_open_door
from .test_shifted import ADD, RET, TEXT, bl, multi_program

F, CBZ, BR, BLR, SVC = TEXT + 0x20, 0xB4 << 24, 0xD61F0200, 0xD63F0200, 0xD4000001
CMPBR = 0x74 << 24                                  # Compare and branch in one instruction, FEAT_CMPBR: this script doesn't read its target.
LAST = {"RET": RET, "RETAA": 0xD65F0BFF, "RETAB": 0xD65F0FFF}


def b(src, dst):
    return bl(src, dst) & ~(1 << 31)


def cbz(over):
    return CBZ | over << 5


def pad(first=ADD, middle=ADD, last=RET, end=None):
    """f calls g and returns. Behind that stands a block that calls h and goes back to the return, as g++ writes a `catch`."""
    words = [first, bl(F + 4, TEXT), middle, last, bl(F + 16, TEXT + 0x10), b(F + 20, F + 12)]
    return words[:5] if end == "call" else [*words[:4], b(F + 16, TEXT + 0x10)] if end == "jump" else words


def program(words):
    return multi_program([("g", TEXT, (ADD, RET), 0x12, 1), ("h", TEXT + 0x10, (ADD, RET), 0x12, 1), ("f", F, tuple(words), 0x12, 1)])


class Strays(unittest.TestCase):
    def reached(self, words, **how):
        """Alone, for in a program with fixed addresses nothing else looks at the calls."""
        stray = {}
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "p"
            elf.write_bytes(program(words))
            paths.reached(elf, "f", stray=stray, outside={}, **how)
        return stray

    def look(self, words, **options):
        """The calls that `reached` leaves out as not reached, and those that `File.function` lets pass."""
        how = {"callees": ("g",), **options}
        stray, file = self.reached(words, **how), shifted.File(program(words))
        file.function("f", how["callees"], never=how.get("never", ()), exits=how.get("exits", ()), registers=True)
        paths.all_told(file, stray)
        self.assertEqual(file.skipped, set(stray))
        return stray

    def test_the_three_forms(self):
        self.assertEqual(self.look(pad()), {("f", 4): ("h", TEXT + 0x10, True)})
        self.assertEqual(self.look(pad(end="jump")), {("f", 4): ("h", TEXT + 0x10, True)})
        self.assertEqual(self.look(pad(end="call")), {("f", 4): ("h", TEXT + 0x10, True)})       # The last instruction, as `bl _Unwind_Resume`
        for name, last in LAST.items():
            with self.subTest(name):
                self.assertIn(4, shifted.strays(pad(last=last)))

    def test_a_call_that_is_reached_stays_refused(self):
        wrong = {"a branch into the block": pad(first=cbz(4)), "a branch to its call": pad(middle=cbz(2)), "no return in front of it": pad(last=ADD), "SVC in front of it": pad(last=SVC),
                 "a jump to it": pad(last=b(F + 12, F + 16)), "BLR in front of it": pad(last=BLR), "a jump through a register": pad(last=BR),
                 "a jump through a register further up": pad(middle=BR), "a branch of an unknown form": pad(middle=CMPBR)}
        for name, words in wrong.items():
            with self.subTest(name):
                self.assertNotIn(4, shifted.strays(words))
                if BR in words:         # `reached` doesn't know where the jump leads. So it must not say that the call is not reached.
                    self.assertEqual(self.reached(words, callees=("g",)), {})
                else:
                    with self.assertRaises(SystemExit):
                        self.reached(words, callees=("g",))
                with self.assertRaises(ValueError):
                    shifted.File(program(words)).function("f", ("g",), registers=True)

    def test_behind_a_call_that_does_not_come_back(self):
        words = pad(last=bl(F + 12, TEXT))          # g stands directly in front of the block.
        with self.assertRaisesRegex(SystemExit, "a call of h|calls? h|goes to h|--callee h"):
            self.reached(words, callees=("g",))
        for option in ("never", "exits"):
            with self.subTest(option):
                self.assertEqual(self.look([cbz(3), bl(F + 4, TEXT), bl(F + 8, TEXT + 0x10), RET], callees=(), **{option: ("g",)}), {("f", 2): ("h", TEXT + 0x10, False)})

    def test_only_where_it_was_refused(self):
        data = program(pad())
        with self.assertRaisesRegex(ValueError, "instruction 4 of f calls h, which was not given with --callee"):
            shifted.File(data).function("f", ("g",))                    # The older claims
        file = shifted.File(data)
        file.function("f", ("g", "h"), registers=True)                  # With its name it passes as before, and nothing is skipped.
        self.assertEqual(file.skipped, set())

    def test_nothing_passes_quietly(self):
        file = shifted.File(program(pad()))
        file.function("f", ("g",), registers=True)
        with self.assertRaisesRegex(SystemExit, "f, instruction 4: two parts of this script disagree"):
            paths.all_told(file, {})

    def test_a_program_with_fixed_addresses(self):
        """There everything stays as it was: `reached` tells of the call, and nothing is skipped."""
        words, stray = (cbz(2), bl(4, 24), ADD, RET, bl(16, 32), RET), {}          # Calls h; behind the return stands a call of k.
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "p"
            elf.write_bytes(test_open_door.program({"f": words, "h": (ADD, RET), "k": (ADD, RET)}))
            for given in ({}, {"exits": ("h",)}):
                with self.subTest(given):
                    self.assertEqual(paths.reached(elf, "f", (), stray=stray, outside={}, **given), paths.reached(elf, "f", (), outside={}, **given))
        self.assertEqual(stray, {})

    def test_listing_tells_of_it(self):
        def said(words, *options):
            with tempfile.TemporaryDirectory() as folder, contextlib.redirect_stdout(io.StringIO()) as out, contextlib.redirect_stderr(out):
                elf = Path(folder) / "p"
                elf.write_bytes(program(words))
                code = listing.main(["--elf", str(elf), "--function", "f", "--out", folder, *options])
            return code, [line for line in out.getvalue().splitlines() if "NOT REACHED" in line or "ERROR" in line]
        words = [cbz(3), bl(F + 4, TEXT), bl(F + 8, TEXT + 0x10), RET, bl(F + 16, TEXT + 0x10)]
        code, lines = said(words, "--exit", "g")
        self.assertEqual((code, len(lines)), (0, 1), lines)
        self.assertIn("NOT REACHED: f has ", lines[0])
        self.assertIn("of h at instruction ", lines[0])
        self.assertIn("4", lines[0])
        self.assertEqual(said([cbz(3), bl(F + 4, TEXT), RET, RET], "--exit", "g"), (0, []))

    def test_line(self):
        self.assertEqual(paths.stray_lines({}), [])
        one, two = ("f", 4), ("f", 5)
        self.assertIn("NOT REACHED: f has a call of h at instruction 4. No way through the code leads there from the first instruction. ", paths.stray_lines({one: ("h", 0, True)}, ("g",))[0])
        self.assertIn("f has calls of h at instruction 4, k at instruction 5. No way through the code leads there from the first instruction, if g does not come back. ",
                      paths.stray_lines({one: ("h", 0, True), two: ("k", 0, False)}, ("g",))[0])


if __name__ == "__main__":
    unittest.main()
