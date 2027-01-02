# SPDX-License-Identifier: Apache-2.0
"""A named trap has no step. Byte-aligned accesses still require proof."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from . import listing, paths
from .test_shifted import RET, TEXT, bl, multi_program

BRK, CBZ, F = 0xd4200020, 0xb4000040, TEXT + 0x20
CALL = bl(F + 8, TEXT)


class BreakpointStack(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.out = Path(folder.name)
        self.elf = self.out / "p.so"

    def image(self, words, back=False):
        self.elf.write_bytes(multi_program([("g", TEXT, (RET if back else 0x14000000,), 0x12, 1),
                                            ("f", F, tuple(words), 0x12, 1)]))

    def write(self, **kwargs):
        return paths.write(self.elf, "f", kwargs.pop("cuts", []), self.out, **kwargs)

    def test_word_and_terminator(self):
        for imm in (0, 1, 65535):
            self.image([CBZ, RET, CALL, 0xd4200000 + (imm << 5)])
            report, text = listing.describe(self.elf, "f", never=("g",))
            self.assertIn(f".more (.brk ⟨{imm}⟩)", text)
            self.assertEqual(report["instructions"][3]["next"], [])
            self.assertNotIn("runs_on", report)
            self.assertEqual(report["gaps"][0]["blocks"], "step")
            lines, file = self.write(never=("g",))
            self.assertIn("LEFT OUT: the way 0 2", "\n".join(lines))
            self.assertIn(f"BRK #{imm}", "\n".join(lines))
            self.assertIn("count := 4", file.read_text())
            self.assertIn(f".more (.brk ⟨{imm}⟩)", file.read_text())
            with self.assertRaisesRegex(SystemExit, "breakpoint exception"):
                self.write(never=("g",), cuts=[3])

    def test_branch_bypasses_call(self):
        self.image([CBZ, RET, CBZ, bl(F + 12, TEXT), BRK])
        with self.assertRaisesRegex(SystemExit, "instruction 4 .*BRK #1"):
            self.write(never=("g",))

    def test_return_and_omitted_call(self):
        self.image([CBZ, RET, CALL, BRK], back=True)
        for how in ({}, {"callees": ("g",)}):
            with self.assertRaisesRegex(SystemExit, "instruction 3 .*BRK #1"):
                self.write(**how)

    def test_exit_ends_the_way(self):
        # cbz x0, 2; ret; bl g; brk: with --exit as with --never. Without a return in f, too.
        for words, at in (([CBZ, RET, CALL, BRK], 2), ([bl(F, TEXT), BRK], 0)):
            self.image(words)
            lines, _ = self.write(exits=("g",))
            self.assertIn(f"No way to it is covered (--exit: g at {at})", "\n".join(lines))
        with self.assertRaisesRegex(SystemExit, "No return remains"):
            self.write(never=("g",))

    def test_exit_bypassed(self):
        self.image([CBZ, RET, CBZ, bl(F + 12, TEXT), BRK])
        with self.assertRaisesRegex(SystemExit, "instruction 4 .*BRK #1"):
            self.write(exits=("g",))

    def test_behind_a_jump_through_a_register(self):
        # cbz x0, 2; ret; cbz x0, 4; bl g; br x1; brk: the jump could lead to the brk.
        self.image([CBZ, RET, CBZ, bl(F + 12, TEXT), 0xd61f0020, BRK])
        for how in ({"never": ("g",)}, {"exits": ("g",)}):
            with self.assertRaisesRegex(SystemExit, "instruction 5 .*BRK #1.*Instruction 4 jumps through a register"):
                self.write(**how)

    def test_called_function(self):
        # f: cbz x0, 2; ret; bl g; bl h. h: cbz x0, 2; ret; brk. That g never returns hides nothing in h.
        h = F + 0x40
        self.elf.write_bytes(multi_program([
            ("g", TEXT, (0x14000000,), 0x12, 1),
            ("f", F, (0xa9bf7bfd, 0xb4000060, bl(F + 8, h), 0x14000002, bl(F + 16, TEXT), 0xa8c17bfd, RET), 0x12, 1),
            ("h", h, (CBZ, RET, BRK), 0x12, 1)]))
        with self.assertRaisesRegex(SystemExit, "h, instruction 2 .*BRK #1"):
            self.write(never=("g",), callees=("h",))

    def test_all_useless_options_at_once(self):
        self.image([CBZ, RET, CALL, BRK])
        for how, first in (({"never": ("g", "a", "b")}, "--never a"), ({"never": ("g", "a"), "exits": ("b",)}, "--never a")):
            with self.assertRaises(SystemExit) as caught:
                self.write(**how)
            words = str(caught.exception)
            self.assertIn(f"{first}: no call of it in f. The same is true of ", words)
            self.assertIn("--never b: leave out all of them" if "exits" not in how else "--exit b: leave out all of them", words)
        with self.assertRaisesRegex(SystemExit, "--never a: no call of it in f$"):
            self.write(never=("g", "a"))

    def test_unnamed(self):
        self.image([CBZ, RET, CALL, 0])
        with self.assertRaisesRegex(SystemExit, "instruction 3 .*0x0{8}.*no name"):
            self.write(never=("g",))
        with self.assertRaisesRegex(SystemExit, "instruction 3 .*0x0{8}.*no name"):
            self.write(described=("g",))

    def test_stack(self):
        for store, load in [(0xf800c3e0, 0xf840c3e0), (0xb800a3e0, 0xb840a3e0), (0xf800c3ff, 0xf840c3e0)]:
            self.image([0xd10083ff, store, load, 0x910083ff, RET])
            for loose, missing in [((), 1), ((1,), 2), ((2,), 1)]:
                with self.assertRaisesRegex(ValueError, f"--any-address {missing}"):
                    self.write(loose=loose)
            text = self.write(loose=(1, 2))[1].read_text()
            for need in ("stepSturNormalTimed", "stepLdurNormalTimed", "WriteNormalOK", "ReadOK", "stack1 : stackOK", "stack2 : stackOK"):
                self.assertIn(need, text)

    def test_probe(self):
        for load in (0xf94003ff, 0xb94003ff):         # ldr xzr, [sp]; ldr wzr, [sp]
            self.image([0xd10083ff, load, 0x910083ff, RET])
            text = self.write()[1].read_text()
            for need in ("OpStepXzr", "stepLdrUXzrTimed", "ReadOK", "SpanAt", "stackOK", "setIfInBounds 31"):
                self.assertIn(need, text)

    def test_pair_at_any_address_refused(self):
        self.image([0xa9000440, RET])            # stp x0, x1, [x2]
        with self.assertRaisesRegex(ValueError, "not a load or store that this is supported for"):
            listing.describe(self.elf, "f", loose=(0,))
        with self.assertRaisesRegex(ValueError, "not a load or store that this is supported for"):
            self.write(loose=(0,))
