# SPDX-License-Identifier: Apache-2.0
"""Arithmetic path data flow and the exact NZCV snapshot at each use."""
import unittest

from ..compose_cases import listing
from .compose import compose, Gap
from .compose_listing import emit


RET = ("ret", 30)


class Arithmetic(unittest.TestCase):
    def test_flags_across_reads_and_writes(self):
        ops = [(t, 1, 4, 2, 5) for t in ("adc", "adcs", "sbc", "sbcs")]
        ops += [(t, 0, 4, 7, 2, 5) for t in ("csel", "csinc", "csinv", "csneg")]
        rows = listing(*ops, RET)
        p = compose(rows, inputs={2: "a", 4: "b", "NZCV": "fl"})
        for s in p.blocks[0].steps[:-1]:
            self.assertEqual((s.reads, s.writes), ({2, 4}, {5}))
            self.assertTrue(s.flags_in)
            self.assertEqual(s.flags_out, s.tag in ("adcs", "sbcs"))
        self.assertEqual(p.arguments(p.paths[0]), ("flags0",))
        src = emit(p, "Flags")
        self.assertIn("flags0 : t.fl = some (t.fl.getD 0#4)", src)
        self.assertIn("OpStepShiftSelect", src)
        self.assertIn("stepCsnegTimed", src)
        self.assertIn("after6 img t).fl.getD", src)
        with self.assertRaisesRegex(Gap, "unbound NZCV"):
            compose(rows, inputs={2: "a", 4: "b"})

    def test_producer_and_zero_register(self):
        for tag in ("addsImm", "subsImm", "addsShift", "subsShift"):
            op = (tag, 1, 31, 31, 1, 0) if tag.endswith("Imm") else (tag, 1, 0, 31, 0, 31, 31)
            rows = listing(op, ("csinc", 1, 31, 4, 31, 5), RET)
            p = compose(rows, inputs={31: "sp"})
            self.assertEqual(p.blocks[0].steps[0].reads, {31} if tag.endswith("Imm") else set())
            self.assertEqual(p.writes, {5})
            self.assertEqual(p.arguments(p.paths[0]), ())
            self.assertIn("stepCsincTimed", emit(p, "Flags"))

    def test_placed_chain(self):
        for sf in (0, 1):
            shifts = [(t, sf, 2, 3, 3) for t in ("lslv", "lsrv", "asrv", "rorv")]
            rows = listing(("adrp", 3, 7, 2), ("movn", sf, 1, 123, 3),
                           ("umulh", 2, 3, 4), ("madd", sf, 2, 3, 4, 5), *shifts, RET)
            p = compose(rows, inputs={})
            self.assertEqual([s.reads for s in p.blocks[0].steps[:-1]],
                             [set(), set(), {2, 3}, {2, 3, 4}] + [{2, 3}] * 4)
            text = emit(p, "Placed")
            self.assertIn("snapRegs (site img 0)", text)
            for rule in ("Adrp", "Movn", "Umulh", "Madd", "Lslv", "Lsrv", "Asrv", "Rorv"):
                self.assertIn(f"step{rule}Timed", text)
        with self.assertRaisesRegex(Gap, "wide move"):
            compose(listing(("movn", 0, 2, 1, 0), RET))
