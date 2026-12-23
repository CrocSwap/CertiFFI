# SPDX-License-Identifier: Apache-2.0
"""Scalar projection follows writes even when a temporary is reused."""
from dataclasses import replace
import unittest

from .safety.loop import LoopGap
from .safety.loop_scalar import emit_value
from .test_safety_loop import ins, listing


def fixture(tmp, dst):
    code = listing(ins("eorShift", 1, 0, 6, 0, 7, tmp),
                   ins("addImm", 1, 4, 5, 4, 0),
                   ins("subImm", 1, tmp, tmp, 1, 0),
                   ins("bic", 1, 0, 6, 0, tmp, tmp),
                   ins("ubfm", 1, 1, 63, 63, tmp, dst))

    def g(i):
        return (f"(regs{i} base)", "sp", "fl", "V")

    return code, [(i, None, g(i), g(i+1)) for i in range(len(code))]


class TestScalar(unittest.TestCase):
    sources = {6: ("a", "ha"), 7: ("b", "hb")}

    def test_renamed(self):
        for tmp, dst in [(3, 0), (17, 17), (7, 6)]:
            code, states = fixture(tmp, dst)
            proof, term = emit_value(code, states, dst, inputs=self.sources)
            self.assertEqual(term, "(((((b) ^^^ (a)) - 1#64) &&& ~~~ (a)) >>> 63)")
            self.assertIn(f"Scalar.lsrX _ {tmp} {dst} 63", proof)
            self.assertIn("Scalar.kept", proof)

    def test_missing_source(self):
        code, states = fixture(3, 0)
        with self.assertRaisesRegex(LoopGap, "missing live scalar"):
            emit_value(code, states, 0, inputs={6: ("a", "ha")})
        code[1] = replace(code[1], tag="orr", fields=(1, 0, 6, 0, 31, 3))
        with self.assertRaisesRegex(LoopGap, "unsupported scalar"):
            emit_value(code, states, 0, inputs=self.sources)

    def test_stale_snapshot(self):
        code, states = fixture(3, 0)
        with self.assertRaisesRegex(LoopGap, "discontinuous"):
            emit_value(code, states[:1]+states[2:], 0, inputs=self.sources)
        states[-1] = (*states[-1][:3], states[-1][2])
        with self.assertRaisesRegex(LoopGap, "missing snapshot write"):
            emit_value(code, states, 0, inputs=self.sources)
