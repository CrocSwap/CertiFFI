# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
import unittest

from .function_field_leaf import FieldLeaf, emit_field_leaf, emit_internal_leaf
from .function_schedule import Schedule
from .function_spec import Buffer, FunctionSpec, Scalar


class FieldLeafTests(unittest.TestCase):
    def setUp(self):
        spec = FunctionSpec("ct_example", (Buffer("outPtr", 0, 32, "rw", 8),
                            Buffer("argPtr", 1, 32, "r", 8)), 0, ("outPtr",),
                            scalars=(Scalar("flag", 2, 64),),
                            disjoint_or_same=(("outPtr", "argPtr"),),
                            pre="Start E outPtr argPtr flag out arg", post="End E out arg")
        self.plan = Schedule(spec, 0, (), (), (9,))
        self.link = FieldLeaf(("outPtr", "argPtr"), 8, "baseStop")

    def test_aliasing_inputs_and_raw_flag(self):
        text = emit_field_leaf(self.plan, self.link)
        for term in ("fieldWrite8 h.span0", "h.memory.value h.span0", "h.memory.value h.span1",
                     "fieldAlias h.alias0_1", "z.x2 out arg", "Ready E P z", "stopAt E z.lr",
                     "omitPC plan (Live.loc 9)", "fieldReturn", "Recorded plan E P (m+1) s₀ t"):
            self.assertIn(term, text)
        self.assertNotIn("z.x2.toNat", text)
        self.assertNotIn("Standalone.safe", text)

    def test_explicit_result_and_real_return(self):
        text = emit_internal_leaf(self.plan, self.link)
        for term in ("theorem internalResult", "∃ out arg m b t", "Run E m v b",
                     "Run E 1 b t ∧ At E z.lr t", "Recorded plan E P (m+1) v t",
                     "theorem internalReturn", "run.append last", "Ready E P z v",
                     "rows 9 (by decide)", "omitPC_away plan sep"):
            self.assertIn(term, text)

    def test_isolated_leaf_uses_its_own_return_theorem(self):
        text = emit_internal_leaf(self.plan, self.link, isolated=True)
        self.assertIn("theorem LiveLeaf.internalReturn", text)
        self.assertNotIn("theorem internalReturn", text)

    def test_reject_bad_inputs(self):
        for link in (replace(self.link, inputs=("missing",)), replace(self.link, write_bytes=4),
                     replace(self.link, inputs=("argPtr", "argPtr"))):
            with self.assertRaises(ValueError):
                emit_field_leaf(self.plan, link)
        with self.assertRaises(ValueError):
            emit_field_leaf(replace(self.plan, depth=16), self.link)
