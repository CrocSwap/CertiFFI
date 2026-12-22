# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
import unittest

from .encodings import Row
from .function_field_caller import FieldCaller, emit_field_caller
from .function_schedule import Schedule
from .function_spec import Buffer, FunctionSpec


class FieldCallerTests(unittest.TestCase):
    def setUp(self):
        spec = FunctionSpec("ct_example", (Buffer("rPtr", 0, 32, "rw", 8),
                            Buffer("xPtr", 1, 32, "r", 8)), 16, ("rPtr",),
                            pre="Start E rPtr xPtr sp1 x s₀", post="End E rPtr sp1 x s₀")
        self.plan = Schedule(spec, 16, ((4, "ct_reduce"),), (), (6,))
        self.link = FieldCaller("startStop", "endStop", ("xPtr",))

    def test_canonical_from_caller(self):
        text = emit_field_caller(self.plan, self.link)
        for token in ("mem1 : FE.FeMemAt s₀ z.p1 x", "can1 : FE.FeCanonical x",
                      "End E z.p0 z.stack x s₀", "code.stoppedBl bl_4", "childClear_CtReduce 6",
                      "Sequence.body", "fieldReturn k", "Recorded plan E P (m+1) s₀ t"):
            self.assertIn(token, text)
        self.assertNotIn("h.memory.value", text)
        self.assertNotIn("FeCanonical", emit_field_caller(self.plan, replace(self.link, canonical=())))

    def test_reject_inconsistent_data(self):
        with self.assertRaisesRegex(ValueError, "unknown canonical"):
            emit_field_caller(self.plan, replace(self.link, canonical=("rPtr",)))
        with self.assertRaisesRegex(ValueError, "one field call"):
            emit_field_caller(replace(self.plan, calls=()), self.link)

    def test_indexed_state_uses_real_stack_slot(self):
        spec = replace(self.plan.spec, frame=80)
        plan = replace(self.plan, spec=spec, depth=80)
        link = FieldCaller("stkStop", "outStop", state="ConvertState")
        row = Row(20, "strU", (1, 8, 31, 20), "next", ())
        text = emit_field_caller(plan, link, [row])
        for token in ("h.budget.write 64 8", "FE.ConvertState,stkStop,outStop",
                      "h.apart1.excludes h.frame h.span1", "fun i hi _ => clear.lookup code i hi"):
            self.assertIn(token, text)
        with self.assertRaisesRegex(ValueError, "stack word"):
            emit_field_caller(plan, link, [replace(row, fields=(1,10,31,20))])
