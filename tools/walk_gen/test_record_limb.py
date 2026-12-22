# SPDX-License-Identifier: Apache-2.0
import unittest
from types import SimpleNamespace as Obj
from unittest.mock import patch

from .loop_bindings import Site
from .record_limb import _address, _field, _reads


class LimbTests(unittest.TestCase):
    def setUp(self):
        self.key = Obj(reg=2, name="kPtr", size=32)
        self.plan = Obj(depth=400, spec=Obj(buffers=(self.key,), loops=(0,)),
                        blocks=[Obj(idx=0,start=0,end=1), Obj(idx=1)])

    def test_reached_operands(self):
        self.assertEqual(_address(self.plan, (None, 224)), "(s₀.regs.SP_EL0 - 176#64)")
        self.assertEqual(_address(self.plan, (2, 0)), "kPtr")
        for value in ((None, 400), (None, -1), (1, 0), (2, 8)):
            with self.assertRaises(ValueError):
                _address(self.plan, value)

    def test_read_address(self):
        row = Obj(tag="ldrU", fields=(1, 3, 2, 21))
        extra = _reads(self.plan, [row], self.key)
        self.assertIn("subspan 24", extra[0])
        self.assertIn("hg2", extra[0])
        self.assertEqual(extra[1], " route.frame")
        for row.fields in ((1, 4, 2, 21), (0, 1, 2, 21), (1, 0, 3, 21)):
            with self.assertRaises(ValueError):
                _reads(self.plan, [row], self.key)

    @patch("walk_gen.record_limb.pointers", return_value={0: (None, 224), 1: (2, 0)})
    def test_registers_come_from_entry_premises(self, _):
        self.plan.spec.frame = 192
        helper = """(site : BlSite E pc target) (h : DemoCalleeContract E target stk pre)
    (s₀ s_entry : State) (rPtr aPtr : BitVec 64)
    (hr : gprAt s_entry 0 = rPtr) (ha : gprAt s_entry 1 = aPtr) :
    Contract E pc (pc + 4#64) A (fun t => gprAt t i = gprAt s_entry i) := by
"""
        site = Site(4, "child", 5, 1)
        value, actual = _field(self.plan, (), site, helper, ["stack", "pre"])
        self.assertEqual(value.registers, (("hr", 0, "(s₀.regs.SP_EL0 - 176#64)"), ("ha", 1, "kPtr")))
        self.assertEqual(actual, " (s₀.regs.SP_EL0 - 176#64) kPtr")
        self.assertIn("RecordedPath plan E data (pcAt base 4)", value.signature)
        for change in ("0 = aPtr", "1 = rPtr", "2 = aPtr"):
            with self.assertRaises(ValueError):
                _field(self.plan, (), site, helper.replace("1 = aPtr", change), ["stack", "pre"])
