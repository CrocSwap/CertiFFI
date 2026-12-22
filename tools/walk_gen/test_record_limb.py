# SPDX-License-Identifier: Apache-2.0
import unittest
from types import SimpleNamespace as Obj
from .record_limb import _address, _reads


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
