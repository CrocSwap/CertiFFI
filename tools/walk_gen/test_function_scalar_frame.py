# SPDX-License-Identifier: Apache-2.0
from types import SimpleNamespace as Obj
import unittest

from .function_scalar_frame import emit_framed_scalar


class ScalarFrameTests(unittest.TestCase):
    def setUp(self):
        def buf(i, mode, name):
            return Obj(reg=i, mode=mode, size=32, align=8, active="True", name=name)
        spec = Obj(symbol="ct_f", buffers=[buf(0,"w","rPtr"),buf(1,"r","aPtr")],
                   pre="rPtr", post="CtF.Result aPtr", frame=80, scalars=(), loops=())
        self.plan = Obj(spec=spec, depth=144, returns=(4,), calls=((1,"ct_s"),(2,"ct_m"),(3,"ct_s")))
        self.plans = {n: Obj(spec=Obj(symbol=n),calls=c) for n,c in
                      (("ct_s",((2,"ct_m"),)),("ct_m",()))}
        self.rows = [Obj(tag="strU",fields=(1,6,31,20)),None,None,None,Obj(tag="ret")]

    def emit(self):
        return emit_framed_scalar(self.plan,self.plans,self.rows,("Scalar.CtF","Scalar.CtF.ct_f_contract"))

    def test_placement_order_and_spill(self):
        text = self.emit()
        self.assertIn("Scalar.CtF.Result z.p1", text)
        self.assertIn("unfold ECDSA.Linked.mapped", text)
        self.assertLess(text.index("rowsCtS"),text.index("rowsCtM"))
        self.assertEqual(text.count("rowsCtS :"),1)
        self.assertIn("h.budget.write 112 8", text)
        self.assertIn("clear.inCtS.lookup code",text)
        self.assertIn("Sequence.body",text)
        self.assertIn("Recorded plan E P (m+1)",text)

    def test_reject_bad_shape(self):
        self.rows[0].fields = (1,10,31,20)
        with self.assertRaises(ValueError):
            self.emit()
        self.rows[0].fields = (1,6,31,20)
        self.plans["ct_s"].calls = ()
        with self.assertRaises(ValueError):
            self.emit()
