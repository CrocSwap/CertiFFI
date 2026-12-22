# SPDX-License-Identifier: Apache-2.0
import unittest
from types import SimpleNamespace as Obj

from .record_limb_calls import _interface, _site, _transfers


class LimbCallTests(unittest.TestCase):
    def setUp(self):
        self.plan = Obj(calls=[(1, "ct_gej_add_ge")],
                        spec=Obj(symbol="ct_parent", buffers=[Obj(reg=1, name="pPtr")]))
        self.plans = {"ct_gej_add_ge": Obj(depth=976)}
        self.rows = [Obj(tag="mov"), Obj(tag="bl"), Obj(tag="ret")]
        self.limbs = """
structure Children [FieldLaw Fp] (plan : AccessPlan) (E : Env) (data : VA → Prop)
    (s₀ : State) (base : BitVec 64) (addGeStack : Nat) (addGePre : Prop) (pPtr : BitVec 64) : Prop where
  bl1 (s_entry : State)
    (hx0 : gprAt s_entry 0 = (local r)) (hx1 : gprAt s_entry 1 = (local a))
    (hx2 : gprAt s_entry 2 = pPtr) : RecordedPath plan E data (pcAt base 1)

variable {plan : AccessPlan}
"""

    def test_incoming(self):
        result, (field,) = _interface(self.plan, self.rows, self.plans, self.limbs)
        self.assertTrue(result.endswith("Gen.CtParent.listing) 976 (mixedPre E) z.p1"))
        self.assertNotIn("variable", field)
        self.assertIn("RecordedPath (Indexed.access deck)", field)
        text = _site("CtParent", "", field, "ct_gej_add_ge", 1)
        for key in ("Incoming.CtGejAddGe.bind_1", "\n    x2\n", "mA mB hCA hCB",
                    "jump.append run,bl.append log", "hP_unt q hq"):
            self.assertIn(key, text)
        with self.assertRaises(ValueError):
            _site("CtParent", "", field.replace("hx2 :", "hx2"), "ct_gej_add_ge", 1)

    def test_inventory(self):
        for rows, plans, limbs in ((self.rows[:1], self.plans, self.limbs),
                                   (self.rows, {}, self.limbs),
                                   (self.rows, self.plans, self.limbs.replace("bl1 ", "bl2 ")),
                                   (self.rows, self.plans, self.limbs.replace("pPtr", "absent"))):
            with self.assertRaises(ValueError):
                _interface(self.plan, rows, plans, limbs)
        with self.assertRaises(ValueError):
            _transfers("")

    def test_scalar_and_protection(self):
        field = "(h0 : gprAt s_entry 0 = (r x)) (h1 : gprAt s_entry 1 = idx)"
        with self.assertRaises(ValueError):
            _site("CtParent", "", field, "ct_table_select", 7)
        table = _site("CtParent", "", field + " (hidx : idx.toNat < 16)", "ct_table_select", 7)
        self.assertIn("hidx\n", table)
        self.assertIn("RecordedCtTableSelect.sameRun", table)
        self.assertIn("hP_out", table)
        move = _site("CtParent", "", field.replace("idx", "(a x)") +
                     " (h2 : gprAt s_entry 2 = flag)", "ct_gej_cmov", 9)
        self.assertIn("⟨pre,mR,mA⟩", move)
        self.assertIn("hP_r q hq.2", move)
        double = _site("CtParent", "", field.replace("idx", "(a x)"), "ct_gej_double", 4)
        self.assertIn("site_4 hc compat fermat", double)
        self.assertIn("hP_scr q hq.2", double)
