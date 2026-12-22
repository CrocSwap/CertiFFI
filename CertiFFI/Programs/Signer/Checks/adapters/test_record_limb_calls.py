# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
from types import SimpleNamespace as Obj
import unittest

from walk_gen.loop_bindings import Site
from walk_gen.record_limb import LimbField
from .record_limb_calls import _interface, _site, _transfers


def field(pc, child, *args):
    return LimbField(Site(pc, child, pc+1, 0), "(s_entry : State) : RecordedPath plan E data",
                     tuple((f"hx{i}", i, arg) for i, arg in enumerate(args)))


class LimbCallTests(unittest.TestCase):
    def setUp(self):
        self.plan = Obj(calls=[(1, "ct_gej_add_ge")],
                        spec=Obj(symbol="ct_parent", buffers=[Obj(reg=1, name="pPtr")]))
        self.plans = {"ct_gej_add_ge": Obj(depth=976)}
        self.params = ("addGeStack", "addGePre", "pPtr")
        self.f = field(1, "ct_gej_add_ge", "(local r)", "(local a)", "pPtr")

    def test_incoming(self):
        result, env = _interface(self.plan, self.plans, self.params, [self.f])
        self.assertTrue(result.endswith("Gen.CtParent.listing) 976 (mixedPre E) z.p1"))
        text = _site("CtParent", "", self.f, env)
        for key in ("RecordedPath (Indexed.access deck)", "Incoming.CtGejAddGe.bind_1",
                    "\n    x2\n", "mA mB hCA hCB", "jump.append run,bl.append log", "hP_unt q hq"):
            self.assertIn(key, text)
        for args in (self.f.registers[:-1], self.f.registers[::-1]):
            with self.assertRaises(ValueError):
                _site("CtParent", "", replace(self.f, registers=args), env)

    def test_inventory(self):
        for plans, params, fields in (({}, self.params, [self.f]), (self.plans, self.params, []),
                                      (self.plans, self.params, [field(2, "ct_gej_add_ge")]),
                                      (self.plans, self.params, [field(1, "ct_gej_double")]),
                                      (self.plans, ("absent",), [self.f])):
            with self.assertRaises(ValueError):
                _interface(self.plan, plans, params, fields)
        with self.assertRaises(ValueError):
            _transfers("")

    def test_scalar_and_protection(self):
        select = field(7, "ct_table_select", "(r x)", "idx")
        with self.assertRaises(ValueError):
            _site("CtParent", "", select, {})
        table = _site("CtParent", "", replace(select, bounded_index=True), {})
        self.assertIn("hidx\n", table)
        self.assertIn("RecordedCtTableSelect.sameRun", table)
        self.assertIn("hP_out", table)
        move = _site("CtParent", "", field(9, "ct_gej_cmov", "(r x)", "(a x)", "flag"), {})
        self.assertIn("⟨pre,mR,mA⟩", move)
        self.assertIn("hP_r q hq.2", move)
        double = _site("CtParent", "", field(4, "ct_gej_double", "(r x)", "(a x)"), {})
        self.assertIn("site_4 hc compat fermat", double)
        self.assertIn("hP_scr q hq.2", double)
