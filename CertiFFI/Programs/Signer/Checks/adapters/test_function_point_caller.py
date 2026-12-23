# SPDX-License-Identifier: Apache-2.0
"""Check both point result layouts and the live lookahead in a synthetic caller."""
from dataclasses import replace
import unittest

from walk_gen.encodings import Row
from .function_point_caller import emit_point_caller, emit_point_sites
from walk_gen.function_schedule import Schedule
from walk_gen.function_spec import Buffer, FunctionSpec


class CallerTests(unittest.TestCase):
    def setUp(self):
        spec = FunctionSpec("ct_example", (Buffer("rPtr",0,72,"w",8), Buffer("aPtr",1,96,"r",8)),
                            64, ("rPtr",), post="fun t => R P rPtr s₀ t")
        self.p = Schedule(spec, 80, ((0,"ct_fe_outer"),(1,"ct_fe_outer")), (), (2,))
        self.plans = {s: Schedule(replace(spec,symbol=s),16,calls,(),(2,))
                      for s,calls in [("ct_fe_outer",((1,"ct_fe_inner"),)),("ct_fe_inner",())]}
        self.source = ("EC.Example","EC.ct_example_contract")
        self.bl = Row(0,"bl",(1,),"call",())

    def test_shared_children_and_budget(self):
        for size,budget in ((72,"affineBudget"), (96,"doubleBudget")):
            bufs = self.p.spec.buffers
            p = replace(self.p, spec=replace(self.p.spec, buffers=(replace(bufs[0],size=size),bufs[1])))
            text = emit_point_caller(p,self.plans,[self.bl]*2,self.source)
            self.assertEqual(text.count("code.stoppedBl"),2)
            self.assertEqual(text.count("rowsCtFeInner :"),1)
            self.assertIn(budget,text)
            self.assertIn("Sequence.consumeKept",text)

    def test_site_window(self):
        caller = replace(self.p,spec=replace(self.p.spec,symbol="ct_outer"),calls=((0,"ct_example"),))
        rows = [self.bl,Row(0,"subImm",(1,0,29,8,0),"next",()),Row(30,"ret",(30,),"indirect",())]
        text = emit_point_sites(caller,self.p,self.plans,rows,self.source)
        self.assertIn("FieldClear (pc_0 + 4#64 + 4#64)",text)
        self.assertIn("Timed.subGpr",text)
        self.assertIn("CtFeInner.placedIndexed",text)
        chain = text.split("theorem chainReturn_0")[1]
        self.assertIn("rowsCtExample rowsCtFeOuter rowsCtFeInner", chain)
        self.assertIn("ReturnsN E P z.p0 z.stack 72 80 u t", chain)
        self.assertNotIn("Indexed.access", chain)
        with self.assertRaisesRegex(ValueError, "missing continuation"):
            emit_point_sites(caller,self.p,self.plans,rows[:2],self.source)

    def test_binary_inputs_and_stopped_children(self):
        dbl, mov = "ct_gej_double", "ct_gej_cmov"
        plans = dict(self.plans)
        for symbol in (dbl,mov):
            plans[symbol] = replace(self.p, spec=replace(self.p.spec,symbol=symbol))
        dst, src = self.p.spec.buffers
        for size,kind,budget in ((72,"Ge","gejAddGeBudget"),(96,"Gej","gejAddBudget")):
            spec = replace(self.p.spec, buffers=(replace(dst,size=96),src,Buffer("bPtr",2,size,"r",8)))
            p = replace(self.p, spec=spec, calls=((0,dbl),(1,mov)))
            text = emit_point_caller(p,plans,[self.bl]*2,self.source)
            self.assertIn("ct_gej_double_as_callee",text)
            self.assertIn("ct_gej_cmov_as_callee",text)
            self.assertIn(budget,text)
            self.assertEqual("h.span2.covers" in text, size == 72)
            self.assertIn("compat fermat k good det code clear",text)
            caller = replace(p,spec=replace(spec,symbol="ct_outer"),calls=((0,"ct_example"),))
            rows = [self.bl,Row(0,"subImm",(1,0,29,8,0),"next",()),Row(30,"ret",(30,),"indirect",())]
            site = emit_point_sites(caller,p,plans,rows,self.source)
            self.assertIn(f"other : {kind}MemAt s z.p2 b",site)
            self.assertIn(f"cb : {kind}Canonical b",site)
            self.assertIn("h input other ca cb start",site)
            self.assertNotIn("chainReturn",site)
