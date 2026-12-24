# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
import unittest

from .emit_block import BasicBlock
from .encodings import Row
from .function_field_chain import descent, emit_field_chain, _cost
from .function_field_groups import FieldGroups, emit_grouped_body, emit_grouped_return
from .function_schedule import Schedule
from .function_spec import Buffer, FunctionSpec


class FieldChainTests(unittest.TestCase):
    def setUp(self):
        dst = Buffer("rPtr", 0, 32, "rw", 8)
        leaf = FunctionSpec("ct_normal", (dst,), 0, ("rPtr",), pre="A E rPtr", post="Q E rPtr")
        args = (dst, Buffer("aPtr", 1, 32, "r", 8), Buffer("bPtr", 2, 32, "r", 8))
        spec = replace(leaf, symbol="ct_pair", frame=16, buffers=args)
        self.leaf = Schedule(leaf, 0, (), (BasicBlock(0,0,4,"fall"),), (4,))
        self.parent = Schedule(spec, 16, ((1,"ct_normal"),),
                               (BasicBlock(0,0,1,"fall"),BasicBlock(1,2,3,"fall")), (3,))
        self.plans = {"ct_pair": self.parent, "ct_normal": self.leaf}
        self.rows = [Row(29, "stpPre", (1,126,30,31,29), "next", ()),
                     Row(0, "bl", (1,), "call", (2,2))]

    def test_body_plus_each_ret(self):
        self.assertEqual(_cost(descent(self.parent,self.plans)), 9)
        text = emit_field_chain(self.parent, self.plans, self.rows)
        for term in ("Nat := 8", "∃ a b mid t", "LiveChain.prefix0", "CtNormal.chainReturn",
                     "fieldReturnAt", "Recorded plan E P (bodyCost z+1)", "Ready.chainInput"):
            self.assertIn(term, text)
        self.assertNotIn("Standalone.safe", text)

    def test_reject_branch_or_recursion(self):
        for calls in (((1,"ct_pair"),), ((1,"ct_normal"),(2,"ct_normal"))):
            with self.assertRaises(ValueError):
                descent(replace(self.parent,calls=calls), self.plans)

    def test_repeated_calls_share_a_target_certificate(self):
        spec = replace(self.parent.spec, symbol="ct_outer", buffers=self.parent.spec.buffers[:2],
                       pre="FE.Before E rPtr aPtr sp1 a s₀", post="FE.After E rPtr aPtr sp1 a s₀")
        p = Schedule(spec,32,((1,"ct_pair"),(4,"ct_pair")),(),(7,))
        link = FieldGroups("Sites", "permissionStop", ("ct_pair",))
        text = emit_grouped_body(p, self.plans, link)
        self.assertEqual(text.count("exact Shared.placedGroup CtOuter.listing CtPair.listing"), 1)
        self.assertIn("clear.inCtPair.inCtNormal.lookup code", text)
        self.assertIn("FE.After,permissionStop", text)
        out = emit_grouped_return(p, self.plans, link)
        from .function_field_groups import emit_grouped_chain
        child = emit_grouped_chain(p, self.plans, link)
        self.assertIn("rows rowsCtPair rowsCtNormal bl start", child)
        self.assertIn("n+1,t,front.append last,back,ret,log", child)
        self.assertIn("groupBody good det code h clear a", out)
        self.assertIn("rowsCtNormal : Standalone.CtNormal.Placed plan", out)
        with self.assertRaisesRegex(ValueError, "distinct callees"):
            emit_grouped_body(p, self.plans, replace(link, targets=("ct_pair","ct_pair")))

    def test_pair_frame_needs_no_value_claim(self):
        from .function_field_chain import live_parts
        rows = [Row(29,"stpPre",(1,126,30,31,29),"next",(1,)),
                Row(0,"stp",(1,0,9,0,8),"next",(2,)),
                Row(0,"bl",(1,),"call",(3,3)),
                Row(0,"ldpPost",(1,2,30,31,29),"next",(4,)),
                Row(0,"ret",(30,),"indirect",())]
        p = replace(self.parent, calls=((2,"ct_normal"),), returns=(4,),
                    blocks=(BasicBlock(0,0,2,"fall"),BasicBlock(1,3,4,"fall")))
        _, parts = live_parts(p, self.plans, rows, 0, raw=True)
        self.assertIn("¬ InFoot a.stack 16 q", parts["CtPairLivePrefix"])
        self.assertIn("t.regs.gpr[29] = s₀.regs.gpr[29]", parts["CtPairLiveFrame"])
        text = emit_field_chain(p, self.plans, rows, raw=True, internal=True)
        self.assertIn("CtPairInternal", text)
        self.assertNotIn("abbrev Placed", text)
        self.assertNotIn("chainBody", text)
        for key in ("result.frame", "result.callee", "Recorded.stepRet", "Returns.ofRet"):
            self.assertIn(key, text)
        rows[3] = Row(0,"ldpPost",(1,2,30,31,28),"next",(4,))
        with self.assertRaisesRegex(ValueError, "FP/LR pop"):
            live_parts(p, self.plans, rows, 0, raw=True)

    def test_read_only_result_is_inside_stack(self):
        buf = Buffer("aPtr", 0, 32, "r", 8)
        spec = FunctionSpec("ct_check", (buf,), 48, ("x0",), pre="A E aPtr", post="Q E aPtr")
        p = replace(self.parent, spec=spec, depth=48)
        rows = [Row(0,"stp",(1,4,30,31,29),"next",(1,)), self.rows[1]]
        text = emit_field_chain(p, self.plans, rows)
        self.assertIn("Returns E P z.stack z.stack 48", text)
        self.assertIn("h.apart0.excludes h.frame h.span0", text)
        self.assertNotIn("Returns E P z.p0", text)
        with self.assertRaisesRegex(ValueError, "scratch below"):
            emit_field_chain(p, self.plans, [Row(0,"stp",(1,0,30,31,29),"next",(1,)), self.rows[1]])
