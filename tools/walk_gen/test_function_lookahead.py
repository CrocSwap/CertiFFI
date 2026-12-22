# SPDX-License-Identifier: Apache-2.0
import unittest
from types import SimpleNamespace
from .function_spec import Buffer, FunctionSpec
from .encodings import Row
from .function_lookahead import emit_lookahead, lookahead_pre


class LookaheadTests(unittest.TestCase):
    def render(self, tag, fields):
        return emit_lookahead(Row(0,tag,fields,"next",()),depth=64)

    def test_arithmetic(self):
        for tag in ("addImm", "subImm"):
            premise, look, ready = self.render(tag,(1,3,2,1,0))
            self.assertEqual("",premise)
            self.assertIn("Timed." + tag[:3] + "Gpr",look)
            self.assertIn("trivial",ready)

    def test_pair(self):
        for base in (31,23):
            premise, look, ready = self.render("ldp",(1,3,2,base,1))
            self.assertIn("24#64",premise)
            self.assertIn("Timed.ldpX",look)
            self.assertIn("held.sp" if base == 31 else "held.reg23",ready)
            self.assertIn("pairBytes",ready)
            if base != 31:
                self.assertLess(ready.index("baseOf t.regs.gpr"),ready.index("rw [EC.baseOf_gpr"))

    def test_reject(self):
        for tag,fields in (("addImm",(1,31,1,0,0)),("ldp",(1,1,1,23,1)),
                           ("ldp",(1,1,2,4,1)),("ldp",(0,1,2,20,1))):
            with self.assertRaises(ValueError):
                self.render(tag,fields)

    def test_parent_windows(self):
        spec = FunctionSpec("ct_example", (Buffer("src",1,64,"r",8),),64,())
        parent = SimpleNamespace(spec=spec,depth=96)
        for rn, text in [(31,"frame.subspan 48"),(20,"span1.subspan 16")]:
            rows = [Row(0,"subImm",(1,31,31,64,0),"next",(1,)),
                    Row(0,"orr",(1,0,1,0,31,20),"next",(2,)),
                    Row(0,"bl",(1,),"call",(3,3)),
                    Row(0,"ldp",(1,2,9,rn,8),"next",(4,))]
            extra, look, _ = emit_lookahead(rows[3],depth=48,parent=parent,rows=rows,pc=2)
            self.assertNotIn("SpanAt",extra)
            self.assertIn("parentReady."+text,look)

    def test_register_lookahead_uses_reached_snapshot(self):
        for tag, fields, checks in (("lsrv",(1,7,8,1),2), ("bic",(0,0,3,1,5,6),3),
                                    ("movz",(0,0,9,3),3), ("orr",(1,0,2,0,31,7),3)):
            premise, look, ready = self.render(tag, fields)
            self.assertEqual("", premise)
            self.assertIn("Timed.ofSnapshots", look)
            self.assertIn("step" + tag.capitalize() + "Timed", look)
            self.assertIn("mem post (continues_of_ok", look)
            self.assertEqual(look.count("decide +kernel"), checks + 2)
            self.assertIn("trivial", ready)

    def test_unsigned_scalar_window(self):
        spec = FunctionSpec("ct_example", (Buffer("src",1,96,"r",8),),64,())
        parent = SimpleNamespace(spec=spec,depth=96)
        rows = [Row(0,"orr",(1,0,1,0,31,21),"next",(1,)),
                Row(0,"bl",(1,),"call",(3,2)), Row(0,"ldrU",(1,8,21,6),"next",(3,))]
        extra,look,ready = emit_lookahead(rows[2],depth=64,parent=parent,rows=rows,pc=1)
        self.assertIn("liveBase : s.regs.gpr[21] = caller.p1",extra)
        self.assertIn("parentReady.span1.subspan 64",look)
        self.assertIn("Timed.ldrU",look)
        self.assertIn("packedBytes",ready)
        self.assertIn("held.reg21",ready)
        self.assertIn("window.aligned",ready)
        self.assertIn("ScalarReady",lookahead_pre(rows[2]))
        extra,_,ready = self.render("ldrU",(1,4095,31,0))
        self.assertIn("32760#64) 8 8",extra)
        self.assertIn("held.sp",ready)

    def test_invalid_continuation(self):
        for fields in ((0,1,20,1),(1,1,19,31),(1,1,30,1),(1,1,18,1)):
            with self.assertRaises(ValueError):
                self.render("ldrU",fields)
        with self.assertRaises(ValueError):
            emit_lookahead(Row(0,"orr",(1,0,2,0,31,7),"jump",()),depth=32)
