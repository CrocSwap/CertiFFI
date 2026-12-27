# SPDX-License-Identifier: Apache-2.0
"""Synthetic final-block tests. No image-derived inputs."""
import unittest
from dataclasses import replace
from .encodings import Row
from .function_epilogue import _access, emit_epilogue
from .function_prefix import fields_for
from .function_schedule import Schedule, split_basic_blocks
from .function_spec import Buffer, FunctionSpec


class EpilogueTests(unittest.TestCase):
    def test_sizes(self):
        for tag, fields, expected in [
            ("strbU", (65, 19, 8), (19,65,1)),
            ("strU", (0,16,19,8), (19,64,4)),
            ("stp", (0,6,9,19,8), (19,24,8)),
            ("ldp", (1,126,9,31,8), (31,-16,16)),
            ("ldpPost", (1,6,30,31,29), (31,0,16))]:
            self.assertEqual(_access(Row(0,tag,fields,"next",())), expected)

    def test_split_release_before_reload(self):
        rows = [Row(0,"stpPre",(1,126,30,31,29),"next",(1,)),
                Row(31,"subImm",(1,31,31,32,0),"next",(2,)),
                Row(0,"bl",(1,),"call",(3,3)),
                Row(31,"addImm",(1,31,31,32,0),"next",(4,)),
                Row(0,"ldpPost",(1,2,30,31,29),"next",(5,)),
                Row(0,"ret",(30,),"indirect",())]
        spec = FunctionSpec("ct_sample", (), 48, ())
        p = Schedule(spec,64,((2,"child"),),tuple(split_basic_blocks(rows)),(5,))
        out = emit_epilogue(p, rows, fields_for(p,rows,0), keep=True, restore_only=True)
        self.assertNotIn("CtSampleSequence", out)
        self.assertIn("have partialSP : b1_sp_4", out)
        self.assertIn("exact partialAlign", out)
        self.assertIn("h.budget.alignBits 3", out)
        self.assertIn("exact partialSP", out)
        self.assertNotIn("throughCalls", out)

    def test_external_store_and_reload(self):
        rows = [Row(0,"stpPre",(1,126,30,31,29),"next",(1,)),
                Row(19,"orr",(1,0,0,0,31,19),"next",(2,)),
                Row(0,"bl",(1,),"call",(3,3)),
                Row(8,"ldrU",(1,0,19,8),"next",(4,)),
                Row(0,"strU",(1,0,19,8),"next",(5,)),
                Row(0,"ldpPost",(1,2,30,31,29),"next",(6,)),
                Row(0,"ret",(30,),"indirect",())]
        spec = FunctionSpec("ct_example", (Buffer("dst",0,8,"rw",8),),16,("dst",))
        p = Schedule(spec,16,((2,"child"),),tuple(split_basic_blocks(rows)),(6,))
        output = emit_epilogue(p, rows, fields_for(p,rows,0))
        kept = emit_epilogue(p, rows, fields_for(p,rows,0), keep=True)
        self.assertNotIn("Sequence.Kept",output)
        for key in ("structure Sequence.Kept","ret.sp.trans","ret.gpr","h.2.2.reg29",
                    "theorem consumeKept","s = s₀ ∧ A s","ready t h.1 h.2"):
            self.assertIn(key,kept)
        leaf = replace(p, spec=replace(spec, symbol="child"), calls=())
        self.assertEqual(output, emit_epilogue(p, rows, fields_for(p,rows,0), plans={"child": leaf}))
        plans = {"child": replace(leaf, calls=((0,"left"), (1,"right"), (2,"left"))),
                 "left": replace(leaf, spec=replace(spec, symbol="left"), calls=((0,"shared"),)),
                 "right": replace(leaf, spec=replace(spec, symbol="right"), calls=((0,"shared"),)),
                 "shared": replace(leaf, spec=replace(spec, symbol="shared"))}
        nested = emit_epilogue(p, rows, fields_for(p,rows,0), plans=plans)
        self.assertIn("rowsChild rowsLeft rowsShared rowsRight start", nested)
        self.assertEqual(nested.count("clear.inChild.inLeft.inShared.here"), 1)
        self.assertNotIn("clear.inShared.here", nested)
        tail = output.split(".Sequence\n", 1)[1]
        self.assertIn("attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts", tail)
        for word in ("reg19", "s₀.regs.gpr.get ⟨30, by decide⟩", "packedBytes", "Spills.Saved.reads", "seg1Body",
                     "Spills.restore", "Live.loc 6", "first.append lastLog"):
            self.assertIn(word,output)
        rows[3] = Row(8,"ldrU",(1,0,2,8),"next",(4,))
        with self.assertRaisesRegex(ValueError, "unknown live register"):
            emit_epilogue(p,rows,fields_for(p,rows,0))
