# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
import unittest

from .encodings import Row
from .function_entry import emit_call, emit_entry, layout
from .function_spec import Buffer, FunctionSpec, Scalar


class EntryTests(unittest.TestCase):
    def setUp(self):
        self.dst = Buffer("dst", 0, 32, "rw", 8)
        self.src = Buffer("src", 1, 32, "r", 8)
        self.child = FunctionSpec("child", (self.dst,), 0, ("dst",))
        self.parent = FunctionSpec("parent", (self.dst, self.src), 48, ("dst",))
        self.rows = [Row(0, "subImm", (1, 31, 31, 48, 0), "next", (1,)),
                     Row(0, "addImm", (1, 0, 31, 0, 0), "next", (2,)),
                     Row(0, "bl", (3,), "call", (5, 3)),
                     Row(0, "ret", (), "indirect", ())]

    def test_private_placement(self):
        sp, p = layout(self.parent, 128)
        self.assertLessEqual(128, sp)
        self.assertLessEqual(sp, min(p.values()))
        self.assertEqual(max(p.values()) + 32, 4096)
        with self.assertRaises(ValueError):
            layout(self.parent, 4096)

    def test_exact_and_inactive(self):
        spec = replace(self.parent, exact=(("dst", "src"),))
        _, p = layout(spec, 64)
        self.assertEqual(p[0], p[1])
        spec = replace(spec, buffers=(self.dst, replace(self.src, size=0)))
        self.assertNotIn(1, layout(spec, 64)[1])

    def test_public_count(self):
        code = emit_entry(replace(self.parent, scalars=(Scalar("count", 2, 32),)), 64)
        self.assertIn("gpr[2].extractLsb' 0 32", code)
        self.assertNotIn("x2 ≠ 0", code)

    def test_arguments_and_link(self):
        code = emit_call(self.parent, self.child, self.rows, 2, 80)
        self.assertIn("snap.g[0] = a.stack + 80#64", code)
        self.assertIn("pc + 4#64", code)
        self.assertIn("BlPost u v 3#26", code)
        self.assertIn("a.stack,pc + 4#64,a.stack + 80#64", code)

    def test_reject_bad_offset_alignment_or_depth(self):
        for off in (1, 5, 24, 48):
            rows = list(self.rows)
            rows[1] = replace(rows[1], fields=(1, 0, 31, off, 0))
            with self.subTest(off=off), self.assertRaises(ValueError):
                emit_call(self.parent, self.child, rows, 2, 80)
        with self.assertRaises(ValueError):
            emit_call(self.parent, self.child, self.rows, 2, 80, caller_depth=112)

    def test_reject_read_only_forward(self):
        rows = list(self.rows)
        rows[1] = replace(rows[1], fields=(1, 0, 1, 0, 0))
        with self.assertRaises(ValueError):
            emit_call(self.parent, self.child, rows, 2, 80)

    def test_reject_missing_alias(self):
        alias = replace(self.child, buffers=(self.dst, self.src))
        rows = list(self.rows)
        rows[1] = replace(rows[1], fields=(1, 1, 0, 0, 0))
        with self.assertRaises(ValueError):
            emit_call(self.parent, alias, rows, 2, 80)

    def test_slack_depth_and_low_count(self):
        target = replace(self.child, scalars=(Scalar("n", 2, 32),))
        mov = Row(0x528001c2, "movz", (0, 0, 14, 2), "next", (3,))
        rows = self.rows[:2] + [mov] + self.rows[2:]
        code = emit_call(self.parent, target, rows, 3, 48, caller_depth=160)
        self.assertIn("snap.sp = a.stack + 112#64", code)
        self.assertIn("slice 4 48", code)
        self.assertIn("snap.g[2].extractLsb' 0 32 = 14#32", code)
        self.assertIn("a.stack + 64#64,pc + 4#64,a.stack + 112#64,14#32", code)

    def test_signature_halves(self):
        sig = Buffer("sig", 1, 64, "r", 1, residue=5)
        caller = replace(self.parent, buffers=(self.dst, sig))
        target = replace(self.child, buffers=(self.dst, replace(sig, size=32, residue=0)))
        _, slots = layout(caller, 128)
        for d in (0, 32):
            self.assertEqual((slots[1] + d) % 16, 5)
            rows = list(self.rows)
            rows[1] = replace(rows[1], fields=(1, 1, 1, d, 0))
            code = emit_call(caller, target, rows, 2, 80)
            self.assertIn(f"h.span1.subspan {d}", code)
            self.assertIn(f"h.alias0_1.subwindows", code)
        rows[1] = replace(rows[1], fields=(1, 1, 1, 33, 0))
        with self.assertRaises(ValueError):
            emit_call(caller, target, rows, 2, 80)

    def test_guarded_alias_and_global(self):
        src = replace(self.src, active="flag ≠ 0")
        table = Buffer("table", None, 72, "r", 8, base="p", rodata_offset="72")
        spec = replace(self.parent, buffers=(self.dst, src, table),
                       scalars=(Scalar("flag", 2, 32),),
                       disjoint_or_same=(("dst", "src"),))
        code = emit_entry(spec, 128)
        self.assertIn("alias0_1 : (a.x2.toNat ≠ 0) → a.p0 = a.p1 ∨ Apart", code)
        self.assertIn("span1 : (a.x2.toNat ≠ 0) → SpanAt", code)
        self.assertIn("alias1_table : (a.x2.toNat ≠ 0) → Apart", code)
        self.assertIn("rodata (72) 72 8", code)
        self.assertNotIn("pNone", code)
        with self.assertRaises(ValueError):
            replace(spec, exact=(("src","dst"),))

    def test_dynamic_output_and_result_pair(self):
        from .function_entry import result_view
        spec = replace(self.parent, result=("dst", "x0"))
        code = result_view(spec)
        self.assertIn("ResultBytes t a.p0 out.out0", code)
        self.assertIn("t.regs.gpr[0] = out.x0", code)
        self.assertIn("readResult h.memory hs fill h.span0", code)
        data = replace(self.src, size="n", capacity=129)
        spec = replace(self.parent, buffers=(self.dst, data), scalars=(Scalar("n", 3, 32),))
        code = emit_entry(spec, 128)
        self.assertIn("fit1 : x3.toNat ≤ 129", code)
        self.assertIn("reg1 : 0 < (a.x3.toNat) →", code)
        self.assertIn("alias0_1 : 0 < (a.x3.toNat) →", code)
        with self.assertRaises(ValueError):
            layout(replace(spec, buffers=(replace(data, capacity=None),)), 128)

    def test_incoming_snapshot_keeps_single_load(self):
        from .function_entry import emit_incoming
        from .function_schedule import Schedule
        rows = [self.rows[0], Row(0xf94033e8, "ldrU", (1,12,31,8), "next", (2,)),
                replace(self.rows[1], targets=(3,)), replace(self.rows[2], targets=(6,4)),
                self.rows[3]]
        parent = Schedule(self.parent, 128, ((3,"child"),), (), (4,))
        child = Schedule(self.child, 80, (), (), (4,))
        text = emit_incoming(parent, child, rows)
        self.assertIn("(d_1 : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes", text)
        self.assertIn("Forms.LoadStore.LdrImmU.dsz", text)
        self.assertIn("none (el0ReadByte? (seeReset s)) d_1", text)

    def test_batched_call_inventory(self):
        from .function_entry import emit_calls
        from .function_schedule import Schedule
        plan = Schedule(self.parent, 128, (), (), (3,))
        child = Schedule(self.child, 80, (), (), (0,))
        with self.assertRaises(ValueError):
            emit_calls(plan, {"child": child}, self.rows)
        code = emit_calls(replace(plan, calls=((2, "child"),)), {"child": child}, self.rows)
        self.assertIn("[2].all", code)
        self.assertIn("placedBL checkedCalls 2", code)

    def test_reuse_single_call_keeps_results_and_imports_the_site(self):
        from .function_entry import emit_calls
        from .function_schedule import Schedule
        plan = Schedule(self.parent, 128, ((2, "child"),), (), (3,))
        child = Schedule(self.child, 80, (), (), (0,))
        code = emit_calls(plan, {"child": child}, self.rows, reuse_site=True)
        self.assertIn("Standalone.ParentCall2\n", code)
        self.assertIn("theorem observe", code)
        for term in ("checkedCalls", "def child_2", "theorem bind_2"):
            self.assertNotIn(term, code)
        with self.assertRaisesRegex(ValueError, "one existing call site"):
            emit_calls(replace(plan, calls=()), {}, self.rows[:2], reuse_site=True)

    def test_incoming_only_selected_sites_and_live_flag(self):
        from .function_entry import emit_incoming
        from .function_schedule import Schedule
        parent = Schedule(self.parent, 128, ((2, "child"), (6, "other")), (), (7,))
        child = Schedule(replace(self.child, scalars=(Scalar("flag", 2, 64),)), 80, (), (), (4,))
        text = emit_incoming(parent, child, self.rows)
        for term in (".Parent.Incoming.Child", "theorem blockBind_2", "theorem bind_2",
                     ".g[2].extractLsb' 0 64", "stack x0 rfl u v", "[2].all"):
            self.assertIn(term, text)
        self.assertNotIn("bind_6", text)
        self.assertNotIn("ChildCalls", text)
        with self.assertRaises(ValueError):
            emit_incoming(replace(parent, calls=()), child, self.rows)
