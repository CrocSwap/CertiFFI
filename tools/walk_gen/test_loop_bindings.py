# SPDX-License-Identifier: Apache-2.0
"""Synthetic control graphs only. Concrete instruction words are never tracked."""
import unittest
from dataclasses import replace

from .active_buffers import active_premise
from .encodings import Row
from .function_spec import Buffer, FunctionSpec, Loop, LoopScope, Scalar
from .function_schedule import Schedule
from .loop_slots import pieces, saved_slots
from .loop_bindings import emit_named_loop, emit_call_edges
from .loop_bindings import bind_loop, emit_bounded, emit_counted, guard_term


def branch(target, fall):
    return Row(0, "condBranch", (0, 1), "branch", (target, fall))


class LoopTests(unittest.TestCase):
    def setUp(self):
        self.ret = Row(0, "ret", (30,), "indirect", ())
        self.rows = [Row(0, "cbz", (0, 0, 3), "branch", (4, 1)),
                     Row(0, "bl", (0,), "call", (-7, 2)),
                     branch(1, 3), Row(0, "jump", (), "jump", (4,)), self.ret]
        self.loop = Loop(1, "n / 64", "I")

    def test_division_and_remainder(self):
        e = bind_loop(self.rows, self.loop)
        self.assertEqual((e.guard, e.latch, e.exhausted), (0, 2, 3))
        for count in (0, 1, "n / 64", "n % 64"):
            code = emit_counted(self.rows, replace(self.loop, count=count))
            self.assertIn(f"(({count}) : Nat)", code)
            self.assertIn("cbzIsZero 0#1 3#5", code)
            self.assertIn("RecordedContract.dowhile", code)
            self.assertIn("last pos", code)
        self.assertIn("= false", guard_term(replace(self.rows[0], tag="cbnz")))

    def test_early_exit(self):
        rows = [branch(4, 1), branch(5, 2), Row(0, "next", (), "next", (3,)),
                branch(1, 4), self.ret, self.ret]
        loop = Loop(1, 256, "I", "leave")
        e = bind_loop(rows, loop)
        self.assertEqual((e.success, e.success_target, e.exhausted), (1, 5, 4))
        self.assertIsNone(e.guard)
        code = emit_bounded(rows, loop)
        self.assertIn("RecordedContract.bounded", code)
        self.assertIn("attempt 0 positive", code)
        self.assertIn("last.seq finish", code)
        with self.assertRaises(ValueError):
            bind_loop(rows, replace(loop, exit_relation=""))
        with self.assertRaises(ValueError):
            emit_bounded(rows, replace(loop, count=0))

    def test_bounded_calls_keep_full_footprint(self):
        rows = [branch(6, 1), Row(0, "bl", (0,), "call", (-3, 2)),
                Row(0, "bl", (0,), "call", (-7, 3)), branch(7, 4),
                Row(0, "next", (), "next", (5,)), branch(1, 6), self.ret, self.ret]
        loop = Loop(1, 4, "I", "leave", scope=LoopScope(binders=(("s₀", "State"),)))
        spec = FunctionSpec("ct_test", (), 16, ("x0",), loops=(loop,))
        plan = Schedule(spec, 32, ((1,"g"), (2,"f")), (), (6,7))
        text = emit_named_loop(plan, rows, shared_spills=True)
        self.assertIn("have attempt", text)
        for pc in (1,2):
            self.assertIn(f"(child{pc} k hk).record", text)
        for pred in ("tested k", "pending k", "k i"):
            self.assertIn(pred+" s ∧ Saves P z.stack s₀ s", text)
        self.assertNotIn("(loc : Nat → VA)", text)
        self.assertIn("RecordedContract.bounded", text)

    def test_bad_graph(self):
        for change in ({0: branch(2, 1)}, {2: self.ret}, {3: branch(1, 4)}):
            with self.assertRaises(ValueError):
                bind_loop([change.get(i, r) for i, r in enumerate(self.rows)], self.loop)

    def test_no_pointer_condition_on_absence(self):
        a = Buffer("data", 0, 32, "r", 1, active="flag ≠ 0")
        b = Buffer("other", 1, "n", "w", 4)
        self.assertEqual(active_premise([a,b], "Apart"), "(flag ≠ 0) → 0 < (n) → Apart")
        self.assertEqual(active_premise([a,replace(b, size=0)], "Apart"), "True")
        self.assertEqual(active_premise([replace(a, active="False")], "Align"), "True")

class NamedLoops(unittest.TestCase):
    def setUp(self):
        self.rows = [
            Row(0, "subImm", (1,31,31,48,0), "next", (1,)),
            Row(0, "stp", (1,0,30,31,29), "next", (2,)),
            Row(0, "stp", (1,2,22,31,21), "next", (3,)),
            Row(0, "strU", (1,4,31,23), "next", (4,)),
            Row(0, "cbz", (0,0,4), "branch", (10,5)),
            Row(0, "next", (), "next", (6,)),
            Row(0, "bl", (0,), "call", (-4,7)),
            Row(0, "bl", (0,), "call", (-4,8)),
            Row(0, "next", (), "next", (9,)),
            branch(5,10),
            Row(0, "ret", (30,), "indirect", ())]
        self.loop = Loop(5, "items / 8", "Saved.iteration origData",
                         scope=LoopScope(binders=(("origData", "VA"),)))
        self.plan = Schedule(FunctionSpec("ct_test", (), 48, ("x0",),
                             scalars=(Scalar("items",4,32),), loops=(self.loop,)),
                             80, ((6,"f"), (7,"f")), (), (10,))

    def test_named_two_calls(self):
        text = emit_named_loop(self.plan, self.rows, bundled=True)
        self.assertIn("Saved.iteration origData", text)
        self.assertIn("z.x4.toNat / 8", text)
        self.assertIn("bl_6 (cut6 k) (cut7 k)", text)
        self.assertIn("bl_7 (cut7 k) (cut8 k)", text)
        self.assertIn("(child6 k hk).record", text)
        self.assertIn("(child7 k hk).record", text)
        self.assertIn("Recorded.stepBl", text)
        self.assertIn("old.resume ret ok", text)
        self.assertIn("filled : Filled P (el0ReadByte? (seeReset s))", text)
        self.assertIn("exact ret.mem.present", text)
        self.assertIn("orig.regs.gpr[23].extractLsb'", text)
        self.assertNotIn("ReplayState", text)
        self.assertEqual(saved_slots(self.plan, self.rows),
                         ((32,(29,30)),(48,(21,22)),(64,(23,))))
        self.assertEqual(pieces(self.rows, 5, 9),
                         [(5,6,False),(6,7,True),(7,8,True),(8,9,False)])

    def test_bad_edges_and_slots(self):
        with self.assertRaisesRegex(ValueError, "schedule"):
            emit_named_loop(replace(self.plan,calls=self.plan.calls[:1]),self.rows)
        for pc, bad in [(7,dict(targets=(-4,9))),
                        (2,dict(fields=(1,1,22,31,21))),
                        (3,dict(fields=(1,6,31,23)))]:
            rows = list(self.rows)
            rows[pc] = replace(rows[pc],**bad)
            with self.assertRaises(ValueError):
                emit_named_loop(self.plan, rows)
        with self.assertRaisesRegex(ValueError, "branch"):
            pieces(self.rows, 5, 10)

    def test_straight(self):
        rows = list(self.rows)
        for i in (4,9):
            rows[i] = Row(0,"next",(),"next",(i+1,))
        plan = replace(self.plan,spec=replace(self.plan.spec,loops=()))
        text = emit_call_edges(plan, rows)
        self.assertIn("theorem calls6", text)
        self.assertIn("child6.record", text)
        self.assertIn("child7.record", text)
        self.assertIn("BlSite E pc target w imm ∧", text)
        self.assertIn("Child E plan P stackBase orig bl_6", text)
        self.assertIn("good det actual cur placed plain", text)
        self.assertNotIn("RecordedContract plan env", text)
        self.assertNotIn("Standalone.safe", text)
        self.assertNotIn("countedJoin", text)

    def test_shared_saved_bytes(self):
        text = emit_named_loop(self.plan, self.rows, shared_spills=True)
        self.assertIn("CtTestSpills", text)
        self.assertIn("CtTestPersistent", text)
        self.assertIn("Walks (seeReset orig) (seeReset s) ∧", text)
        self.assertIn("s.regs.SP_EL0 = stackBase + 32#64 ∧", text)
        self.assertIn("theorem Saves.ofLive", text)
        self.assertIn("theorem Saves.live", text)
        self.assertIn("Filled P (el0ReadByte? (seeReset s)) ∧", text)
        self.assertNotIn("abbrev Saves (_P", text)
        self.assertIn("pending k s ∧ Saves P z.stack orig s", text)
        self.assertRegex(text, r"Saved.iteration origData .* k s ∧ Saves P z.stack orig s")
        self.assertIn("Spills.Saved (el0ReadByte? (seeReset s)) (stackBase + 32#64)",text)
        self.assertIn("Saves P stackBase orig t ∧",text)
        self.assertIn("Recorded.stepBl",text)
        self.assertNotIn("32 8",text)
        self.assertNotIn("Returns env",text)
        self.assertNotIn("structure Saves",text)

class CountedCalls(unittest.TestCase):
    """Both pair-input and triple-input child calls share one countdown."""

    @staticmethod
    def example(arity):
        from .emit_block import split_basic_blocks
        head = 5
        pc = head + arity
        rows = [
            Row(0, "subImm", (1,31,31,64,0), "next", (1,)),
            Row(0, "stp", (1,4,30,31,29), "next", (2,)),
            Row(0, "orr", (1,0,0,0,31,19), "next", (3,)),
            Row(0, "cbz", (0,0,2), "branch", (pc+3,4)),
            Row(0, "orr", (0,0,2,0,31,20), "next", (5,)),
            *(Row(0, "addImm", (1,i,31,0,0), "next", (head+i+1,)) for i in range(arity)),
            Row(0, "bl", (9,), "call", (-3,pc+1)),
            Row(0, "subsImm", (0,20,20,1,0), "next", (pc+2,)),
            branch(head,pc+3),
            Row(0, "ldp", (1,4,30,31,29), "next", (pc+4,)),
            Row(0, "stp", (1,0,9,19,8), "next", (pc+5,)),
            Row(0, "addImm", (1,31,31,64,0), "next", (pc+6,)),
            Row(0, "ret", (30,), "indirect", ())]
        spec = FunctionSpec("ct_example",(Buffer("out",0,32,"w",8),),64,("out",),
                            scalars=(Scalar("n",2,32),),loops=(Loop(head,"n","I"),))
        plan = Schedule(spec,112,((pc,"ct_child"),),tuple(split_basic_blocks(rows)),(pc+6,))
        return plan,rows

    def test_call_count_and_arguments(self):
        from .loop_bindings import _replay, _counted
        for arity in (2,3):
            plan,rows = self.example(arity)
            code = _replay(plan,rows,"z.x2.toNat",child_steps=7)
            self.assertIn("RecordedContractN.guarded",code)
            self.assertIn(f"else 2 + z.x2.toNat * {arity+10}",code)
            self.assertIn("Run env 8 u t",code)
            self.assertIn("seg2Body env safe det s s",code)
            self.assertEqual("u.regs.gpr[2] = u.regs.SP_EL0" in code,arity==3)
            joint = _counted(plan,rows,7)
            self.assertIn("Run E 7 v t",joint)
            self.assertIn("Recorded.stepBl",joint)
            self.assertIn("Recorded plan E P (bodyCost z)",joint)
            self.assertEqual("(x2.trans front.sp)" in joint,arity==3)

    def test_reject_wrong_bypass_or_stack_input(self):
        from .loop_bindings import _replay
        plan,rows = self.example(3)
        for i,change in [(3,dict(targets=(12,4))), (7,dict(fields=(1,2,31,8,0)))]:
            bad=rows.copy()
            bad[i]=replace(rows[i],**change)
            with self.assertRaises(ValueError):
                _replay(plan,bad,"z.x2.toNat",child_steps=7)
        with self.assertRaisesRegex(ValueError,"positive child"):
            _replay(plan,rows,"z.x2.toNat",child_steps=0)

    def test_counted_scalar_adapter(self):
        from .function_scalar_count import emit_counted_scalar
        plan,rows = self.example(3)
        spec = replace(plan.spec,buffers=(Buffer("out",0,32,"w",8),
                     Buffer("aPtr",1,32,"r",8)),pre="fun s => Read aPtr s",post="Post a out n")
        bound = replace(plan,spec=spec)
        source = "Scalar.CtExample", "Scalar.CtExample.ct_example_contract"
        text = emit_counted_scalar(bound,rows,source)
        for fragment in ("Read z.p1 s", "Post a z.p0 n", "childRows", "omitPC_away",
                         "Standalone.CtChild.liveReturn", "clear.inCtChild.code",
                         "fieldReturnAt", "Recorded plan E P (bodyCost z+1)", "awayByte stk"):
            self.assertIn(fragment,text)
        with self.assertRaisesRegex(ValueError,"operands"):
            emit_counted_scalar(plan,rows,source)
        with self.assertRaisesRegex(ValueError,"adapter inventory"):
            emit_counted_scalar(bound,rows,("Other","Other.run"))


class ReachedBindings(unittest.TestCase):
    def setUp(self):
        from .emit_block import split_basic_blocks
        self.rows = (Row(0, "bl", (0,), "call", (-5, 1)), branch(5, 2),
                     Row(0, "next", (), "next", (3,)), Row(0, "bl", (0,), "call", (-5, 4)),
                     branch(2, 5), Row(0, "bl", (0,), "call", (-5, 6)),
                     Row(0, "next", (), "next", (7,)), branch(6, 8),
                     Row(0, "ret", (30,), "indirect", ()))
        loops = (Loop(2, "n / 8", "Rounds", scope=LoopScope(ascending=True), window="indexed"),
                 Loop(6, 8, "Copy", scope=LoopScope(), window="bytes"))
        self.spec = FunctionSpec("ct_example", (), 16, (), scalars=(Scalar("n", 3, 32),), loops=loops)
        self.plan = Schedule(self.spec, 32, ((0, "leaf"), (3, "leaf"), (5, "leaf")),
                             tuple(split_basic_blocks(self.rows)), (8,), self.rows)

    def test_one_schedule(self):
        bound = self.plan.bind(self.rows)
        self.assertIs(bound, self.plan.bindings)
        first, last = bound.regions
        self.assertEqual((first.edges.guard, first.edges.exhausted, last.edges.exhausted), (1, 5, 8))
        self.assertIn("remainingRank", first.context.invariant)
        self.assertEqual([(s.head, s.pc, s.resume) for s in bound.sites],
                         [(None, 0, 1), (2, 3, 4), (None, 5, 6)])
        self.assertEqual(bound.select([3], [0, 5]), (bound.sites[1],))
        for selected, other in (([3], [0]), ([3, 5], [0, 5]), ([0, 3, 3], [5]), ([3], [0, 9])):
            with self.assertRaises(ValueError):
                bound.select(selected, other)

    def test_loop_windows(self):
        from .record_caller import _windows, Caller
        caller = Caller("Owner", "leaf", {}, {}, (), "", "invoke", "win",
                        {0: "entry"}, (5,), "h.sp", "exit.sp")
        calls, blocks, masks = _windows(self.plan, caller)
        self.assertEqual(calls, {0: "entry", 3: "indexed"})
        self.assertEqual(blocks, {self.plan.blocks[-1].idx: "bytes"})
        self.assertNotIn(6, blocks)
        self.assertFalse(masks)
        first, last = self.spec.loops
        for change in (replace(first, window=""), replace(first, helper="Mask.step")):
            with self.assertRaises(ValueError):
                _windows(replace(self.plan, spec=replace(self.spec, loops=(change, last))), caller)
        for change in (replace(caller, bypass=()), replace(caller, calls={0: "x", 3: "y"})):
            with self.assertRaises(ValueError):
                _windows(self.plan, change)

    def test_listing_drift(self):
        rows = list(self.rows)
        rows[0] = replace(rows[0], targets=(-5, 2))
        with self.assertRaisesRegex(ValueError, "different listing"):
            self.plan.bind(rows)
        with self.assertRaisesRegex(ValueError, "continuation"):
            replace(self.plan, rows=tuple(rows)).bindings
        with self.assertRaisesRegex(ValueError, "duplicate loop"):
            replace(self.plan, spec=replace(self.spec, loops=self.spec.loops * 2)).bindings
