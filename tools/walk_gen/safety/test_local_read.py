# SPDX-License-Identifier: Apache-2.0
import unittest

from .local_read import reaching_fill
from .loop_skeleton import Unsupported
from .test_local_array import FIRST, LOAD, MASK, PAIR, STORE, loop
from .test_local_values import program


class ReachingFillTests(unittest.TestCase):
    def test_latest_fill(self):
        rows, _ = program(*loop(), *loop((*STORE[:-1], 2)), MASK, LOAD)
        self.assertEqual(reaching_fill(rows, 12).kind, "counter")

    def test_counted_read(self):
        rows, _ = program(*loop(), *loop(LOAD))
        self.assertEqual(reaching_fill(rows, 7).word, 2)

    def test_intervening_store(self):
        for ops in [(FIRST,), (MASK, STORE), (("cbz", 1, 2, 3), FIRST)]:
            rows, _ = program(*loop(), *ops, MASK, LOAD)
            with self.assertRaisesRegex(Unsupported, "overwrite"):
                reaching_fill(rows, 7 + len(ops))

    def test_two_fills_at_join(self):
        rows, _ = program(*loop(), ("cbz", 1, 6, 3), *loop(), MASK, LOAD)
        with self.assertRaisesRegex(Unsupported, "unique"):
            reaching_fill(rows, 13)

    def test_initialized_without_fill(self):
        rows, _ = program(PAIR, MASK, LOAD)
        with self.assertRaisesRegex(Unsupported, "overwrite"):
            reaching_fill(rows, 3)

    def test_render_prefix(self):
        from .local_read import render_prefix
        for reg, result in [(1, "v"), (31, "0#64"), (2, "(x &&& 1#64)")]:
            rows, _ = program(*loop((*STORE[:-1], reg)), MASK, LOAD)
            proof = render_prefix(rows, 7)
            self.assertIn(f" 8 {result} := by", proof)
            self.assertIn("slot sp 16 k", proof)
            self.assertIn("pushPrefix room", proof)
            self.assertIn("readPrefix (x &&& 1#64)", proof)

    def test_render_requires_adjacent_mask(self):
        from .local_read import render_prefix
        rows, _ = program(*loop(), MASK, MASK, LOAD)
        with self.assertRaisesRegex(Unsupported, "immediate"):
            render_prefix(rows, 8)

    def test_stack_steps(self):
        from .loop_memory import step, effective
        rows, _ = program(*loop(), MASK, LOAD)
        for word, data, method in [(2, None, "stepStrRegTimed"), (7, "v", "stepIndexedLoadTimed")]:
            row = rows[word]
            args = dict(pre="a", post="z", address=effective(row, "a"), addr_eq="rfl",
                        span="span", perm="perm", data=data)
            with self.assertRaisesRegex(Unsupported, "stackOK"):
                step(row, word, **args)
            proof = step(row, word, stack="alignedSP", **args)
            for part in (method, "recordIndexed", "some (.extended 2 3 3)",
                         "(rn := 31)", "(alignedSP)", "regOffsetG 2 3 3"):
                self.assertIn(part, proof)
            if data:
                self.assertIn("IndexedRead.ldrReg", proof)

    def test_recorded_steps(self):
        from .local_steps import render_steps
        for reg, term in [(31, "0#64"), (2, "a.g[2]"), (1, "a.g[1]")]:
            rows, _ = program(*loop((*STORE[:-1], reg)), MASK, LOAD)
            proof = render_steps(rows, 7, "LocalSteps")
            for part in ("theorem edge2", "theorem edge7", "stepIndexedLoadTimed",
                         "stepStrRegTimed", "live.readGrant", "slotGrant",
                         f"(stored : {term} = f a.g[2].toNat)", "live.pushPrefix hi stored"):
                self.assertIn(part, proof)
            self.assertEqual(proof.count("ByteAccess.recordIndexed"), 5)

    def test_no_replay_over_clobber(self):
        from .local_steps import render_steps
        rows, _ = program(*loop(), FIRST, MASK, LOAD)
        from .compose import Gap
        with self.assertRaisesRegex(Gap, "overwrite"):
            render_steps(rows, 8, "LocalSteps")

    def test_fixed_trip_paths(self):
        from .compose import Gap, compose
        rows, _ = program(*loop(), MASK, LOAD)
        p = compose(rows, inputs={0, 1, 31}, local_read=7)
        self.assertEqual([(path.kind, path.cost) for path in p.paths],
                         [("enter", 2), ("back", 4), ("exit", 8)])
        self.assertEqual(p.skeleton.count, 2)
        self.assertIn("stack7", p.arguments(p.paths[-1]))
        self.assertIn("theorem finish", p.render(p.paths[-1], finish=True))
        with self.assertRaisesRegex(Gap, "unbound"):
            compose(rows, inputs={0, 31}, local_read=7)
        with self.assertRaisesRegex(Gap, "own head"):
            compose(rows, count_reg=2, local_read=7)

    def test_joint_run(self):
        from .local_run import render_run
        rows, _ = program(*loop(), MASK, LOAD)
        source = render_run(rows, "StackSteps")
        for part in ("path0.body", "path1.body", "path2.finish", "Loop.compare64",
                     "rw [Transfer.zeroX] at s1", "theorem outsideStore",
                     "OutsideFrame (stackScope s 16) s dst",
                     "Recorded plan E (stackScope s 16) 14 s dst",
                     "Run E 14 s dst", "Recorded plan E P 14 s dst",
                     "dst.regs.gpr[0] = s.regs.gpr[1]", "dst.regs.SP_EL0 = s.regs.SP_EL0"):
            self.assertIn(part, source)
        rows, _ = program(*loop((*STORE[:-1], 2)), MASK, LOAD)
        with self.assertRaisesRegex(Unsupported, "two-slot"):
            render_run(rows, "StackSteps")

    def test_reallocated_same_address(self):
        from .test_local_array import ALLOC, POP
        rows, _ = program(*loop(), POP, ALLOC, PAIR, MASK, LOAD)
        with self.assertRaisesRegex(Unsupported, "overwrite"):
            reaching_fill(rows, 10)

    def test_short_refill_mixes_sources(self):
        rows, _ = program(*loop(), *loop(n=1), MASK, LOAD)
        with self.assertRaisesRegex(Unsupported, "overwrite"):
            reaching_fill(rows, 12)

    def test_stale_decoding(self):
        from dataclasses import replace
        from .compose import Gap
        from .local_steps import render_steps
        rows, _ = program(*loop(), MASK, LOAD)
        stale = list(rows)
        stale[2] = replace(rows[2], word=rows[2].word ^ 1)
        with self.assertRaisesRegex(Gap, "stale decoded row"):
            render_steps(stale, 7, "LocalSteps")
