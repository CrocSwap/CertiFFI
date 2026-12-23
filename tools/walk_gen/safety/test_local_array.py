# SPDX-License-Identifier: Apache-2.0
import unittest

from ..compose_cases import listing
from .compose import ENCODINGS
from .frame import infer
from .local_array import Array, Bound, analyze, index_bound
from .loop_skeleton import Unsupported

ALLOC = ("subImm", 1, 31, 31, 16, 0)
POP = ("addImm", 1, 31, 31, 16, 0)
PAIR = ("stp", 1, 0, 1, 31, 0)
FIRST = ("strU", 1, 0, 31, 0)
SECOND = ("strU", 1, 1, 31, 1)
READ = ("ldrU", 1, 1, 31, 0)
RET = ("ret", 30)


def plan(*body, array=Array(16, 2)):
    rows = listing(ALLOC, *body, POP, RET, encodings=ENCODINGS)
    return analyze(rows, infer(rows, index_bound=index_bound), array)


class LocalArrayTests(unittest.TestCase):
    def test_pair(self):
        p = plan(PAIR, READ)
        self.assertEqual(p.prefix(1), 0)
        self.assertEqual(p.prefix(2), 2)
        self.assertEqual(p.sites[2].first, 1)
        self.assertFalse(p.before[4])

    def test_hole(self):
        p = plan(SECOND, READ, FIRST, READ)
        self.assertEqual(p.prefix(2), 0)
        self.assertEqual(p.prefix(4), 2)

    def test_join(self):
        p = plan(("cbz", 1, 3, 2), PAIR, ("jump", 2), SECOND, READ)
        self.assertEqual(p.before[5], {1})
        with self.assertRaisesRegex(Unsupported, "uninitialized"):
            plan(("cbz", 1, 2, 2), PAIR, READ)

    def test_pop_push(self):
        with self.assertRaisesRegex(Unsupported, "uninitialized"):
            plan(PAIR, POP, ALLOC, READ)

    def test_partial(self):
        with self.assertRaisesRegex(Unsupported, "uninitialized"):
            plan(PAIR, ("strU", 0, 2, 31, 2), READ)
        self.assertEqual(plan(PAIR, ("strU", 0, 0, 31, 2), READ).before[3], {1})

    def test_loop_kill(self):
        with self.assertRaisesRegex(Unsupported, "uninitialized"):
            plan(PAIR, READ, ("strU", 0, 2, 31, 2), ("cbnz", 1, -2, 3))

    def test_bounds(self):
        with self.assertRaisesRegex(Unsupported, "boundary"):
            plan(PAIR, array=Array(8, 1))
        with self.assertRaisesRegex(Unsupported, "outside"):
            plan(READ, array=Array(24, 2))
        for args in [(16, 0), (12, 1), (8, 2)]:
            with self.assertRaises(Unsupported):
                Array(*args)


MASK = ("andImm", 1, 1, 0, 0, 0, 2)
LOAD = ("ldrReg", 1, 2, 3, 1, 31, 0)
STORE = ("strReg", 1, 2, 3, 1, 31, 1)


def loop(access=STORE, n=2):
    return [("movz", 1, 0, 0, 2), access, ("addImm", 1, 2, 2, 1, 0),
            ("subsImm", 1, 31, 2, n, 0), ("condBranch", -3, 1)]


class IndexTests(unittest.TestCase):
    def test_mask(self):
        rows = listing(MASK, LOAD, encodings=ENCODINGS)
        self.assertEqual(index_bound(rows, 1), Bound(2, 2, 0))

    def test_counted(self):
        for op in (STORE, LOAD):
            rows = listing(*loop(op), ("ret", 30), encodings=ENCODINGS)
            self.assertEqual(index_bound(rows, 1), Bound(2, 2, 0, 4))

    def test_bad_loop(self):
        for ops in (loop(n=0), loop((*LOAD[:-1], 2)),
                    [*loop()[:-1], ("condBranch", -3, 0)],
                    [*loop(), ("jump", -3)], [MASK, LOAD, ("jump", -1)]):
            with self.assertRaisesRegex(Unsupported, "index"):
                index_bound(listing(*ops, encodings=ENCODINGS), 1)

    def test_fill_then_masked_read(self):
        p = plan(*loop(), MASK, LOAD)
        self.assertEqual(p.prefix(2), 0)
        self.assertEqual(p.prefix(6), 2)
        self.assertEqual(p.sites[7].bound.count, 2)

    def test_indexed_holes(self):
        for ops in ((FIRST, MASK, LOAD), (MASK, STORE, READ), (*loop(n=1), READ)):
            with self.assertRaisesRegex(Unsupported, "uninitialized"):
                plan(*ops)

    def test_loop_read(self):
        self.assertEqual(plan(PAIR, *loop(LOAD)).prefix(3), 2)
        with self.assertRaisesRegex(Unsupported, "uninitialized"):
            plan(FIRST, *loop(LOAD))

    def test_slot_facts(self):
        p = plan(*loop(), MASK, LOAD)
        self.assertEqual(p.slot_facts(2, {-16: 3, -24: 5}), {-24: 5})
        self.assertEqual(p.slot_facts(6, {}), {-16: None, -8: None})
        self.assertEqual(p.slot_facts(7, {-8: 4}), {-16: None, -8: 4})
        self.assertEqual(list(p.offsets(7)), [-16, -8])

    def test_infer_locals(self):
        from .local_array import infer_locals
        for ops in ((PAIR, READ), (*loop(), MASK, LOAD)):
            rows = listing(ALLOC, *ops, POP, RET, encodings=ENCODINGS)
            frame = infer(rows, index_bound=index_bound)
            auto = infer_locals(rows, frame)
            if len(ops) == 2:
                self.assertIsNone(auto)
            else:
                self.assertEqual(auto, plan(*ops))


class IndexedSavedTests(unittest.TestCase):
    def test_disjoint_save(self):
        from .frame_saved import analyze as saved
        from .test_frame import save, restore
        rows = listing(save, ALLOC, *loop(), MASK, LOAD, POP, restore, RET,
                       encodings=ENCODINGS)
        _, facts = saved(rows)
        self.assertEqual(facts[7].slots, {-32: None, -24: None, -16: 19, -8: 30})
        self.assertEqual(facts[10].slots, {-16: 19, -8: 30})
        self.assertNotIn(0, facts[10].regs)

    def test_indexed_clobber(self):
        from .compose import Gap
        from .frame_saved import analyze as saved
        from .test_frame import save, restore
        for ops in ((MASK, STORE), loop()):
            with self.assertRaisesRegex(Gap, "missing its entry value"):
                saved(listing(save, *ops, restore, RET, encodings=ENCODINGS))
