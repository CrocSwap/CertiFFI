# SPDX-License-Identifier: Apache-2.0
import unittest
from types import SimpleNamespace

from ..encodings import Row, edges
from .loop_paths import paths, Unsupported, zero_registers


def code(*ops):
    return [Row(0, tag, tuple(fields), *edges(i, tag, fields))
            for i, (tag, *fields) in enumerate(ops)]


ret = ("ret", 30)
op = ("movz", 1, 0, 0, 0)


class PathsTests(unittest.TestCase):
    def test_early_exit(self):
        rows = code(("cbz", 1, 5, 0), op, ("cbnz", 0, 4, 1), op,
                    ("condBranch", (1 << 19)-3, 1), op, ret)
        ps = paths(rows, SimpleNamespace(head=1))
        self.assertEqual([(p.kind, p.cost) for p in ps],
                         [("skip", 3), ("enter", 1), ("exit", 3), ("back", 4), ("exit", 6)])
        self.assertEqual(ps[2].edges, ((2, 6),))
        self.assertEqual(ps[3].edges, ((2, 3), (4, 1)))
        self.assertEqual([p.before_ret for p in ps], [2, 1, 2, 4, 5])

    def test_rotated_body(self):
        rows = code(("jump", 3), ("cbz", 1, 5, 1), ("jump", 1),
                    ("cbnz", 0, (1 << 19)-2, 2), op, ("jump", (1 << 26)-4), ret)
        ps = paths(rows, SimpleNamespace(head=3))
        self.assertEqual({p.words for p in ps if p.kind == "back"}, {(3, 1, 2), (3, 4, 5, 1, 2)})
        self.assertEqual({p.cost for p in ps if p.kind == "exit"}, {3, 5})

    def test_straight_and_empty_prefix(self):
        self.assertEqual(paths(code(ret))[0].before_ret, 0)
        self.assertEqual(paths(code(ret, op, ret), entry=1)[0].words, (1, 2))
        ps = paths(code(("cbnz", 1, 0, 4), ret), SimpleNamespace(head=0))
        self.assertEqual([p.cost for p in ps], [0, 1, 2])

    def test_reject_gaps(self):
        for rows in ([], [None], code(("jump", 0)), code(("jump", 4)),
                     code(("bl", 1), ret), code(("br", 7), ret), code(op)):
            with self.subTest(rows=rows), self.assertRaises(Unsupported):
                paths(rows)
        with self.assertRaisesRegex(Unsupported, "unreachable"):
            paths(code(ret, op, ret), SimpleNamespace(head=1))

    def test_branch_zero_and_clobber(self):
        copy = ("orr", 1, 0, 1, 0, 31, 0)
        overwrite = ("movz", 1, 0, 7, 1)
        for tag, which in (("cbz", 0), ("cbnz", 1)):
            rows = code((tag, 1, 4, 1), copy, overwrite, ret, copy, overwrite, ret)
            arms = paths(rows)
            self.assertEqual(zero_registers(rows, arms[which]), {0})
            self.assertFalse(zero_registers(rows, arms[1-which]))
        rows = code(("cbz", 0, 2, 1), ret, copy, ret)
        self.assertFalse(zero_registers(rows, paths(rows)[0]))
