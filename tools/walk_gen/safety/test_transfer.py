# SPDX-License-Identifier: Apache-2.0
import unittest

from ..encodings import decode
from ..kernel_encodings import ALL_ENCODINGS
from .transfer import Access, Expr, State, args, trace, writes, writes_flags


def listing(*words):
    return tuple(decode("block", i, w, ALL_ENCODINGS) for i, w in enumerate(words))


class TransferTest(unittest.TestCase):
    def test_pair(self):
        a, b, c = trace(listing(0xa9bf7bfd, 0x910003fd, 0xa8c17bfd))
        self.assertEqual(a.access, Access(Expr(0, -16), 16, True, 8, (29, 30)))
        self.assertEqual(b.after.g[29], Expr(0, -16))
        self.assertEqual(c.access, Access(Expr(0, -16), 16, False, 8, (29, 30)))
        self.assertEqual(c.after.sp, Expr(0))
        self.assertEqual(c.after.g[30].source, "value")

    def test_post_and_flags(self):
        rows = listing(0xaa0003e3, 0xd2800000, 0xf8408462, 0x8b020000,
                       0xf1000421, 0x54ffffa1)
        a, b, c, d, e, f = trace(rows)
        self.assertEqual(c.access, Access(Expr(1), 8, False, 8, (2,)))
        self.assertEqual(c.after.g[3], Expr(1, 8))
        self.assertEqual(d.before.g[0], Expr(0, source="constant"))
        self.assertEqual(d.after.g[0].source, "value")
        self.assertEqual(e.after.g[1], Expr(2, -1))
        self.assertTrue(writes_flags(rows[4]))
        self.assertEqual(f.before.flags, 4)
        self.assertEqual(writes(rows[2]), {2, 3})

    def test_call(self):
        rows = listing(0x94000001, 0xd65f03c0)
        a, b = trace(rows, calls={0: {19, 30, 31}})
        self.assertEqual(args(b, [19]), (Expr(20),))
        self.assertEqual(a.after.sp, Expr(0))
        self.assertIsNone(a.after.g[30])
        with self.assertRaises(ValueError):
            args(b, [0])
        self.assertIsNone(trace(rows)[0].after.sp)

    def test_width_and_zero(self):
        a, b, c = trace(listing(0x11000400, 0xf9400001, 0xf10007ff))
        self.assertEqual(a.after.gpr[0], Expr(1, 1, width=32))
        self.assertIsNone(b.access.ea)
        self.assertEqual(c.after.sp, State.entry().sp)
        self.assertEqual(c.after.flags, 2)

    def test_invalid_writeback(self):
        with self.assertRaises(ValueError):
            trace(listing(0xf8408442))

    def test_page_requires_layout(self):
        rows = listing(0x90000000, 0x91004000)
        self.assertEqual(trace(rows)[1].after.g[0].source, "value")
        self.assertEqual(trace(rows, pages={0: Expr(32, -16)})[1].after.g[0], Expr(32))
        with self.assertRaises(ValueError):
            trace(rows, pages={0: Expr(1)})

    def test_wide_zero_extend(self):
        rows = listing(0x12800000, 0x91000400)
        self.assertEqual(trace(rows)[1].after.g[0], Expr(0, 1 << 32, source="constant"))
