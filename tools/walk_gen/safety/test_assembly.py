# SPDX-License-Identifier: Apache-2.0
import unittest
from dataclasses import replace

from ..emit_block import split_basic_blocks
from ..encodings import decode
from ..kernel_encodings import ALL_ENCODINGS
from .assembly import emit_segment
from .blocks import emit_block
from .transfer import trace


class AssemblyTests(unittest.TestCase):
    def setUp(self):
        self.roots = {
            0: dict(span="frame", reg="top", size=64, write="budget"),
            1: dict(span="input", reg="reg", size=8, write=None),
            32: dict(span="table", reg=None, size=64, base="origin", write=None),
        }
        self.call = dict(row="row", roots=self.roots, window_roots=[0, 1, 32],
                         sp_offset=-16, depth=32, sp="stackEq", args=["a", "b"])

    def test_projection(self):
        text = emit_segment(**self.call)
        self.assertIn("Assembly.stack (p).site (row) 1", text)
        self.assertEqual(text.count("List.forall_mem_cons.mpr"), 5)
        self.assertIn("(budget).write", text)
        self.assertIn("BitVec.add_zero (origin)", text)
        self.assertEqual(text.count("False.elim (bad rfl)"), 2)

    def test_symbolic_count(self):
        text = emit_segment(**dict(self.call, index="i", bound="hi", dynamic_count="n"))
        self.assertIn("Assembly.Ready (ctx) ((row) (n)) (i)", text)
        self.assertIn("Assembly.stack (p).site ((row) 1)", text)
        self.assertEqual(text.count("fits_constant rfl"), 3)
        self.assertEqual(text.count("aligned_constant rfl"), 3)
        self.assertEqual(text.count("(count := ((row) (n)).count)"), 3)
        with self.assertRaisesRegex(ValueError, "missing Lean"):
            emit_segment(**self.call, dynamic_count="")

    def test_frame_rejections(self):
        for depth, sp in [(64, -16), (0, 16), (33, -16), (0, -4), (-1, 0)]:
            with self.subTest(depth=depth, sp=sp), self.assertRaises(ValueError):
                emit_segment(**dict(self.call, depth=depth, sp_offset=sp))

    def test_missing(self):
        for patch in (dict(window_roots=[7]), dict(sp=""), dict(args=["a", None])):
            with self.assertRaises(ValueError):
                emit_segment(**dict(self.call, **patch))

    def test_iteration(self):
        text = emit_segment(**dict(self.call, prefix="h.reached", reached="h.cursor",
                                   index="i", bound="hi", guard="active"))
        self.assertIn("Assembly.Ready (ctx) (row) (i) (h.reached)", text)
        self.assertIn("(h.cursor), (active)", text)
        self.assertEqual(text.count("(i := (i))"), 3)

    def block(self, word, fields, mutate=lambda s: s, **kwargs):
        rows = [decode("test", i, w, ALL_ENCODINGS)
                for i, w in enumerate([word, 0xd65f03c0])]
        block, = split_basic_blocks(rows)
        return emit_block(rows, block, (fields, ()), mutate(trace(rows)), self.roots,
                          address=lambda i: "ea", sp=lambda i: "old", align="width", **kwargs)

    def test_preindex(self):
        t = self.block(0xa9bf7bfd, {"hSp_0": "(sp != aligned) = false",
                                   "hWr_0": "WriteOK E s₀ addr 16",
                                   "hAl_0": "Mem.Store.isAligned addr 16 = true"})
        self.assertIn("64 48 (-16)", t)
        self.assertIn("alignBits 4", t)
        self.assertIn("wr0.toWriteOK", t)
        self.assertIn("span0 wr0", t)

    def test_permissions(self):
        with self.assertRaisesRegex(ValueError, "write permission"):
            self.block(0xf9000001, {"hWr_0": "WriteOK E s₀ addr 8"})
        with self.assertRaisesRegex(ValueError, "outside allocation"):
            self.block(0xf9000401, {"hWr_0": "WriteOK E s₀ addr 8"})

    def test_actual_read(self):
        fields = {"hRead_0": "ReadOK s₀ current addr 8 bytes"}
        with self.assertRaisesRegex(ValueError, "byte view"):
            self.block(0xf9400001, fields)
        t = self.block(0xf9400001, fields,
                       read=lambda i, *terms: "load " + " ".join(terms))
        self.assertIn("load current addr 8 bytes", t)

    def test_mismatch(self):
        with self.assertRaisesRegex(ValueError, "missing block field"):
            self.block(0xf9400001, {})
        with self.assertRaisesRegex(ValueError, "missing transfer"):
            self.block(0xf9400001, {}, lambda s: (replace(s[0], access=None),))
        with self.assertRaisesRegex(ValueError, "unresolved block fields"):
            self.block(0x91000400, {"unbound": "True"})
