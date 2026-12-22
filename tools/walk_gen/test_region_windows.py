# SPDX-License-Identifier: Apache-2.0
"""Check generated footprint bindings on synthetic instruction sequences."""
from types import SimpleNamespace
import unittest

from .emit_block import split_basic_blocks
from .encodings import decode
from .function_prefix import fields_for
from .region_windows import Binding, View, Window, _slice, render_windows


def trial():
    symbol = "ct_example"
    # LDR W10, [X1] / STR W10, [X8,#4] / RET
    rows = [decode(symbol, i, op) for i, op in enumerate([0xb940002a, 0xb900050a, 0xd65f03c0])]
    plan = SimpleNamespace(spec=SimpleNamespace(symbol=symbol), blocks=split_basic_blocks(rows),
                           calls=(), returns=(2,))
    windows = {"source": Window("c.src", 32, 1), "dest": Window("c.dst", 64, 4, True)}
    views = {1: View("source", ("hs",), "j", 4), 8: View("dest", ("hd",))}
    binding = Binding(views, "d",
                      "{j : Nat} (hj : j < 8) (hs : g[1] = c.src + BitVec.ofNat 64 (4 * j)) "
                      "(hd : g[8] = c.dst) (d : BitVec 32)")
    return plan, rows, fields_for(plan, rows, 0), (1, 4, 8), "Trial.Args", "Trial.Probe", windows, {0: binding}


class WindowTests(unittest.TestCase):
    def test_anchor(self):
        text = render_windows(*trial())
        self.assertIn("WriteNormalOK E c.s₀", text)
        self.assertIn("Coverage0 E P widthCtExample c.s₀", text)
        self.assertIn("w.source.subspan (4 * (j) + 0)", text)
        self.assertIn("w.write_dest (4) 4", text)

    def test_local_anchor_and_guard(self):
        a = trial()
        a[-2]["source"] = Window("c.g[1]", "c.g[3].toNat", 1, guard="c.g[3] ≠ 0")
        t = render_windows(*a, snapshot=True)
        self.assertIn("(s₀ : State) (c : StateSnap)", t)
        self.assertIn("write_dest : ∀ off size, off + size ≤ 64 → WriteNormalOK E s₀", t)
        self.assertIn("(c.g[3] ≠ 0) → SpanAt P (c.g[1]) (c.g[3].toNat) 1", t)
        self.assertIn("(w.source (by assumption)).subspan", t)
        self.assertNotIn("c.s₀", t)

    def test_alignment(self):
        args = trial()
        with self.assertRaisesRegex(ValueError, "alignment"):
            render_windows(*args[:3], (4, 4, 8), *args[4:])

    def test_unknown_register(self):
        args = trial()
        del args[-1][0].registers[8]
        with self.assertRaisesRegex(ValueError, "unknown pointer"):
            render_windows(*args)

    def test_strided_pair(self):
        row = decode("example", 0, 0xa9420821)
        off, size, _ = _slice(row, 8, View("base", (), "k", 72, 8), Window("c.ptr", 1088, 8))
        self.assertEqual((off, size), ("72 * (k) + 40", 16))

    def test_reuse_after_postindex(self):
        from .kernel_encodings import ALL_ENCODINGS
        args = trial()
        p, rows = args[:2]
        rows[0] = decode("example", 0, 0xb840442a, ALL_ENCODINGS)
        rows[1] = decode("example", 1, 0xb900042a)
        self.assertEqual(rows[0].tag, "ldrPost")
        self.assertEqual(rows[0].fields[-2], rows[1].fields[-2])
        with self.assertRaisesRegex(ValueError, "reused writeback"):
            render_windows(p, rows, fields_for(p, rows, 0), *args[3:])

    def test_signed_stack_update(self):
        from .kernel_encodings import ALL_ENCODINGS
        p, rows = trial()[:2]
        rows[0] = decode("example", 0, 0xa9be7bfd, ALL_ENCODINGS)
        rows[1] = decode("example", 1, 0xa90153f3, ALL_ENCODINGS)
        self.assertEqual(rows[0].tag, "stpPre")
        t = render_windows(p, rows, fields_for(p, rows, 0), (8, 8, 8), "Trial.Args", "Trial.Probe",
                           {"frame": Window("c.bottom", 32, 16, True)},
                           {0: Binding({31: View("frame", (), "", 1, 32)}, "", initial=True)})
        self.assertIn("w.frame.subspan (0)", t)
        self.assertIn("w.frame.subspan (16)", t)

    def test_unscaled(self):
        from .kernel_encodings import ALL_ENCODINGS
        row = decode("example", 0, 0xb85fc02a, ALL_ENCODINGS)
        win = Window("c.dst", 128, 4)
        self.assertEqual(_slice(row, 4, View("dest", (), "n", 4, 8), win)[0], "4 * (n) + 4")
        with self.assertRaisesRegex(ValueError, "outside window"):
            _slice(row, 4, View("dest"), win)
