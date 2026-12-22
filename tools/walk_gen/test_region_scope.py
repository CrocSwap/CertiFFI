# SPDX-License-Identifier: Apache-2.0
from types import SimpleNamespace
import unittest

from .region_scope import _edge, _extras, emit_region_scope


class RegionScopeTests(unittest.TestCase):
    def test_indexed_scope(self):
        plan = SimpleNamespace(spec=SimpleNamespace(symbol="ct_example"), blocks=[])
        for deck in ("IndexedDeck", "IndexedExampleDeck"):
            src = emit_region_scope(plan, {}, "", deck=deck)
            self.assertIn(".Standalone." + deck + "\n", src)
            self.assertIn("Scope (Indexed.access ctx) E P s₀ base", src)
            self.assertIn("(atBase : Shared.base Gen.CtExample.listing = base)", src)
            self.assertIn("bound hc (l := Gen.CtExample.listing)", src)
            self.assertIn("rw [selectCtExample] at rows", src)
            self.assertIn("refine ⟨stores, ?_⟩", src)
        with self.assertRaisesRegex(ValueError, "invalid scope deck"):
            emit_region_scope(plan, {}, "", deck="IndexedDeck\nopen Foo")

    def test_extra(self):
        c = """theorem Coverage2.ofAccess (ok : Block2Ok)
    (read71 : SpanAt P g[2] 1 1)
    (frame : SpanAt P sp 48 16) :
    Coverage2 E P W s₀ base g sp fl V := by"""
        args, terms = _extras(2, c)
        self.assertEqual(terms, " read71 frame")
        self.assertIn("g.get ⟨2, by decide⟩", args)
        with self.assertRaisesRegex(ValueError, "missing coverage"):
            _extras(3, c)

    def test_plain(self):
        t = """theorem block0 (E : Env) (good : E.Safe) (det : CodeDet E.code) (s₀ : State)
    (base : BitVec 64) (hOk : Block0Ok E s₀ base)
    (align : Nat → Nat)
    (placed : ∀ i < 7, row i) :
    RecordedContract plan E P pc next A B := by"""
        out = _edge(0, "block0", t, "", "CtExample", 7)
        self.assertIn("ctx.rows i", out)
        self.assertIn("block0 E good det s₀ base hOk widthCtExample", out)
        with self.assertRaisesRegex(ValueError, "unexpected edge shape"):
            _edge(0, "block0", t, "", "CtExample", 8)
