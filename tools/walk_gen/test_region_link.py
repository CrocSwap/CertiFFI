# SPDX-License-Identifier: Apache-2.0
"""Exercise the source boundary independently of any real signer module."""
from .program import program
from types import SimpleNamespace
import unittest

from .emit_block import BasicBlock
from .region_link import emit_region_link

OWNER = program().function + ".CTKernel.Test"
SAMPLE = f"""namespace {OWNER}
open Gen.CtExampleBlocks
theorem contract (h : Requirements E base c) :
    Contract E (pcAt base 0) (pcAt base 7) A B := by
  refine Gen.CtExampleRegion.region_contract E base ?_ ?_ ?_ ?_
  · exact establish (block0 E (nested h)) head
  · exact establish (block1_taken E k) back
  · exact establish (block1_fall E k) last
  · exact establish (block2 E k) tail
end {OWNER}
end
"""


def link(src):
    plan = SimpleNamespace(spec=SimpleNamespace(symbol="ct_example"), returns=(7,),
                           blocks=(BasicBlock(0, 0, 2, "fall"), BasicBlock(1, 2, 6, "condBranch", 2),
                                   BasicBlock(2, 6, 7, "fall")))
    return emit_region_link(plan, src, OWNER, OWNER + ".Windows", {0, 1})


class RegionLinkTests(unittest.TestCase):
    def test_preserve_edges(self):
        t = link(SAMPLE)
        self.assertIn("RecordedRegion.region_contract", t)
        self.assertIn("block0 E (nested h) widthCtExample placed positive", t)
        self.assertIn("placed : ∀ i < 7", t)
        self.assertIn("win.cover0", t)
        self.assertEqual(t.count("win.cover1"), 2)
        self.assertNotIn("win.cover2", t)
        self.assertEqual(t.count("RecordedContract.establish"), 4)

    def test_missing_arm(self):
        with self.assertRaisesRegex(ValueError, "inventory"):
            link(SAMPLE.replace("block1_fall", "block1_taken"))

    def test_wrong_namespace(self):
        with self.assertRaisesRegex(ValueError, "namespace"):
            link(SAMPLE.replace(OWNER, "Other"))

    def test_extra_input(self):
        with self.assertRaisesRegex(ValueError, "additional declarations"):
            link(SAMPLE + "\n#check Nat")

    def test_return(self):
        from .region_link import _return_link
        src = f"""namespace {OWNER}
theorem returns (im : Image E base) (hr : Requirements E base c)
    (resume : E.code c.init.g[30] w) (low : c.init.g[30].toNat < 2 ^ 55) :
    Contract E start next A B := by
  refine Contract.seq (contract im hr) (returnThroughLR im.good im.det word resume low lr forget)
end {OWNER}
end
"""
        t = _return_link(src, OWNER, "CtExample", 7)
        self.assertIn("recorded_contract im hr win", t)
        self.assertIn("RecordedContract.returnThroughLR im.good im.det (placed 7 (by decide))", t)
        with self.assertRaisesRegex(ValueError, "snapshot return"):
            _return_link(src.replace("returnThroughLR", "other"), OWNER, "CtExample", 7)

    def test_placed(self):
        from .region_link import emit_placed_region
        p = SimpleNamespace(spec=SimpleNamespace(symbol="ct_example"))
        t = emit_placed_region(p, OWNER, deck="IndexedTestDeck")
        self.assertIn("Standalone.IndexedTestDeck", t)
        self.assertIn("RecordedContract (access ctx)", t)
        self.assertIn("recorded_returns im hr resume low win (placedCtExample hc) positiveCtExample", t)
        self.assertNotIn("TestDeck.access", t)
        with self.assertRaisesRegex(ValueError, "invalid region placement"):
            emit_placed_region(p, OWNER, deck="Indexed.TestDeck")

    def test_placed_caller(self):
        from .region_link import emit_placed_region
        p = SimpleNamespace(spec=SimpleNamespace(symbol="ct_example", frame=48), depth=80,
                            calls=((2, "ct_child"),), returns=(7,))
        t = emit_placed_region(p, OWNER, deck="IndexedTestDeck", child="ct_child")
        self.assertIn("StoreCoverage E P c.s₀", t)
        self.assertIn("Ready E P a parent", t)
        self.assertIn("snap : atSnap c.s₀ c.init parent", t)
        self.assertIn("stack c.init - 32#64) 32", t)
        self.assertIn("placedCtChild hc", t)
        with self.assertRaisesRegex(ValueError, "one child"):
            emit_placed_region(p, OWNER, deck="IndexedTestDeck", child="ct_other")
