# SPDX-License-Identifier: Apache-2.0
from types import SimpleNamespace
import unittest

from .record_sites import emit_sites
from .loop_bindings import Site


SOURCE = """@[expose] public noncomputable section
namespace Example

namespace Child
end Child
structure Bodies (E : Env) (base : BitVec 64) (c : Call) : Prop where
  leaf : ∀ b v, Args c b v → Contract E start finish A B

variable {E : Env} {base : BitVec 64} {c : Call}
theorem through {pc start finish : BitVec 64}
    (bl : Link E pc start imm)
    (target : E.code start w) (low : start.toNat < 2^55) :
    Contract E pc next A B := by
  apply Walk.OpStep.call good det bl target low
  exact Contract.seq body (returnThroughLR (P := Q) good det ret resume small lr forget)

theorem composed (bodies : Bodies E base c) : Sites E base c := by
  constructor
  · intro value v h
    obtain ⟨imm,bl⟩ := l.leaf
    have args := h.link (pcAt base 7)
    have body := bodies.leaf value _ args
    rw [show Gen.CtCallee.words 23 = Branch.RET.encode fields by decide +kernel] at ret
    refine through im.good im.det bl l.leafEntry l.leafLow ret resume low body ?_ ?_
    · exact resultProjection
    · exact forgetFlags
end Example
end
"""


class SiteTests(unittest.TestCase):
    def render(self, source=SOURCE, calls=((7, "ct_callee"),), returns=(23,)):
        p = SimpleNamespace(spec=SimpleNamespace(symbol="ct_example"), calls=calls)
        sites = tuple(Site(i, c, i+1, None) for i, c in calls)
        return emit_sites(p, {"Example.Bodies": source}, {"ct_callee": SimpleNamespace(returns=returns)}, sites)

    def test_body_link(self):
        out = self.render()
        self.assertIn("RecordedContract.snapshotCall good det site callRow plain", out)
        self.assertIn("RecordedContract.returnThroughLR (A := Q) good det retRow", out)
        self.assertIn("scope.rows 7", out)
        self.assertIn("code.bl Standalone.CtExample.bl_7", out)
        self.assertIn("23 < Gen.CtCallee.listing.count", out)
        self.assertIn("RecordedBodies (Indexed.access route) E P base c", out)
        self.assertIn("exact resultProjection", out)
        self.assertIn("exact forgetFlags", out)

    def test_reject_mismatches(self):
        for args in (dict(calls=()), dict(calls=((7, "ct_else"),)), dict(returns=(22,)),
                     dict(returns=(23, 24)), dict(calls=((7, "ct_callee"),)*2),
                     dict(source=SOURCE.replace("l.leafEntry", "l.otherEntry")),
                     dict(source=SOURCE.replace("Gen.CtCallee", "Gen.CtOther")),
                     dict(source=SOURCE.replace("returnThroughLR", "other"))):
            with self.subTest(args=args), self.assertRaises(ValueError):
                self.render(**args)
