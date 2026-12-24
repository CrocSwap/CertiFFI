# SPDX-License-Identifier: Apache-2.0
"""Place an exact leaf execution between the reached BL and caller continuation."""
from .function_entry import _camel_name, require


def leaf_walk(leaf, i, parent):
    child = _camel_name(leaf.spec.symbol)
    end, = leaf.returns
    require(not leaf.calls and not leaf.depth, "expected direct leaf")
    return f"""  have clear : Live.Clear lr := by
    unfold lr
    rw [self]
    exact Live.clearAt (Shared.base Gen.{parent}.listing + Gen.{parent}.listing.entry
      + BitVec.ofNat 64 {4*i} + BitVec.ofNat 64 4) (by decide +kernel)
  have rows : {child}.Placed plan := ctx.common.symm ▸ {child}.placedIndexed ctx.placed
  have placed : ∀ j < {end}, omitPC plan (Live.loc {end}) (Live.loc j) =
      some (Gen.{child}.operands j,Indexed.width{child} j) := by
    intro j hj
    have ne : Live.loc j ≠ Live.loc {end} :=
      (by by_distance : ∀ x : Fin {end}, Live.loc x.val ≠ Live.loc {end}) ⟨j,hj⟩
    exact (omitPC_away plan ne).trans (rows j (Nat.lt_trans hj (by decide)))
  obtain ⟨b,run,cur,⟨_,link⟩,log⟩ := {child}.leafExact
    (Shared.base Gen.{child}.listing) im.good im.det (Live.code ctx.code) placed s atS ready
  have one : RecordedContract (omitPC plan (Live.loc {end})) E P (Live.loc 0) (Live.loc {end})
      (fun x => x = s) (fun x => x = b) := by
    rintro _ _ rfl
    exact ⟨{end},b,run,cur,rfl,log⟩
  let v := linked (pcAt base {i}) t
"""


def leaf_finish(leaf):
    end, = leaf.returns
    return f"""  refine RecordedContract.snapshotLeaf k im.good im.det (rows {end} (by decide))
    (Live.lookup ctx.code {end} (by decide)) cont low
    (clear.here 0 (by decide)) (clear.here {end} (by decide)) snap one
    (by rintro _ rfl; exact link) walk ?_"""
