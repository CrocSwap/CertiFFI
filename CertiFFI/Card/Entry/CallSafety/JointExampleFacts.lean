/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
/-! A small fact for the example call of a joint claim, used by the files that `tools.open_door.example` writes. -/
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false

/-- What the check of the alignments looks at in a code: not its address. -/
def unplaced (f : Code) : Code := ⟨0, f.text, f.width⟩
/-- The same functions, one behind the other, at other addresses. -/
def SameCodes : List Code → List Code → Prop
  | [], [] => True
  | f :: fs, g :: gs => (f.text = g.text ∧ f.width = g.width) ∧ SameCodes fs gs
  | _, _ => False
/-- One function alone, at two addresses. Said once for every listing: asked about a long one, Lean would open it. -/
theorem sameCodes_one (p q : BitVec 64) (t : CertiFFI.Card.Walk.Listing.Text) (w : Nat → Nat) : SameCodes [⟨p, t, w⟩] [⟨q, t, w⟩] := ⟨⟨rfl, rfl⟩, trivial⟩
/-- For one function alone the alignments are those that its listing proves (`aligned`), if there is no array at any address, nothing in `coded`, and no access without alignment. -/
theorem alignedBoth_of_listing {p q : BitVec 64} {t : CertiFFI.Card.Walk.Listing.Text} {w : Nat → Nat} (h : Code.aligned ⟨q, t, w⟩ = true) :
    alignedBoth [] [] [] [] ⟨p, t, w⟩ [] = true := by
  have e : alignedBoth [] [] [] [] ⟨p, t, w⟩ [] = (Code.aligned ⟨p, t, w⟩ && true) := rfl
  rw [e, Bool.and_true]; exact h
private theorem unplaced_eq : ∀ {fs gs : List Code}, SameCodes fs gs → fs.map unplaced = gs.map unplaced
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | f :: fs, g :: gs, h => by rw [List.map_cons, List.map_cons, unplaced_eq h.2, unplaced, unplaced, h.1.1, h.1.2]
private theorem unplaced_all (P : Code → Bool) (h : ∀ f, P (unplaced f) = P f) (fs : List Code) : (fs.map unplaced).all P = fs.all P := by
  rw [List.all_map]; congr 1; funext f; exact h f

/-- The alignments that the listings state are right at every load address, if they are right at 0. For `aligned` in `CertifiedJoint`. Lean finds `same` by itself: only the addresses depend on `b`. -/
theorem Header.aligned_everywhere (H : Header) (zero : alignedBoth H.unalignedLoads H.unalignedStores H.coded H.arrays (H.code 0) (H.reaches 0) = true) (l : Load)
    (same : ∀ b, SameCodes (H.code b :: H.reaches b) (H.code 0 :: H.reaches 0) := by intro _; repeat' first | exact trivial | exact rfl | apply And.intro) :
    l.All fun b => alignedBoth H.unalignedLoads H.unalignedStores H.coded H.arrays (H.code b) (H.reaches b) = true := by
  have key (f : Code) (fs : List Code) : alignedBoth H.unalignedLoads H.unalignedStores H.coded H.arrays (unplaced f) (fs.map unplaced) = alignedBoth H.unalignedLoads H.unalignedStores H.coded H.arrays f fs := by
    have at_ (k : Nat) : (unplaced f :: fs.map unplaced)[k]? = ((f :: fs)[k]?).map unplaced := by rw [← List.map_cons, List.getElem?_map]
    have one (P : CertiFFI.Card.Walk.Listing.Op → Bool) (p : Nat × Nat) : statesOne P (unplaced f :: fs.map unplaced) p = statesOne P (f :: fs) p := by
      unfold statesOne; rw [at_]; cases (f :: fs)[p.1]? <;> rfl
    unfold alignedBoth alignedIn
    split
    · split
      · rw [unplaced_all _ fun _ => rfl]; rfl
      · rw [← List.map_cons, unplaced_all _ fun _ => rfl]
    · rw [funext (one unalignedLoad), funext (one unalignedStore), List.length_cons, List.length_map, ← List.length_cons (a := f)]
      congr 2; funext k; rw [at_]; cases (f :: fs)[k]? <;> rfl
  have all (b : BitVec 64) : alignedBoth H.unalignedLoads H.unalignedStores H.coded H.arrays (H.code b) (H.reaches b) = true := by
    have e := unplaced_eq (same b)
    simp only [List.map_cons, List.cons.injEq] at e
    rw [← key, e.1, e.2, key]; exact zero
  cases l
  · exact all 0
  · exact fun b _ _ => all b
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
