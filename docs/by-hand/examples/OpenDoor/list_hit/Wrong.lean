import OpenDoor.list_hit.Goal
import CertiFFI.Card.Entry.CallSafety.ListMemory
noncomputable section
namespace OpenDoor.list_hit
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open Linked Versions

def first : Item := (#v[64#64],#v[7#64],#v[4#32],#v[0#32],())
def last : Item := (#v[0#64],#v[7#64],#v[5#32],#v[0#32],())
def every (k : Ptr) (ns : List Item) := ns.map fun x => if key x = k then bump x else x
def firstOnly (k : Ptr) (ns : List Item) := output (ns.findIdx fun x => key x == k) ns

theorem modelsDiffer : firstOnly 7 [first,last] ≠ every 7 [first,last] := by
  intro eq
  have bad := congrArg (fun xs : List Item => (xs.map count)[1]?.getD 0) eq
  have ne : ((firstOnly 7 [first,last]).map count)[1]?.getD 0 ≠
      ((every 7 [first,last]).map count)[1]?.getD 0 := by decide +kernel
  exact ne bad

theorem noSelf {n : Node} {V : Bytes} {a : Ptr} (live : a ≠ 0) (self : n.next V a = a)
    (ps : List Ptr) (xs : List n.Val) : ¬ListAt V n a ps xs := by
  intro h
  have pos : 0 < xs.length := List.length_pos_iff.mpr (fun e => live (h.zero.mpr e))
  have e := (h.get pos).2
  rw [h.head,self] at e
  exact h.distinct (i := 0) (j := 1) (by decide) pos (h.head.trans e)

-- Two positions in a segment may denote the very same cell.
abbrev aliasBlock : Block := ⟨.reg 0,16,8,[⟨0,8,1,[]⟩,⟨8,1,1,[]⟩],.update,false,false⟩
abbrev aliasNode : Node := ⟨aliasBlock,0,0⟩
def old : aliasNode.Val := (#v[16#64],#v[0#8],())
def changed : aliasNode.Val := (#v[16#64],#v[1#8],())
def before : Bytes := fun a => some (if a = 16 then 16#8 else 0#8)
def after : Bytes := patch before 24 1 (fun j => (1#8).extractLsb' (8*j) 8)

theorem loopCell : Cell before aliasNode 16 old ∧ aliasNode.next before 16 = 16 := by
  have link : wordView before (16#64 + BitVec.ofNat 64 0) 8 16#64 := by
    have check : ∀ i : Fin 8, before (16#64 + BitVec.ofNat 64 0 + BitVec.ofNat 64 i.val) =
      some ((16#64).extractLsb' (8 * i.val) 8) := by decide +kernel
    exact fun i hi => check ⟨i,hi⟩
  refine ⟨⟨by decide,by decide,by decide,by decide,?_,valid_free _ (by decide) _⟩,number_of_view link⟩
  refine ⟨fun i hi => ?_,fun i hi => ?_,trivial⟩
  · obtain rfl := Nat.lt_one_iff.mp hi
    exact link
  · obtain rfl := Nat.lt_one_iff.mp hi
    intro j hj
    obtain rfl := Nat.lt_one_iff.mp hj
    rfl

theorem aliasFails :
    Piece before aliasNode 16 16 [16,16] [old,old] ∧
    Effect before after 24 1 ∧ Cell after aliasNode 16 changed ∧
    ¬ Piece after aliasNode 16 16 [16,16] [changed,old] := by
  have c := loopCell.1
  have eff : Effect before after 24 1 := Effect.ofWord before 24 1 1#8
  have up : Updated 8 1 1#8 aliasBlock.parts old changed := by
    apply Updated.miss (by decide)
    apply Updated.field
    trivial
  have now := c.store (by decide) (o := 8) (w := 1) (by decide) up (valid_free _ (by decide) _)
    (U := after) eff (wordView.ofPatch before 24 1 1#8 (by decide))
  refine ⟨.cons c ?_,eff,now,?_⟩
  · rw [loopCell.2]
    apply Piece.cons c
    rw [loopCell.2]
    exact .nil
  · intro h
    have same := (h.get (i := 1) (by decide)).1.holds.2.1 0 (by decide) 0 (by decide)
    have bad : (some 1#8) = some 0#8 := same
    exact absurd bad (by decide)
end OpenDoor.list_hit
end

