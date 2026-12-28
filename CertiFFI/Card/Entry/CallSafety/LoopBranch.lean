/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Layout
public import CertiFFI.Card.Entry.RecordedBranch

/-! Recorded edges for counted loops. The displacement is checked before
relocation. Both destinations must have code in the same placed listing,
even on iterations where the conditional jump falls through. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Loop
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry.CallSafety.Layout CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {plan : AccessPlan} {E : Env} {P : VA → Prop} {base : VA}
  {text : Listing.Text} {width : Nat → Nat} {s u : State} {t : StateSnap}

def edgeOK (text : Listing.Text) (i target : Nat) (imm : BitVec 19) :=
  decide (i+1 < text.count ∧ target < text.count ∧
    Table.destination (BitVec.ofNat 64 (4 * i)) imm = BitVec.ofNat 64 (4 * target)) &&
    wordContinuesOk (text.words i) &&
    decide ((text.words i).extractLsb' 12 20 ≠ 0xD69F0#20)

private theorem branch {i target : Nat} {imm : BitVec 19}
    (placed : Placed plan E base text width) (good : E.Safe)
    (ok : edgeOK text i target imm = true) (take : Bool) :
    i < text.count ∧ wordContinuesOk (text.words i) = true ∧
    (text.words i).extractLsb' 12 20 ≠ 0xD69F0#20 ∧
    (Table.destination (pc base text i) imm).toNat < 2^55 ∧
    (if take then Table.destination (pc base text i) imm else pc base text i + 4#64) =
      pc base text (if take then target else i+1) ∧
    ∃ w, E.code (pc base text (if take then target else i+1)) w := by
  simp only [edgeOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨fall,jump,offset⟩,cont⟩,plain⟩ := ok
  have dest : Table.destination (pc base text i) imm = pc base text target :=
    bcond_taken_eq base text.entry i target imm offset
  refine ⟨by omega,cont,plain,?_,?_,placed.fetch (by split <;> assumption)⟩
  · rw [dest]
    have h := good.low _ _ (placed.code target jump)
    omega
  · cases take
    · change pc base text i + 4#64 = pc base text (i+1)
      unfold pc
      rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, ← BitVec.add_assoc]
    · exact dest

theorem latch (placed : Placed plan E base text width) (good : E.Safe) (det : CodeDet E.code)
    (i target : Nat) (x : Branch.BCond.Fields) (take : Bool)
    (op : text.op i = .condBranch x) (ok : edgeOK text i target x.imm19 = true)
    (start : At E (pc base text i) u) (snap : atSnap s t u)
    {fl : BitVec 4} (flags : t.fl = some fl) (test : condHolds x.cond fl = take) :
    ∃ v, Run E 1 u v ∧ At E (pc base text (if take then target else i+1)) v ∧
      atSnap s t v ∧ Recorded plan E P 1 u v := by
  obtain ⟨hi,cont,plain,low,dest,w,next⟩ := branch placed good ok take
  have cf := (placed.valid i hi).classified
  have enc := (placed.valid i hi).encoded
  rw [op] at cf enc
  change Branch.BCond.encode x = text.words i at enc
  change classifyForm (text.words i) = some Branch.BCond.form at cf
  rw [← enc] at cont plain cf
  have pre : atState s t.g t.sp (some fl) t.V u := by rw [← flags]; exact snap
  obtain ⟨mem,row⟩ := placed.instruction hi op
  unfold atSnap
  rw [flags]
  refine Recorded.bcond good det x mem next row (continues_of_ok cont) plain ?_ cf low ?_ start pre
  · unfold IsaWitness.Release.Export.CardNoRetry.NonRaiserWord
    rw [cf]
    decide +kernel
  · rw [test]
    exact dest

theorem guardStep (placed : Placed plan E base text width) (good : E.Safe) (det : CodeDet E.code)
    (i target : Nat) (x : Branch.CBZ.Fields) (take : Bool)
    (op : text.op i = .cbz x) (ok : edgeOK text i target x.imm19 = true)
    (start : At E (pc base text i) u) (snap : atSnap s t u)
    (test : cbzIsZero x.sf x.Rt t.g = take) :
    ∃ v, Run E 1 u v ∧ At E (pc base text (if take then target else i+1)) v ∧
      atSnap s {t with fl := none} v ∧ Recorded plan E P 1 u v := by
  obtain ⟨hi,cont,plain,low,dest,w,next⟩ := branch placed good ok take
  have cf := (placed.valid i hi).classified
  have enc := (placed.valid i hi).encoded
  rw [op] at cf enc
  change Branch.CBZ.encode x = text.words i at enc
  change classifyForm (text.words i) = some Branch.CBZ.form at cf
  rw [← enc] at cont plain cf
  obtain ⟨mem,row⟩ := placed.instruction hi op
  refine Recorded.cbz good det x mem next row (continues_of_ok cont) plain ?_ cf low ?_ start snap
  · unfold IsaWitness.Release.Export.CardNoRetry.NonRaiserWord
    rw [cf]
    decide +kernel
  · rw [test]
    exact dest

end CertiFFI.Card.Entry.CallSafety.Loop
end
