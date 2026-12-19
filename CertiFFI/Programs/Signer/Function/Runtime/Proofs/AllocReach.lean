/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.PremiseM2

public section
namespace CertiFFI.Programs.Signer.Runtime
open IsaWitness.Std.UserView.Abi
open CertiFFI.Card.Rules.Std.Cycle.Call
open SignerFacts
set_option autoImplicit false

set_option maxRecDepth 4096 in
/-- The word list used by CodeAt matches every byte of the released card. -/
theorem lessThanBit_call_bytes :
    lessThanBit.card.len = 4 * lessThanBitWords.length ∧
    lessThanBit.card.code = (List.range lessThanBit.card.len).map (fun i =>
      (BitVec.ofNat 32 (lessThanBitWords.getD (i / 4) 0)).extractLsb' (8 * (i % 4)) 8) := by
  decide +kernel

private theorem no_bl :
    lessThanBitWords.length = 35 ∧
    (lessThanBitWords.all fun n =>
      (BitVec.ofNat 32 n).extractLsb' 26 6 != 0b100101#6) = true := by decide +kernel

/-- At each instruction of the pinned comparison, the generic BL rule
has no target. This says nothing about calls in the enclosing function. -/
theorem lessThanBit_no_bl {v : CallViewW} {base : VA} {i : Nat}
    (code : CodeAt v base lessThanBitWords)
    (pc : v.pc = base + BitVec.ofNat 64 (4 * i)) (hi : i < 35) :
    blTarget v.toCallView = none := by
  have lt : i < lessThanBitWords.length := no_bl.1.symm ▸ hi
  have read := code i _ (List.getElem?_eq_getElem lt)
  rw [← pc] at read
  have test := List.all_eq_true.mp no_bl.2 _ (List.getElem_mem lt)
  have ne := bne_iff_ne.mp test
  unfold blTarget
  rw [read]
  exact ite_eq_right ne

/-- A contracted allocation, free or other BL cannot be substituted at
these PCs. Any step with calls here is an ordinary step and conversely. -/
theorem lessThanBit_step_iff {St : Type} {step : St → St → Prop} {proj : St → CallViewW}
    {term : St → Prop} {calls : List (VA × Σ σ : Type, CallContractW σ)}
    {s t : St} {base : VA} {i : Nat} (code : CodeAt (proj s) base lessThanBitWords)
    (pc : (proj s).pc = base + BitVec.ofNat 64 (4 * i)) (hi : i < 35) :
    StepWithCallsW step proj term calls s t ↔ step s t := by
  have no : ∀ u, ¬ BlStepW proj calls s u := by
    rintro u ⟨target, _, h, _⟩
    rw [lessThanBit_no_bl code pc hi] at h
    cases h
  constructor
  · rintro (⟨h, _⟩ | ⟨u, _, bl, _⟩)
    · exact h
    · exact False.elim (no u bl)
  · exact fun h => .inl ⟨h, no t⟩

end CertiFFI.Programs.Signer.Runtime
