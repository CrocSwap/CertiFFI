/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmRun
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmCore
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0O3CO13b

/-! # `LessThanBit.CT0AsmLabels`: `ct0V_of_words`'s label premises at the card's labels

`hElab` (the decode end label's label is the next chain label's), `hDlow` (the public set only
shrinks: `secretGpr` grows with `k`), `hLinv`, `hDinv` (`aluLab`'s `NoBti` from `BTYPE = 0`) and
`hwalk` (`o13b_ltbS`). -/

@[expose] public section
open Sail ArmFull IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WAluX
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmWords CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmCore
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmLabels
set_option autoImplicit false

theorem ltbPub_succ_sub (k : Nat) : ∀ l ∈ ltbPub (k + 1), l ∈ ltbPub k := by
  intro l hl
  obtain ⟨hb, hk⟩ := List.mem_filter.mp hl
  refine List.mem_filter.mpr ⟨hb, ?_⟩
  cases l with
  | gpr i =>
    simp only [ltbKeep, secretGpr, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at hk ⊢
    omega
  | _ => rfl

/-- **`hDlow`**: from the decode label to the next chain label. -/
theorem ltbD_low {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
    {real : Type} [SailReal real]
    (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs) (g : BitVec 64) (k : Nat)
    (s s' : State) (h : Low (ltbD base pa pb sec r0 k).lab s s') :
    Low (CT0AsmRun.ltbL I hI (real := real) base pa pb sec r0 g (k + 1)).lab s s' :=
  ⟨fun l hl => h.regs l (ltbPub_succ_sub k l hl), h.choice, h.occ, h.mem, trivial, trivial⟩

/-- **`hDinv`**: `aluLab`'s `NoBti` from `BTYPE = 0`. -/
theorem ltbD_inv (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs) (k : Nat) (r : Regs)
    (hb : r.PSTATE.BTYPE = 0#2) : (ltbD base pa pb sec r0 k).lab.inv r := by
  intro s hs
  subst hs
  simp [btiFault, hb]

/-- **`hwalk`** at the decode labels. -/
theorem ltbD_walk (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs) (k : Nat)
    (s s' : State) (h : SLow (ltbD base pa pb sec r0 k) s s') :
    IsaWitness.ModelIface.Step.TwoRun.WalkCongr.WalkRegsEqHDE s.regs s'.regs :=
  o13b_ltbS base pa pb sec r0 (k := k)
    ⟨h.1, ⟨(kindI_ix base pa pb sec r0 h.2.1.1.1).1, h.2.1.1.2⟩,
      ⟨(kindI_ix base pa pb sec r0 h.2.2.1.1).1, h.2.2.1.2⟩⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmLabels
