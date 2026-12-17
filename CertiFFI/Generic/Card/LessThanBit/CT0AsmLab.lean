/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.CT0WRet
public import CertiFFI.Generic.Card.LessThanBit.CT0WLdpT
public import IsaWitness.Release.TwoRun.SPairInv

/-! # `LessThanBit.CT0AsmLab`: the chain's per-word labels (D2122 T6 assembly)

The labels `ct0V_chain_RE` runs word `k`'s cycle through, all at `ltbS k`'s public set:
* `ltbSA k`: the decode label, one for every word kind: `ltbIX k` with `LdpX` at the four LDP
  words and `BrbeOffR` at word 34 (`ltbSA_iffX`/`L`/`R`: the kind's own O9b label).
* `ltbFA k`: the fetch label (`nuPF`): `ltbSA k` with the invariant `PSTATE.BTYPE = 0`, which the
  cycle's bookkeeping writes keep and which implies `NoBti` (`ltbFA_le`).
* `ltbL0 k`: the cycle's start label, `ltbFA k` with `FetchReady`.
* `ltbEnd k`: the end label at `ltbLab (k + 1)`'s public set: `Debug.Off`, `UserCtx` and
  `CycleEpilogueReady`, which the cycle end keeps; the next boundary label comes from the
  single-run step. `ltbSA_le_end` (the public set only shrinks: `secretGpr` is monotone in `k`).
No model reasoning. -/

@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.Forms IsaWitness.Std.UserView CertiFFI.Generic.Card.LessThanBit.CT0WAluX
namespace CertiFFI.Generic.Card.LessThanBit.CT0AsmLab
set_option autoImplicit false

/-- The non-secure cycle facts (`SCR_EL3.NS`, EL3, no RME), carried beside the card's labels
(route A: `LtbCoreM` in `CT0Card` lacks them). -/
abbrev NSC (s : State) : Prop := NonSecureCycle s.regs

variable (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs)

/-- The LDP words' fields. -/
def ldpX : Nat → Option Impl.Forms.LoadStore.LdpOffset.Fields
  | 0 => some CT0WLdpT.x0w
  | 1 => some CT0WLdpT.x1w
  | 12 => some CT0WLdpT.x12w
  | 15 => some CT0WLdpT.x15w
  | _ => none

/-- The decode label's `I` part, every word kind. -/
def ltbIA (k : Nat) (s : State) : Prop :=
  ltbIX base pa pb sec r0 k s ∧ (∀ x, ldpX k = some x → CT0WLdpT.LdpX sec x s) ∧
    (k = 34 → IsaWitness.ModelIface.Arch.BranchProfOff.BrbeOffR s.regs) ∧ NSC s

/-- Word `k`'s decode label. -/
noncomputable def ltbSA (k : Nat) : SLab where
  lab := (ltbS base pa pb sec r0 k).lab
  sinv := fun s => ltbIA base pa pb sec r0 k s ∧
    (s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ Register.SEE.get s.regs = -1)

/-- Word `k`'s fetch label: `BTYPE = 0` as the invariant. -/
noncomputable def ltbFA (k : Nat) : SLab where
  lab := { (ltbS base pa pb sec r0 k).lab with inv := fun r => r.PSTATE.BTYPE = 0#2 }
  sinv := (ltbSA base pa pb sec r0 k).sinv

/-- Word `k`'s cycle start label. -/
noncomputable def ltbL0 (k : Nat) : SLab where
  lab := (ltbFA base pa pb sec r0 k).lab
  sinv := fun s => (ltbSA base pa pb sec r0 k).sinv s ∧ FetchReady (fun p => ¬ sec p) s

/-- Word `k`'s end label. -/
noncomputable def ltbEnd (k : Nat) : SLab where
  lab := (ltbLab base pa pb sec r0 (k + 1)).lab
  sinv := fun s => Debug.Off s ∧ Debug.UserCtx s ∧ StepInt.CycleEpilogueReady s

variable {base pa pb sec r0}

/-- The public set only shrinks. -/
theorem ltbPub_succ {k : Nat} {l : Loc} (h : l ∈ ltbPub (k + 1)) : l ∈ ltbPub k := by
  obtain ⟨hm, hk⟩ := List.mem_filter.mp h
  refine List.mem_filter.mpr ⟨hm, ?_⟩
  cases l with
  | gpr i =>
    simp only [ltbKeep, secretGpr, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at hk ⊢
    omega
  | _ => rfl

/-- `BTYPE = 0` gives `NoBti`. -/
theorem noBti_of_btype {r : Regs} (h : r.PSTATE.BTYPE = 0#2) : IsaWitness.Forms.TwoRun.NoBti r := by
  intro s hs
  subst hs
  simp [btiFault, h]

theorem ltbFA_le (k : Nat) : (ltbFA base pa pb sec r0 k).Le (ltbSA base pa pb sec r0 k) :=
  fun _ _ h => ⟨⟨h.1.regs, h.1.choice, h.1.occ, h.1.mem, noBti_of_btype h.1.inv,
    noBti_of_btype h.1.inv'⟩, h.2.1, h.2.2⟩

theorem ltbL0_le (k : Nat) : (ltbL0 base pa pb sec r0 k).Le (ltbFA base pa pb sec r0 k) :=
  fun _ _ h => ⟨h.1, h.2.1.1, h.2.2.1⟩

/-- The decode label is at least the end label, given the end facts from `LtbCoreM`. -/
theorem ltbSA_le_end
    (hready : ∀ s, LtbCoreM base pa pb sec r0 s → NSC s → StepInt.CycleEpilogueReady s)
    (k : Nat) : (ltbSA base pa pb sec r0 k).Le (ltbEnd base pa pb sec r0 k) := by
  have hs : ∀ s, (ltbSA base pa pb sec r0 k).sinv s → (ltbEnd base pa pb sec r0 k).sinv s :=
    fun s h => ⟨h.1.1.1.1.2.2.2.2.1, h.1.1.1.1.2.2.2.2.2.1, hready s h.1.1.1.1 h.1.2.2.2⟩
  exact fun s s' h => ⟨⟨fun l hl => h.1.regs l (ltbPub_succ hl), h.1.choice, h.1.occ, h.1.mem,
    trivial, trivial⟩, hs s h.2.1, hs s' h.2.2⟩

/-- The O9b end label with `NSC` is at least the end label. -/
theorem ltbES_le_end
    (hready : ∀ s, LtbCoreM base pa pb sec r0 s → NSC s → StepInt.CycleEpilogueReady s)
    (k : Nat) : (slabWithP (ltbES base pa pb sec r0 k) NSC).Le (ltbEnd base pa pb sec r0 k) :=
  fun _ _ h => ⟨h.1, ⟨h.2.1.1.2.2.2.2.1, h.2.1.1.2.2.2.2.2.1, hready _ h.2.1.1 h.2.1.2⟩,
    ⟨h.2.2.1.2.2.2.2.1, h.2.2.1.2.2.2.2.2.1, hready _ h.2.2.1 h.2.2.2⟩⟩

end CertiFFI.Generic.Card.LessThanBit.CT0AsmLab
