/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0KernelEnv
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsZero
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsZeroCT1
public import CertiFFI.Card.Walk.Subs

/-!
# `CTKernel.CT0ScIsZero`: Class-1 straight-line leaf CT0 instantiation for `ct_sc_is_zero` (D2991 Step 1)

Concrete instantiation of `CT0KernelEnv` and `KitTwoRunStep.regShape_decodeExecute_spair` on
the real 8-word `ct_sc_is_zero` listing (`CtScIsZero.listing`):
- Words 0–1 (`ldp x8, x9, [x0, #0]`; `ldp x10, x11, [x0, #16]`): public pointer `x0`, secret limbs
  loaded into secret scratch registers `x8..x11`.
- Words 2–4 (`orr x8, x9, x8`; `orr x9, x10, x11`; `orr x8, x8, x9`): pure ALU into secret `x8..x9`.
- Word 5 (`subs xzr, x8, #0`): pure flag-setting ALU (`NZCV` outside `kernelPub`), discharged
  concretely via `KitTwoRunStep.regShape_decodeExecute_spair` + `SvebM1b.btiCases_shape`.
- Word 6 (`csinc w0, wzr, wzr, ne`): conditional select into `x0` (dropping `x0` from `kernelPub`).
- Word 7 (`ret x30`): public return address `x30`.
-/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZero
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.AddSubImm
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.KitTwoRunStep
open CertiFFI.Card.Rules.Release.TwoRun (CT0ClaimV)
open CertiFFI.Card.Walk.CT1Lift (CT1KernelCert)
open CertiFFI.Card.Walk.CT0Step (CT0FnCert)
open CertiFFI.Card.Walk
open KitL1
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6 (WordCore EndCore ObsKeep)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6 (pubBound)
open CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0KernelEnv
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
set_option autoImplicit false

attribute [local instance] SveV1Closed.missingSysValid SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen

local notation "I₀" => (IsaWitness.Forms.Export.instance
  (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

/-! ## 1. Concrete monotone secret-GPR schedule for `ct_sc_is_zero` (8 words) -/

/-- Secret GPRs before word `k` of `ct_sc_is_zero`: `x8..x11` always, plus `x0` after word 6
(`csinc w0, wzr, wzr, ne`). Public registers include `x0` (for words 0..6), `x30` (`LR`),
`SP_EL0`, and all `cyclePubP` system registers. -/
def scIsZeroSecGpr (k i : Nat) : Bool :=
  (8 ≤ i && i ≤ 11) || (7 ≤ k && i == 0)

theorem scIsZeroSecGpr_mono :
    ∀ k < 8, ∀ i, scIsZeroSecGpr k i = true → scIsZeroSecGpr (k + 1) i = true := by
  intro k hk i h
  simp only [scIsZeroSecGpr, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨by omega, h2⟩

theorem scIsZero_count : CtScIsZero.count = 8 := rfl

/-! ## 2. Concrete `regShape_decodeExecute_spair` discharge on word 5 (`subs xzr, x8, #0`) -/

/-- Decoded fields for word 5 of `ct_sc_is_zero` (`0xf100011f#32` = `subs xzr, x8, #0`). -/
def word5Fields : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields := ⟨1, 31, 8, 0, 0⟩

theorem word5_encode : Subs.data.encode word5Fields = CtScIsZero.words 5 := by
  decide +kernel

theorem word5_fp_disjoint_pub :
    ∀ l ∈ kernelPub (scIsZeroSecGpr 6),
      l = Loc.bInt .SEE ∨
      (l ∈ kernelPub (scIsZeroSecGpr 5) ∧
        (Loc.bInt .SEE :: IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint true word5Fields).all
          (fun w => !w.overlaps l) = true) := by
  intro l hl
  by_cases hsee : l = Loc.bInt .SEE
  · exact Or.inl hsee
  · refine Or.inr ⟨kernelPub_mono (scIsZeroSecGpr_mono 5 (by omega)) l hl, ?_⟩
    have hmem : l ∈ pubBound := kernelPub_bound (scIsZeroSecGpr 6) l hl
    have hall : pubBound.all (fun x =>
        (x == Loc.bInt .SEE) ||
        ((Loc.bInt .SEE :: IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint true word5Fields).all
          (fun w => !w.overlaps x))) = true := by
      decide +kernel
    have h := List.all_eq_true.mp hall l hmem
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    exact h.resolve_left hsee

/-- Concrete `SPairM eraseValue` for word 5 (`subs xzr, x8, #0`) of `ct_sc_is_zero`,
discharged via `KitTwoRunStep.regShape_decodeExecute_spair` + `SvebM1b.btiCases_shape`. -/
theorem word5_decodeExecute_spair
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (sec : Nat → Prop) (r0 : Regs) (DExtra EExtra : State → Prop)
    (hready : ∀ s, (kernelDLab (scIsZeroSecGpr 5) sec (CtScIsZero.words 5) r0 DExtra).sinv s →
      UserReady Subs.form s)
    (hhalt : ∀ s, (kernelDLab (scIsZeroSecGpr 5) sec (CtScIsZero.words 5) r0 DExtra).sinv s →
      haltedAt s.regs = false)
    (hbti : ∀ s, (kernelDLab (scIsZeroSecGpr 5) sec (CtScIsZero.words 5) r0 DExtra).sinv s →
      btiFault (skipState [3927] { s with regs := Register.SEE.set Subs.form.seeIndex s.regs }) = false)
    (hfr : (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint true word5Fields).Frames
      (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult true true word5Fields))
    (hsinv : ∀ s, (kernelDLab (scIsZeroSecGpr 5) sec (CtScIsZero.words 5) r0 DExtra).sinv s →
      (kernelELab (scIsZeroSecGpr 6) sec EExtra).sinv
        { skipState [3921, 3922, 3923] (skipState [3927] { s with regs := Register.SEE.set Subs.form.seeIndex s.regs }) with
          regs := IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult true true word5Fields
            (Register.SEE.set Subs.form.seeIndex s.regs) }) :
    SPairM eraseValue
      (kernelDLab (scIsZeroSecGpr 5) sec (CtScIsZero.words 5) r0 DExtra)
      (kernelDLab (scIsZeroSecGpr 5) sec (CtScIsZero.words 5) r0 DExtra)
      (kernelELab (scIsZeroSecGpr 6) sec EExtra)
      Eq
      (__DecodeExecute (real := Rat) .__A64 (CtScIsZero.words 5) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (CtScIsZero.words 5)) := by
  rw [← word5_encode]
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid Subs.form Subs.data rfl
  refine regShape_decodeExecute_spair (sites := [3921, 3922, 3923]) hv word5Fields
    (btiCases_shape _ _ _ word5Fields _ _ _ (addSubImm_prog true true word5Fields) Rat)
    hfr
    (kernelPub_pc (scIsZeroSecGpr 5))
    (fun s hs => hready s (word5_encode ▸ hs))
    (fun s hs => hhalt s (word5_encode ▸ hs))
    (fun s hs => hbti s (word5_encode ▸ hs))
    (fun _ h => h)
    (fun l hl => by
      rcases word5_fp_disjoint_pub l hl with rfl | hdisj
      · refine Or.inr (fun s s' _ => ?_)
        have hfp : ∀ w ∈ IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint true word5Fields,
            w.overlaps (Loc.bInt .SEE) = false := by decide +kernel
        have ha := agree_of_frames hfr (Register.SEE.set Subs.form.seeIndex s.regs) hfp
        have hb := agree_of_frames hfr (Register.SEE.set Subs.form.seeIndex s'.regs) hfp
        have hsee_eq : Agree [Loc.bInt .SEE]
            (Register.SEE.set Subs.form.seeIndex s.regs)
            (Register.SEE.set Subs.form.seeIndex s'.regs) := by
          intro l' hl'
          simp only [List.mem_singleton] at hl'
          rw [hl']
          simp [Loc.copy, Register.SEE]
        exact IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans
          (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans
            (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts.agree_symm ha) hsee_eq) hb
      · exact Or.inl hdisj)
    (fun _ _ => trivial)
    (fun s hs => hsinv s (word5_encode ▸ hs))

/-! ## 3. Full 8-word `CT0FnCert [CtScIsZero.listing]` assembly via `CT0KernelEnv` -/

/-- Concrete `CT0FnCert [CtScIsZero.listing]` for `ct_sc_is_zero` (Class-1 straight-line leaf,
8 words), pairing `CtScIsZero.ct1_spec` with `CT0ClaimV` over `scIsZeroSecGpr`. -/
def ctScIsZero_ct0Cert
    (sec : Nat → Prop) (r0 : Regs)
    (LInv DExtra EExtra : Nat → State → Prop)
    (hdec : ∀ k, k < 8 →
      SPairM eraseValue
        (kernelDLab (scIsZeroSecGpr k) sec (CtScIsZero.listing.words k) r0 (DExtra k))
        (kernelDLab (scIsZeroSecGpr k) sec (CtScIsZero.listing.words k) r0 (DExtra k))
        (kernelELab (scIsZeroSecGpr (k + 1)) sec (EExtra k))
        Eq
        (__DecodeExecute (real := Rat) .__A64 (CtScIsZero.listing.words k) : SailM Unit)
        (__DecodeExecute (real := Rat) .__A64 (CtScIsZero.listing.words k)))
    (hok : ∀ k, k < 8 → ∀ s,
      (kernelDLab (scIsZeroSecGpr k) sec (CtScIsZero.listing.words k) r0 (DExtra k)).sinv s →
      ∃ t', (__DecodeExecute (real := Rat) .__A64 (CtScIsZero.listing.words k) : SailM Unit) s = .ok () t')
    (hsee : ∀ k, k < 8 → ∀ s s',
      SLow (kernelLLab (scIsZeroSecGpr k) sec (LInv k)) s s' →
      SLow (kernelDLab (scIsZeroSecGpr k) sec (CtScIsZero.listing.words k) r0 (DExtra k))
        (seeReset s) (seeReset s') ∧
        FetchReady (fun p => ¬ sec p) (seeReset s) ∧
        FetchReady (fun p => ¬ sec p) (seeReset s'))
    (hup : ∀ k, k < 8 → ∀ s u, LInv k s → UserCycle Rat fullInventory s u → LInv (k + 1) u)
    (hprog : ∀ k, k < 8 → ∀ s, LInv k s → ∃ u, UserCycle Rat fullInventory s u)
    (hobs : ∀ k, k < 8 → ∀ s u, DExtra k s → ObsKeep s u → WordCore (CtScIsZero.listing.words k) u → DExtra k u) :
    CT0FnCert [CtScIsZero.listing]
      (kernelLLab (scIsZeroSecGpr 0) sec (LInv 0))
      (kernelLLab (scIsZeroSecGpr 8) sec (LInv 8)) :=
  ct0FnCert_of_kernelWords CtScIsZero.ct1_spec 8 scIsZeroSecGpr sec r0 LInv DExtra EExtra
    scIsZeroSecGpr_mono hdec hok hsee hup hprog hobs

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZero
end
