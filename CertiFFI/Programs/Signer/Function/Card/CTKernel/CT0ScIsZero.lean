/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0KernelEnv
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsZero
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsZeroCT1
public import CertiFFI.Card.Walk.Subs
public import CertiFFI.Card.Walk.Csel
public import CertiFFI.Card.Walk.Orr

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

open IsaWitness.Release.Export.KitL1 (addSubImm_prog logical_cases selShape_cases)
open IsaWitness.Release.Export.KitTwoRunStep (agree_of_frames regShape_decodeExecute_spair selExecRegs selExecRegs_frames selShape_decodeExecute_spair)
open IsaWitness.Release.Export.SvebM1b (btiCases_shape)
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
variable (hidden : Nat → Bool)

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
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

/-! ## 1b. Concrete `regShape_decodeExecute_spair` discharge on words 2, 3, 4 (`orr`) -/

/-- Decoded fields for words 2, 3, 4 of `ct_sc_is_zero` (`orr x8, x9, x8`; `orr x9, x10, x11`; `orr x8, x8, x9`). -/
def word2Fields : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields := ⟨1, 0, 8, 0, 9, 8⟩
def word3Fields : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields := ⟨1, 0, 11, 0, 10, 9⟩
def word4Fields : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields := ⟨1, 0, 9, 0, 8, 8⟩

theorem word2_encode : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data.encode word2Fields = CtScIsZero.words 2 := by
  decide +kernel
theorem word3_encode : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data.encode word3Fields = CtScIsZero.words 3 := by
  decide +kernel
theorem word4_encode : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data.encode word4Fields = CtScIsZero.words 4 := by
  decide +kernel

/-- Generic `SPairM eraseValue` for any `ORR` writing a secret GPR (`secGpr' rd = true`) via
`KitTwoRunStep.regShape_decodeExecute_spair` + `logical_cases`. -/
theorem orr_secret_decodeExecute_spair
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (x : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields)
    (hgood : IsaWitness.Forms.Impl.Forms.LogicalShift.bad
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x) = false)
    (secGpr₀ secGpr₁ : Nat → Bool) (sec : Nat → Prop) (r0 : Regs)
    (DExtra EExtra : State → Prop)
    (hmono : ∀ i, secGpr₀ i = true → secGpr₁ i = true)
    (hsecRd : secGpr₁ (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x).Rd.toNat = true)
    (hready : ∀ s, (kernelDLab secGpr₀ sec
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data.encode x) r0 DExtra).sinv s →
      UserReady IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.form s)
    (hhalt : ∀ s, (kernelDLab secGpr₀ sec
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data.encode x) r0 DExtra).sinv s →
      haltedAt s.regs = false)
    (hbti : ∀ s, (kernelDLab secGpr₀ sec
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data.encode x) r0 DExtra).sinv s →
      btiFault (skipState [3972, 3973]
        { s with regs := Register.SEE.set (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.form.seeIndex) s.regs }) = false)
    (hfr : (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x)).Frames
      (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x)))
    (hsinv : ∀ s, (kernelDLab secGpr₀ sec
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data.encode x) r0 DExtra).sinv s →
      (kernelELab secGpr₁ sec EExtra).sinv
        { skipState [3957] (skipState [3972, 3973]
            { s with regs := Register.SEE.set (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.form.seeIndex) s.regs }) with
          regs := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x)
            (Register.SEE.set (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.form.seeIndex) s.regs) }) :
    SPairM eraseValue
      (kernelDLab secGpr₀ sec (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data.encode x) r0 DExtra)
      (kernelDLab secGpr₀ sec (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data.encode x) r0 DExtra)
      (kernelELab secGpr₁ sec EExtra)
      Eq
      (__DecodeExecute (real := Rat) .__A64
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data.encode x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data.encode x)) := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.form
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl
  refine regShape_decodeExecute_spair (sites := [3957]) hv x
    (logical_cases .LogicalOp_ORR false false
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x _ _ hgood Rat)
    hfr (kernelPub_pc secGpr₀) hready hhalt hbti (fun _ h => h) ?_ (fun _ _ => trivial) hsinv
  intro l hl
  by_cases hsee : l = Loc.bInt .SEE
  · subst hsee
    refine Or.inr (fun s s' _ => ?_)
    have hfp : ∀ w ∈ IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x),
        w.overlaps (Loc.bInt .SEE) = false := by
      intro w hw
      simp only [IsaWitness.Forms.Impl.Forms.LogicalShift.footprint, IsaWitness.Forms.Impl.GprResult.footprint, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hw
      split at hw
      · simp only [List.mem_singleton] at hw
        subst hw; rfl
      · simp at hw
    have ha := agree_of_frames hfr
      (Register.SEE.set (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.form.seeIndex) s.regs) hfp
    have hb := agree_of_frames hfr
      (Register.SEE.set (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.form.seeIndex) s'.regs) hfp
    have hsee_eq : Agree [Loc.bInt .SEE]
        (Register.SEE.set (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.form.seeIndex) s.regs)
        (Register.SEE.set (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.form.seeIndex) s'.regs) := by
      intro l' hl'; simp only [List.mem_singleton] at hl'; rw [hl']; simp [Loc.copy, Register.SEE]
    exact IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans
      (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans
        (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts.agree_symm ha) hsee_eq) hb
  · refine Or.inl ⟨kernelPub_mono hmono l hl, ?_⟩
    have hkeep : kernelKeep secGpr₁ l = true := (List.mem_filter.mp hl).2
    have hsee_ov : (Loc.bInt .SEE).overlaps l = false := by
      cases l with
      | bInt b =>
        have hne : Bank_Int.SEE ≠ b := fun h => hsee (by rw [h])
        simp [Loc.overlaps, hne]
      | _ => rfl
    have hfp_ov : ∀ w ∈ IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x),
        w.overlaps l = false := by
      intro w hw
      simp only [IsaWitness.Forms.Impl.Forms.LogicalShift.footprint, IsaWitness.Forms.Impl.GprResult.footprint, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hw
      split at hw
      · simp only [List.mem_singleton] at hw
        subst hw
        cases l with
        | gpr j =>
          have hne : (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x).Rd.toNat ≠ j.val := by
            intro heq
            simp only [kernelKeep, Bool.not_eq_true'] at hkeep
            rw [← heq, hsecRd] at hkeep
            cases hkeep
          simp [Loc.overlaps]; intro h; exact hne (congrArg Fin.val h)
        | _ => rfl
      · simp at hw
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', hsee_ov, true_and]
    exact List.all_eq_true.mpr (fun w hw => by simp [hfp_ov w hw])

/-! ## 2. Concrete `regShape_decodeExecute_spair` discharge on word 5 (`subs xzr, x8, #0`) -/

/-- Decoded fields for word 5 of `ct_sc_is_zero` (`0xf100011f#32` = `subs xzr, x8, #0`). -/
def word5Fields : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields := ⟨1, 31, 8, 0, 0⟩

theorem word5_encode : Subs.data.encode word5Fields = CtScIsZero.words 5 := by
  decide +kernel

/-- Preserve caller secrets in every register except the scalar address and LR.
The scalar address register becomes secret when overwritten by the result. -/
def callerGpr (hidden : Nat → Bool) (k i : Nat) : Bool :=
  scIsZeroSecGpr k i || (i != 0 && i != 30 && hidden i)

theorem callerGpr_hidden {i : Nat} (hi : i ≠ 0) (hl : i ≠ 30)
    (secret : hidden i = true) (k : Nat) : callerGpr hidden k i = true := by
  simp [callerGpr, hi, hl, secret]

theorem callerGpr_mono (k : Nat) (hk : k < 8) :
    ∀ i, callerGpr hidden k i = true → callerGpr hidden (k+1) i = true := by
  intro i h
  simp only [callerGpr, Bool.or_eq_true] at h ⊢
  exact h.imp_left (scIsZeroSecGpr_mono k hk i)

theorem callerPub_sub (k : Nat) :
    ∀ l ∈ kernelPub (callerGpr hidden k), l ∈ kernelPub (scIsZeroSecGpr k) :=
  kernelPub_mono (by intro i hi; simp [callerGpr, hi])

theorem callerPub_sup (k : Nat) :
    ∀ l ∈ kernelPub (callerGpr (fun _ => true) k), l ∈ kernelPub (callerGpr hidden k) :=
  kernelPub_mono (by
    intro i hi
    simp only [callerGpr, Bool.or_eq_true, Bool.and_eq_true] at hi ⊢
    exact hi.imp_right fun h => ⟨h.1, trivial⟩)

theorem word5_fp_disjoint_pub :
    ∀ l ∈ kernelPub (callerGpr hidden 6),
      l = Loc.bInt .SEE ∨
      (l ∈ kernelPub (callerGpr hidden 5) ∧
        (Loc.bInt .SEE :: IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint true word5Fields).all
          (fun w => !w.overlaps l) = true) := by
  intro l hl
  by_cases hsee : l = Loc.bInt .SEE
  · exact Or.inl hsee
  · refine Or.inr ⟨kernelPub_mono (callerGpr_mono hidden 5 (by omega)) l hl, ?_⟩
    have hmem : l ∈ pubBound := kernelPub_bound (callerGpr hidden 6) l hl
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
    (hready : ∀ s, (kernelDLab (callerGpr hidden 5) sec (CtScIsZero.words 5) r0 DExtra).sinv s →
      UserReady Subs.form s)
    (hhalt : ∀ s, (kernelDLab (callerGpr hidden 5) sec (CtScIsZero.words 5) r0 DExtra).sinv s →
      haltedAt s.regs = false)
    (hbti : ∀ s, (kernelDLab (callerGpr hidden 5) sec (CtScIsZero.words 5) r0 DExtra).sinv s →
      btiFault (skipState [3927] { s with regs := Register.SEE.set Subs.form.seeIndex s.regs }) = false)
    (hfr : (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint true word5Fields).Frames
      (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult true true word5Fields))
    (hsinv : ∀ s, (kernelDLab (callerGpr hidden 5) sec (CtScIsZero.words 5) r0 DExtra).sinv s →
      (kernelELab (callerGpr hidden 6) sec EExtra).sinv
        { skipState [3921, 3922, 3923] (skipState [3927] { s with regs := Register.SEE.set Subs.form.seeIndex s.regs }) with
          regs := IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult true true word5Fields
            (Register.SEE.set Subs.form.seeIndex s.regs) }) :
    SPairM eraseValue
      (kernelDLab (callerGpr hidden 5) sec (CtScIsZero.words 5) r0 DExtra)
      (kernelDLab (callerGpr hidden 5) sec (CtScIsZero.words 5) r0 DExtra)
      (kernelELab (callerGpr hidden 6) sec EExtra)
      Eq
      (__DecodeExecute (real := Rat) .__A64 (CtScIsZero.words 5) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (CtScIsZero.words 5)) := by
  rw [← word5_encode]
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid Subs.form Subs.data rfl
  refine regShape_decodeExecute_spair (sites := [3921, 3922, 3923]) hv word5Fields
    (btiCases_shape _ _ _ word5Fields _ _ _ (addSubImm_prog true true word5Fields) Rat)
    hfr
    (kernelPub_pc (callerGpr hidden 5))
    (fun s hs => hready s (word5_encode ▸ hs))
    (fun s hs => hhalt s (word5_encode ▸ hs))
    (fun s hs => hbti s (word5_encode ▸ hs))
    (fun _ h => h)
    (fun l hl => by
      rcases word5_fp_disjoint_pub hidden l hl with rfl | hdisj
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

/-! ## 2b. Concrete `selShape_decodeExecute_spair` discharge on word 6 (`csinc w0, wzr, wzr, ne`) -/

/-- Decoded fields for word 6 of `ct_sc_is_zero` (`0x1a9f17e0#32` = `csinc w0, wzr, wzr, ne`). -/
def word6Fields : IsaWitness.Forms.Impl.Forms.Conditional.Csinc.Fields := ⟨0, 31, 1, 31, 0⟩

theorem word6_encode :
    IsaWitness.Forms.Impl.Forms.Conditional.Csinc.data.encode word6Fields = CtScIsZero.words 6 := by
  decide +kernel

theorem word6_fp_disjoint_pub :
    ∀ l ∈ kernelPub (callerGpr hidden 7),
      l = Loc.bInt .SEE ∨
      (l ∈ kernelPub (callerGpr hidden 6) ∧
        (Loc.bInt .SEE ::
          (IsaWitness.Forms.Impl.LdstKit.xFp
              (IsaWitness.Forms.Impl.Forms.Conditional.Csinc.operands word6Fields).Rd ++
            IsaWitness.Forms.Impl.Forms.Conditional.sampleFootprint)).all
          (fun w => !w.overlaps l) = true) := by
  intro l hl
  by_cases hsee : l = Loc.bInt .SEE
  · exact Or.inl hsee
  · refine Or.inr ⟨kernelPub_mono (callerGpr_mono hidden 6 (by omega)) l hl, ?_⟩
    have hmem : l ∈ pubBound := kernelPub_bound (callerGpr hidden 7) l hl
    have hkeep : kernelKeep (callerGpr hidden 7) l = true := (List.mem_filter.mp hl).2
    have hnot0 : l ≠ Loc.gpr ⟨0, by omega⟩ := by
      rintro rfl
      simp [kernelKeep, callerGpr, scIsZeroSecGpr] at hkeep
    have hall : pubBound.all (fun x =>
        (x == Loc.bInt .SEE) || (x == Loc.gpr ⟨0, by omega⟩) ||
        ((Loc.bInt .SEE ::
          (IsaWitness.Forms.Impl.LdstKit.xFp
              (IsaWitness.Forms.Impl.Forms.Conditional.Csinc.operands word6Fields).Rd ++
            IsaWitness.Forms.Impl.Forms.Conditional.sampleFootprint)).all
          (fun w => !w.overlaps x))) = true := by
      decide +kernel
    have h := List.all_eq_true.mp hall l hmem
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h1 | h2) | h3
    · exact absurd h1 hsee
    · exact absurd h2 hnot0
    · exact h3

/-- Concrete `SPairM eraseValue` for word 6 (`csinc w0, wzr, wzr, ne`) of `ct_sc_is_zero`,
discharged via `KitTwoRunStep.selShape_decodeExecute_spair` + `KitL1.selShape_cases` (handles
secret `NZCV` flags and drops `x0` from `kernelPub`). -/
theorem word6_decodeExecute_spair
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (sec : Nat → Prop) (r0 : Regs) (DExtra EExtra : State → Prop)
    (hready : ∀ s, (kernelDLab (callerGpr hidden 6) sec (CtScIsZero.words 6) r0 DExtra).sinv s →
      UserReady IsaWitness.Forms.Impl.Forms.Conditional.Csinc.form s)
    (hhalt : ∀ s, (kernelDLab (callerGpr hidden 6) sec (CtScIsZero.words 6) r0 DExtra).sinv s →
      haltedAt s.regs = false)
    (hbti : ∀ s, (kernelDLab (callerGpr hidden 6) sec (CtScIsZero.words 6) r0 DExtra).sinv s →
      btiFault (skipState []
        { s with regs := Register.SEE.set (IsaWitness.Forms.Impl.Forms.Conditional.Csinc.form.seeIndex) s.regs }) = false)
    (hsinv : ∀ s, (kernelDLab (callerGpr hidden 6) sec (CtScIsZero.words 6) r0 DExtra).sinv s →
      (kernelELab (callerGpr hidden 7) sec EExtra).sinv
        { skipState [4095, 669] (skipState []
            { s with regs := Register.SEE.set (IsaWitness.Forms.Impl.Forms.Conditional.Csinc.form.seeIndex) s.regs }) with
          regs := selExecRegs true false
            (IsaWitness.Forms.Impl.Forms.Conditional.Csinc.operands word6Fields)
            (Register.SEE.set IsaWitness.Forms.Impl.Forms.Conditional.Csinc.form.seeIndex s.regs) }) :
    SPairM eraseValue
      (kernelDLab (callerGpr hidden 6) sec (CtScIsZero.words 6) r0 DExtra)
      (kernelDLab (callerGpr hidden 6) sec (CtScIsZero.words 6) r0 DExtra)
      (kernelELab (callerGpr hidden 7) sec EExtra)
      Eq
      (__DecodeExecute (real := Rat) .__A64 (CtScIsZero.words 6) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (CtScIsZero.words 6)) := by
  rw [← word6_encode]
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    IsaWitness.Forms.Impl.Forms.Conditional.Csinc.form
    IsaWitness.Forms.Impl.Forms.Conditional.Csinc.data rfl
  refine selShape_decodeExecute_spair hv word6Fields
    (selShape_cases true false
      IsaWitness.Forms.Impl.Forms.Conditional.Csinc.operands
      IsaWitness.Forms.Impl.Forms.Conditional.Csinc.form.seeIndex [] word6Fields Rat)
    (kernelPub_pc (callerGpr hidden 6))
    (fun s hs => hready s (word6_encode ▸ hs))
    (fun s hs => hhalt s (word6_encode ▸ hs))
    (fun s hs => hbti s (word6_encode ▸ hs))
    (fun _ h => h)
    (fun l hl => by
      rcases word6_fp_disjoint_pub hidden l hl with rfl | hdisj
      · refine Or.inr (fun s s' _ hf => ?_)
        have hx : ∀ w ∈ IsaWitness.Forms.Impl.LdstKit.xFp
            (IsaWitness.Forms.Impl.Forms.Conditional.Csinc.operands word6Fields).Rd,
            w.overlaps (Loc.bInt .SEE) = false := by decide +kernel
        have hspe : ∀ w ∈ IsaWitness.Forms.Impl.Forms.Conditional.sampleFootprint,
            w.overlaps (Loc.bInt .SEE) = false := by decide +kernel
        have ha := selExecRegs_frames true false
          (IsaWitness.Forms.Impl.Forms.Conditional.Csinc.operands word6Fields)
          (Register.SEE.set IsaWitness.Forms.Impl.Forms.Conditional.Csinc.form.seeIndex s.regs)
          s hf hx hspe
        have hb := selExecRegs_frames true false
          (IsaWitness.Forms.Impl.Forms.Conditional.Csinc.operands word6Fields)
          (Register.SEE.set IsaWitness.Forms.Impl.Forms.Conditional.Csinc.form.seeIndex s'.regs)
          s hf hx hspe
        have hsee_eq : Agree [Loc.bInt .SEE]
            (Register.SEE.set IsaWitness.Forms.Impl.Forms.Conditional.Csinc.form.seeIndex s.regs)
            (Register.SEE.set IsaWitness.Forms.Impl.Forms.Conditional.Csinc.form.seeIndex s'.regs) := by
          intro l' hl'
          simp only [List.mem_singleton] at hl'
          rw [hl']
          simp [Loc.copy, Register.SEE]
        exact IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans
          (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans
            (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts.agree_symm ha) hsee_eq) hb
      · exact Or.inl hdisj)
    (fun _ _ => trivial)
    (fun s hs => hsinv s (word6_encode ▸ hs))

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
