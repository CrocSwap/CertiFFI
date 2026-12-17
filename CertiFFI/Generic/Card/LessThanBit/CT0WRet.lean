/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.CT0Closure
public import IsaWitness.Release.Export.CT0RetWord
public import IsaWitness.Release.Export.CT0RetWordP

/-! # `LessThanBit.CT0WRet`: O9b for word 34 (`RET`), by assembly (D2122 E-ret)

Word 34 is `RET X30`. Its start label `ltbSR 34` is `ltbSX 34` plus `BrbeOffR` (the BRBE register
facts: `ProfOffR` from `Debug.Off`). The label's `I` part `ltbIR` is a `RetStepInv` record
(`RetStepInv.of_parts`): `LtbCoreM` moves along `RetFrame` (views along `ViewKeep`, each register
fact along its `RetFrame` frame, `WalkBaseM` bank by bank off `retFp`). `o9bR_34` is
`retWord_spairP` at `P := ltbPub 34`, ended at `ltbES 34`; its profiling premises hold at
`ltbPub 34` since the public base is `cyclePubP` (Doug D2190). -/

@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun
open IsaWitness.Release.TwoRun IsaWitness.Release.TwoRun.ViewKeep IsaWitness.Release.TwoRun.RetWord
open IsaWitness.Forms
open CertiFFI.Generic.Card.LessThanBit.CT0WAluX CertiFFI.Generic.Card.LessThanBit.CT0Closure
namespace CertiFFI.Generic.Card.LessThanBit.CT0WRet
set_option autoImplicit false

variable {base pa pb : BitVec 64} {sec : Nat → Prop} {r0 : Regs}

/-- The `retFp` entries in `Bank_BitVec_64`. -/
def retFp64 : List Bank_BitVec_64 :=
  retFp.filterMap fun l => match l with
    | .bBitVec_64 R => some R
    | _ => none

theorem walk64_avoids (reg : Bank_BitVec_64) (hr : walkOff64 reg = true) :
    ∀ w ∈ retFp, w.overlaps (.bBitVec_64 reg) = false := by
  have hb : (retFp64.all fun R => !walkOff64 R) = true := by decide
  intro w hw
  cases hwe : w.overlaps (.bBitVec_64 reg) with
  | false => rfl
  | true =>
    exfalso
    have e : w = .bBitVec_64 reg := by
      cases w <;> simp_all [Loc.overlaps]
    subst e
    have := List.all_eq_true.mp hb reg (List.mem_filterMap.mpr ⟨_, hw, rfl⟩)
    simp [hr] at this

section frame
variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]

theorem walkBaseM_ret {s t : State} (h : RetFrame s t) (hw : WalkBaseM r0 s) : WalkBaseM r0 t := by
  obtain ⟨h64, h128, h32a, h32b, h32c, hv1, hv2, hi1, hi2, hs1, hs2, hs3, hs4, hb, hps⟩ := hw
  refine ⟨fun reg hr => (retFrame_bank64 h reg (walk64_avoids reg hr)).trans (h64 reg hr),
    (retFrame_bank128 h _ (by decide)).trans h128, (retFrame_bank32 h _ (by decide)).trans h32a,
    (retFrame_bank32 h _ (by decide)).trans h32b, (retFrame_bank32 h _ (by decide)).trans h32c,
    (retFrame_bankVB32 h _ (by decide)).trans hv1, (retFrame_bankVB32 h _ (by decide)).trans hv2,
    (retFrame_bankIntId h _ (by decide)).trans hi1, (retFrame_bankIntId h _ (by decide)).trans hi2,
    (retFrame_bankSignal h _ (by decide)).trans hs1,
    (retFrame_bankSignal h _ (by decide)).trans hs2,
    (retFrame_bankSignal h _ (by decide)).trans hs3,
    (retFrame_bankSignal h _ (by decide)).trans hs4,
    (retFrame_bankBool h _ (by decide)).trans hb, ?_⟩
  rw [retFrame_pstate h]
  exact hps

theorem ltbCoreM_ret {s t : State} (h : RetFrame s t) (hc : LtbCoreM base pa pb sec r0 s) :
    LtbCoreM base pa pb sec r0 t := by
  have hv := retFrame_viewKeep h
  obtain ⟨hcode, hwb, hla, hlb, -, -, hnmi, hqp, htme, -, -, hprof, hicnt, -⟩ := hc
  exact ⟨codeImage_keep hv hcode, walkBaseM_ret h hwb, limbPAs_keep hv h.mem hla,
    limbPAs_keep hv h.mem hlb, h.off, h.user, (retFrame_featureAt h _).trans hnmi,
    (retFrame_quietPend h).2 hqp, (retFrame_featureAt h _).trans htme, h.btt, h.edesrZero,
    (retFrame_profInv h).2 hprof, (retFrame_featureAt h _).trans hicnt, h.emulatorOff⟩

/-- Word 34's start-label `I` part: `ltbIX 34` and `BrbeOffR`. -/
def ltbIR (s : State) : Prop :=
  ltbIX base pa pb sec r0 34 s ∧ IsaWitness.ModelIface.Arch.BranchProfOff.BrbeOffR s.regs

/-- `ltbIR` is a `RET` closure record. -/
theorem ltbIR_rec :
    RetStepInv (ltbIR (base := base) (pa := pa) (pb := pb) (sec := sec) (r0 := r0)) :=
  RetStepInv.of_parts
    (fun s t h hf => ⟨⟨⟨ltbCoreM_ret hf h.1.1.1, fun hk => absurd hk (by decide)⟩,
      (retFrame_implParams hf).2 h.1.2.1, (retFrame_census hf).2 h.1.2.2⟩,
      (retFrame_brbeOffR hf).2 h.2⟩)
    (fun _ h => h.1.1.1.2.2.2.2.1) (fun _ h => h.1.1.1.2.2.2.2.2.1)
    (fun _ h => h.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2) (fun _ h => h.1.1.1.2.2.2.2.2.2.2.2.2.2.1)
    (fun _ h => h.1.1.1.2.2.2.2.2.2.2.2.2.1) (fun _ h => h.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun _ h => h.2) (fun _ h => h.1.2.1) (fun _ h => h.1.2.2)
end frame

/-- Word 34's step start label: `ltbSX 34` with `BrbeOffR`. -/
noncomputable def ltbSR : SLab where
  lab := (ltbS base pa pb sec r0 34).lab
  sinv := fun s => ltbIR (base := base) (pa := pa) (pb := pb) (sec := sec) (r0 := r0) s ∧
    (s.regs._PC = base + BitVec.ofNat 64 (4 * 34) ∧ Register.SEE.get s.regs = -1)

/-- **O9b, word 34** at `ltbSR`. -/
def O9bWordR (real : Type) [SailReal real] : Prop :=
  SPairM IsaWitness.Std.Leak.eraseValue (ltbSR (base := base) (pa := pa) (pb := pb) (sec := sec)
    (r0 := r0)) (ltbSR (base := base) (pa := pa) (pb := pb) (sec := sec) (r0 := r0))
    (ltbES base pa pb sec r0 34) Eq
    (__DecodeExecute (real := real) .__A64 (words 34) : SailM Unit)
    (__DecodeExecute (real := real) .__A64 (words 34))

/-- Word 34's fields: `RET X30`. -/
def x34 : Impl.Forms.Branch.RET.data.Fields := ⟨30#5⟩

theorem words_34 : words 34 = Impl.Forms.Branch.RET.data.encode x34 := by decide

set_option maxRecDepth 100000 in
theorem pub35_sub : ∀ l ∈ ltbPub 35, l ∈ ltbPub 34 := by
  have hb : ((ltbPub 35).all fun l => (ltbPub 34).contains l) = true := by decide +kernel
  intro l hl
  simpa using List.all_eq_true.mp hb l hl

set_option maxRecDepth 100000 in
theorem pub34_ok : (∀ l ∈ ltbPub 34, IsaWitness.Forms.TwoRun.isVlow l = false) ∧
    (∀ hn : x34.Rn.toNat < 31, Loc.gpr ⟨x34.Rn.toNat, hn⟩ ∈ ltbPub 34) ∧
    (∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ ltbPub 34) ∧
    (∀ l ∈ ltbPub 34, ∀ w ∈ CycleAmbient, w.overlaps l = false) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

section rule
variable {real : Type} [SailReal real] [SailReal.Laws real]
variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]

/-- Word 34 from `retWord_spairP`, the profiling premises explicit. -/
theorem o9bR_34_of (hspe : ∀ l ∈ IsaWitness.Std.UserView.SpeQuery.speReads, l ∈ ltbPub 34)
    (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ ltbPub 34) :
    O9bWordR (base := base) (pa := pa) (pb := pb) (sec := sec) (r0 := r0) real := by
  obtain ⟨hvl, hrn, hbr, hamb⟩ := pub34_ok
  unfold O9bWordR
  rw [words_34]
  refine SPairM.mono (SLab.Le.refl _) (SLab.Le.refl _) ?_ (fun _ _ h => h)
    (retWord_spairP (er := IsaWitness.Std.Leak.eraseValue) (real := real)
      (pubMem := fun p => ¬ sec p) (R := fun s => s.regs._PC = base + BitVec.ofNat 64 (4 * 34) ∧
        Register.SEE.get s.regs = -1) x34 ltbIR_rec (fun _ h => h.2) (feat_mem 34) (pc_mem 34)
      hvl hrn hbr hspe hpm hamb)
  intro s s' h
  exact ⟨⟨fun l hl => h.1.regs l (pub35_sub l hl), h.1.choice, h.1.occ, h.1.mem, trivial, trivial⟩,
    h.2.1.1.1.1, h.2.2.1.1.1⟩

set_option maxRecDepth 100000 in
/-- **O9b, word 34**: the SPE controls and `PMSIDR_EL1` are in `ltbPub 34` (D2190, `cyclePubP`). -/
theorem o9bR_34 : O9bWordR (base := base) (pa := pa) (pb := pb) (sec := sec) (r0 := r0) real :=
  o9bR_34_of (by decide +kernel) (by decide +kernel)
end rule

end CertiFFI.Generic.Card.LessThanBit.CT0WRet
