/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Card.Tests.TwoRun.CycleFetchPairWitness
public import CertiFFI.Card.Rules.Release.TwoRun.SecKeep
public import CertiFFI.Card.Bridge.Release.TwoRun.FetchReadyFrame
public import CertiFFI.Card.Tests.State.BttKeepWitness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Scope
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Entry
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0View
public import CertiFFI.Card.Rules.Release.TwoRun.TranslatePres

/-!
# `Release.TwoRun.SecKeepWitness`: D2049 concrete non-vacuity witnesses for `TwoRunSecKeep`

Instantiates every export in `Release.Export.TwoRunSecKeep` (`L-a`, `L-b`, `L-c`) at concrete
states (`stK true` and `W11.st`):
* `secKeep_la_nonvacuous`: `el0ReadPA_eq_of_taken2`, `el0FetchPA_eq_of_taken2`,
  `normalLeaf_of_taken2`, and `el0ReadByte?_of_seeReset` at `stK true`.
* `fetchReady_of_s3Hyp_taken2_nonvacuous`: `fetchReady_of_s3Hyp_taken2` at `W11.st`.
* `walkRegsEqHDE_of_agree_debugOff_nonvacuous`: `walkRegsEqHDE_of_agree_debugOff` at `stK true`
  with a distinct `s₂` (`s₂.regs ≠ s₁.regs`, writing secret GPR `x8`).
-/

open IsaWitness.Release.TwoRun (cfgAt_eq_of_walkRegsEqHDE_closed)
open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export.Assumptions
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate IsaWitness.Std.Release
open IsaWitness.Std.TwoRun IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
set_option autoImplicit false

private theorem takenInv_refl (s : State) : Cycle.TakenInv s s :=
  ⟨rfl, fun _ h => absurd rfl h,
   fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun h => h, fun _ => rfl, .inr rfl⟩,
   fun _ h => h⟩

private theorem cfgAt_fetchInstrRegs_w [IsaWitness.ModelIface.Step.StepFacts]
    (s : State) (va : BitVec 64) :
    Translate.cfgAt { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none }
      va = Translate.cfgAt s va := by
  have hw : WalkRegsEq s.regs
      (IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none) := by
    refine ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    intro reg hreg
    have hne : reg ≠ .__InstructionStep := by intro h; subst h; exact absurd hreg (by decide)
    simp [IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs, Register.__InstructionStep,
      Register.BTypeCompatible, Regs.ref_Bool, hne]
  exact (cfgAt_eq_of_walkRegsEqHDE_closed (walkRegsEqHDE_of_walkRegsEq hw) va).symm

/-- Concrete D2049 witness for `L-a` (`el0ReadPA_eq_of_taken2`, `el0FetchPA_eq_of_taken2`,
`normalLeaf_of_taken2`, `el0ReadByte?_of_seeReset`) at `stK true`. -/
theorem secKeep_la_nonvacuous :
    let s := stK true
    ∃ (cR cF : Translate.Cfg) (paR paF : Nat) (uR uF : Option Translate.LeafUpdate),
      (Translate.el0ReadByte? s 0x8#64).isSome ∧
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf s 0x8#64 ∧
      Translate.cfgAt s 0x8#64 = some cR ∧
      Translate.cfgAt s 0x80#64 = some cF ∧
      Translate.okResult (Translate.translate cR (Translate.memOf s)
        { fetch := false, read := true, write := false, aligned := true } 0x8#64) =
        some (paR, uR) ∧
      Translate.okResult (Translate.translate cF (Translate.memOf s)
        { fetch := true, read := false, write := false, aligned := true } 0x80#64) =
        some (paF, uF) := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  let s := stK true
  have hsr : seeReset s = s := seeReset_stK true
  have ti : Cycle.TakenInv (seeReset s) s := by rw [hsr]; exact takenInv_refl s
  have ti2 : Cycle.TakenInv s (seeReset s) := by rw [hsr]; exact takenInv_refl s
  have hc1 : ∀ x, Translate.cfgAt s x = Translate.cfgAt (seeReset s) x := fun x => by rw [hsr]
  have hc2 : ∀ x, Translate.cfgAt (seeReset s) x = Translate.cfgAt (seeReset s) x := fun _ => rfl
  have hrb0 : (Translate.el0ReadByte? (seeReset s) 0x8#64).isSome := by
    rw [hsr, readByte_stK true 8 (by omega)]; rfl
  have hrb : (Translate.el0ReadByte? s 0x8#64).isSome := el0ReadByte?_of_seeReset hrb0
  have hnl0 : IsaWitness.Release.Export.ReadReadyView.NormalLeaf s 0x8#64 :=
    normalLeaf_stK true 8 (by omega)
  have hnl : IsaWitness.Release.Export.ReadReadyView.NormalLeaf s 0x8#64 :=
    normalLeaf_of_taken2 ti hc1 ti2 hc2 hnl0
  rcases hcfg : Translate.cfgAt s 0x8#64 with _ | c
  · unfold Translate.el0ReadByte? at hrb; simp [hcfg] at hrb
  rcases hokR : Translate.okResult (Translate.translate c (Translate.memOf s)
      { fetch := false, read := true, write := false, aligned := true } 0x8#64) with _ | ⟨paR, uR⟩
  · unfold Translate.el0ReadByte? at hrb; simp [hcfg, hokR] at hrb
  obtain ⟨uR', _, hokR'⟩ := el0ReadPA_eq_of_taken2 ti hc1 ti2 hc2 hrb hcfg hokR
  have hsc := scope_stK true
  have hFR : FetchReady (fun p => ¬ secK p) s := hsc.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, cF, paF, uF, _, _, _, hIF, hokF, _⟩ := hFR.inScope
  have hpc : s.regs._PC = 0x80#64 := pc
  have hcfgF : Translate.cfgAt s 0x80#64 = some cF := by
    have h1 := hIF.cfg
    rw [cfgAt_fetchInstrRegs_w, hpc] at h1
    exact h1
  have hokF80 : Translate.okResult (Translate.translate cF (Translate.memOf s)
      { fetch := true, read := false, write := false, aligned := true } 0x80#64) =
      some (paF, uF) := by rw [← hpc]; exact hokF
  have hfp : (Translate.el0FetchPA? (seeReset s) 0x80#64).isSome := by
    unfold Translate.el0FetchPA?
    rw [hsr, hcfgF]; simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hokF80]; rfl
  obtain ⟨uF', _, hokF'⟩ := el0FetchPA_eq_of_taken2 ti hc1 ti2 hc2 hfp hcfgF hokF80
  exact ⟨c, cF, paR, paF, uR', uF', hrb, hnl, hcfg, hcfgF, hokR', hokF'⟩

/-- Concrete D2049 witness for `L-b` (`fetchReady_of_s3Hyp_taken2`) at `W11.st`. -/
theorem fetchReady_of_s3Hyp_taken2_nonvacuous :
    FetchReady (fun _ => True) CertiFFI.Card.Tests.State.W11.st := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  let s := CertiFFI.Card.Tests.State.W11.st
  have hsr : seeReset s = s := CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness.seeReset_st
  have hFR : FetchReady (fun _ => True) s :=
    w11FetchLab_fetchReady s ⟨rfl, rfl, s.regs._Z, rfl⟩
  obtain ⟨c, acc, run, good, ls⟩ := CertiFFI.Card.Tests.State.W11.fetch
  have start : L1CycleStartPremises357S IsaWitness.Release.Export.FormInventory.fullInventory
      IsaWitness.Release.Export.FormInventory.fullInventory s c acc :=
    ⟨CertiFFI.Card.Tests.State.W11.chip, CertiFFI.Card.Tests.State.W11.maintained,
     CertiFFI.Card.Tests.State.W11.code good ls, run⟩
  have H : S3HypFullG IsaWitness.Release.Export.FormInventory.fullInventory
      IsaWitness.Release.Export.FormInventory.fullInventory (seeReset s) c acc := by
    rw [hsr]; exact OSWitness.Deploy.Execution.Proof.l1CycleStart357S_toS3HypFullG start
  have hfp : (Translate.el0FetchPA? (seeReset s) (seeReset s).regs._PC).isSome := by
    obtain ⟨_, c0, pa0, upd0, _, _, _, hI0, hok0, _⟩ := hFR.inScope
    have hcfg0 : Translate.cfgAt s s.regs._PC = some c0 := by
      have h1 := hI0.cfg
      rw [cfgAt_fetchInstrRegs_w] at h1; exact h1
    have hok0' : Translate.okResult (Translate.translate c0 (Translate.memOf s)
        { fetch := true, read := false, write := false, aligned := true } s.regs._PC) =
        some (pa0, upd0) := hok0
    unfold Translate.el0FetchPA?
    rw [hsr, hcfg0]; simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hok0']; rfl
  exact fetchReady_of_s3Hyp_taken2 hFR
    (by rw [hsr]; exact takenInv_refl s) (fun _ => by rw [hsr])
    (by rw [hsr]; exact takenInv_refl s) (fun _ => rfl)
    (fun l _ => IsaWitness.Std.UserView.LocAlg.copy_self l (seeReset s).regs)
    (fun _ => rfl) rfl hFR.aligned H hfp (fun _ _ _ _ _ _ _ => trivial)

/-- Concrete D2049 non-degenerate witness for `L-c` (`walkRegsEqHDE_of_agree_debugOff`) at
`stK true` with a distinct state `s₂` (`s₂.regs ≠ s₁.regs`, writing secret GPR `x8`). -/
theorem walkRegsEqHDE_of_agree_debugOff_nonvacuous :
    ∃ (s₁ s₂ : State), s₂.regs ≠ s₁.regs ∧
      Debug.Off s₁ ∧ Debug.Off s₂ ∧ WalkRegsEqHDE s₁.regs s₂.regs := by
  let s₁ := stK true
  let s₂ : State := { s₁ with regs := { s₁.regs with gpr := s₁.regs.gpr.setIfInBounds 8 1#64 } }
  have hne : s₂.regs ≠ s₁.regs := by
    intro heq
    have hget := congrArg (fun r : Regs => r.gpr[8]) heq
    have h1 : s₂.regs.gpr[8] = 1#64 := by decide +kernel
    have h0 : s₁.regs.gpr[8] = 0#64 := by decide +kernel
    rw [h1, h0] at hget
    exact absurd hget (by decide)
  have hD1 : Debug.Off s₁ := off true
  have hD2 : Debug.Off s₂ := debugOff_writeX64' 8 1#64 hD1
  let pub := cyclePubE.filter (fun l => decide (l ≠ .gpr 8)) ++ [.bBool .InGuardedPage]
  have hAg : Agree pub s₁.regs s₂.regs := by
    intro l hl
    have hne8 : l ≠ .gpr 8 := by
      intro h; subst h
      simp only [pub, List.mem_append, List.mem_filter, List.mem_singleton] at hl
      rcases hl with ⟨_, hne⟩ | h
      · exact absurd rfl (of_decide_eq_true hne)
      · cases h
    have hself := IsaWitness.Std.UserView.LocAlg.copy_self l s₂.regs
    cases l with
    | gpr i =>
      have hni : i ≠ 8 := fun h => hne8 (congrArg Loc.gpr h)
      have hgi : s₁.regs.gpr[i] = s₂.regs.gpr[i] := by
        have hne_val : (8 : Nat) ≠ i.val := fun h => hni (Fin.ext h.symm)
        simp [s₂, Vector.setIfInBounds, hne_val]
      simpa only [Loc.copy, hgi] using hself
    | field f =>
      cases f <;> exact hself
    | _ => exact hself
  have hW : WalkNonPubEq s₁.regs s₂.regs :=
    ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hsub : ∀ l ∈ cyclePubE, (∀ i, l ≠ .gpr i) → l ∈ pub := fun l hl hng =>
    List.mem_append_left _ (List.mem_filter.mpr ⟨hl, decide_eq_true (hng 8)⟩)
  exact ⟨s₁, s₂, hne, hD1, hD2, walkRegsEqHDE_of_agree_debugOff hAg hsub
    (List.mem_append_right _ List.mem_cons_self) hW hD1 hD2⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun
