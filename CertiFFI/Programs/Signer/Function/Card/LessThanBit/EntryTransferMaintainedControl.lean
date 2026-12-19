/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferMaintainedWitness
public import CertiFFI.Card.Rules.Release.Export.QuietOff

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.DebugOffAgree
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
open OSWitness.Contract OSWitness.Linux OSWitness.Standard OSWitness.Machine OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessM
open CertiFFI.Programs.Signer.Function.Deploy
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 30000
attribute [local instance] modelFacts_ForArch step_StepFacts arch_ArchFacts_Debug_Config

private def changed (s : State) : State :=
  { s with regs := Register.BTypeNext.set 1#2 s.regs }

private theorem mem_eq (s : State) : (changed s).mem = s.mem := rfl

private theorem pending_debug {s : State} (h : Debug.Off s) : Debug.Off (changed s) := by
  refine debugOff_of_agree h rfl rfl rfl ?_ rfl rfl rfl
  have separate : ∀ l ∈ debugOffLocs, LocAlg.overlap l (.field .BTypeNext) = false := by
    decide +kernel
  intro l hl
  have eq := LocAlg.copy_comm l (.field .BTypeNext) (separate l hl) s.regs (changed s).regs s.regs
  rw [LocAlg.copy_self] at eq
  exact eq

private theorem pending_quiet : V1.v1Observers.Quiet (changed stS) := by
  refine ⟨fun _ => maintained.noStep, fun _ _ => pending_debug maintained.debugOff,
    fun _ => maintained.pmuUserOff, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · decide +kernel
  · decide +kernel
  · unfold ExtDebugQuiet
    decide +kernel

set_option maxHeartbeats 2000000 in
private theorem pending_inv (tid : Nat) :
    linuxResumeInv (changed stS) (kW tid) tid ∧ userSide (changed stS) = userSide stS := by
  have hc : ∀ va, Translate.cfgAt (changed stS) va = Translate.cfgAt stS va :=
    IsaWitness.Release.Export.WalkCongr.cfgAt_eq_of_walkRegsEq_closed
      ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨base, _, keys, cfg, db⟩ := resume_inv_matched tid
  have le : ∀ k, Translate.runVal (ArmFull.Functions.BigEndian k) (changed stS) = some false := by
    intro k
    cases k <;> decide +kernel
  exact ⟨⟨base, fun _ _ _ => ⟨V1LaunchK.fullRegion, rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl⟩, keys,
    ⟨cfg.edscrNonDebug, cfg.mair, cfg.e0pd1, by decide +kernel⟩,
    dataMemoryBacked_of_cfg_mem (s := stS) (t := changed stS) hc (mem_eq stS) le db⟩,
    same_view hc (mem_eq stS) rfl⟩

/-- Changing just the pending type preserves the V1 resume inputs on the
same PE, including observer quiet and the identity registers. Even the OS
maintenance conclusion and ReturnAs allow this outcome. An actual machine
resume cannot produce it. The run predicate is never assumed inhabited. -/
theorem pending_v1 (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (tid : Nat) (path : List UInt8) (fp : State → List Buffer) (runs : RealRun → Prop) :
    let features := featureAt stS.regs
    let D := V1.v1Deploy (linuxOS vvar vdso fa) path fp (V1Cfg.gb10Chip features)
      (V1Cfg.gb10Chip_agree features _)
      (fun _ _ _ hR hQ hC hE => V1Cfg.v1Maintains hR hQ hC hE) runs
    ∃ (pe : Fin gb10.peCount) (s : State),
      s = { stS with regs := Register.BTypeNext.set 1#2 stS.regs } ∧
      pe.val ∈ D.placement.cpus ∧ CoreMatches (gb10.core pe) stS.regs ∧
      D.chip.onCore pe.val stS ∧ D.observers.Quiet stS ∧ SysCfgR stS ∧
      linuxResumeInv stS (kW tid) tid ∧
      (linuxOS vvar vdso fa).ReturnAs (userSide stS) (kW tid) tid (.resume stS tid (kW tid)) ∧
      CoreMatches (gb10.core pe) s.regs ∧ D.chip.onCore pe.val s ∧ D.observers.Quiet s ∧
      userSide s = userSide stS ∧ linuxResumeInv s (kW tid) tid ∧
      (linuxOS vvar vdso fa).ReturnAs (userSide stS) (kW tid) tid (.resume s tid (kW tid)) ∧
      IsaWitness.Std.Release.OsMaintainedPremises s ∧
      Register.BTypeNext.get (seeReset s).regs = 1#2 ∧ ¬ SysCfgR s ∧
      ∀ (real : Type) [Sail.SailReal real] (u : State), ¬ Resume real u s := by
  intro features D
  obtain ⟨pe, cpu, sve, _⟩ := EntryPlatform.chipExample
  have placed : pe.val ∈ D.placement.cpus := List.mem_range.mpr pe.isLt
  obtain ⟨midr, revidr, feat⟩ := cpu
  have actual : CoreMatches (gb10.core pe) (changed stS).regs := ⟨midr, revidr, feat⟩
  have here : D.chip.onCore pe.val (changed stS) :=
    ⟨EntryPlatform.selectedMatch (s := changed stS) pe actual sve, (on_core pe.val).2⟩
  obtain ⟨inv, view⟩ := pending_inv tid
  have os := D.maintains _ _ _ inv pending_quiet ⟨pe.val, placed, here⟩ emu
  have noSig := fun sig => V1LaunchK.launchKFor_noDeliverable vvar vdso fa
    Evidence.Release.Export.LtbSealWitness.stS tid tid sig
  have good : (linuxOS vvar vdso fa).ReturnAs (userSide stS) (kW tid) tid
      (.resume stS tid (kW tid)) := .inl ⟨noSig, _, rfl, resume_inv_matched tid, rfl⟩
  have ret : (linuxOS vvar vdso fa).ReturnAs (userSide stS) (kW tid) tid
      (.resume (changed stS) tid (kW tid)) :=
    .inl ⟨noSig, _, view, inv, rfl⟩
  refine ⟨pe, changed stS, rfl, placed, ⟨midr, revidr, feat⟩, on_core _, quiet,
    initialized_system.2.2.1, resume_inv_matched tid, good, actual, here, pending_quiet, view, inv, ret, os, rfl, ?_, ?_⟩
  · intro sys
    have bad : (1#2 : BitVec 2) = 0#2 := sys.btypeNext
    cases bad
  · intro real inst u resume
    have bad : (1#2 : BitVec 2) = 0#2 :=
      IsaWitness.Release.Export.BtypeNextCycle.instructionExecute_ok_btypeNext
        (real := real) (u := u) (t := changed stS) resume.2.1
    cases bad

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
