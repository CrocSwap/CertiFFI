/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferMaintainedWitness
public import CertiFFI.Card.Rules.Release.Export.QuietOff

open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config)
open IsaWitness.Release.TwoRun.DataBackedFrame (dataMemoryBacked_of_cfg_mem)
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Translate modelFacts_ForArch modelFacts_Model_LocFrame_Restore step_S3MemHelpers step_StepFacts)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.DebugOffAgree
open IsaWitness.Release.Export.SveV1Closed
open OSWitness.Contract OSWitness.Linux OSWitness.Standard OSWitness.Machine OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessM
open CertiFFI.Programs.Signer.Function.Deploy
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 30000
attribute [local instance] modelFacts_ForArch step_StepFacts arch_ArchFacts_Debug_Config
  arch_ArchFacts_Translate step_S3MemHelpers modelFacts_Model_LocFrame_Restore

open CertiFFI.Card.Rules.Release.Export

private def changed (n : BitVec 2) (e : ArmFull.__InstrEnc) (b : ArmFull.BranchType)
    (s : State) : State :=
  { s with regs := { s.regs with BTypeNext := n, «__ThisInstrEnc» := e, Branchtypetaken := b } }

variable (n : BitVec 2) (e : ArmFull.__InstrEnc) (b : ArmFull.BranchType)

private theorem mem_eq (s : State) : (changed n e b s).mem = s.mem := rfl

private def separate (l : Loc) : Prop :=
  LocAlg.overlap l (.field .BTypeNext) = false ∧
  LocAlg.overlap l (.field .__ThisInstrEnc) = false ∧
  LocAlg.overlap l (.field .Branchtypetaken) = false

private theorem stable (s : State) (l : Loc) (h : separate l) :
    l.copy s.regs (changed n e b s).regs = (changed n e b s).regs := by
  let r := (changed n e b s).regs
  let a := (Loc.field .BTypeNext).copy r s.regs
  let z := (Loc.field .__ThisInstrEnc).copy r a
  change l.copy s.regs ((Loc.field .Branchtypetaken).copy r z) = _
  rw [LocAlg.copy_comm _ _ h.2.2]
  unfold z
  rw [LocAlg.copy_comm _ _ h.2.1]
  unfold a
  rw [LocAlg.copy_comm _ _ h.1, LocAlg.copy_self]
  rfl

private theorem changed_debug {s : State} (h : Debug.Off s) : Debug.Off (changed n e b s) := by
  refine debugOff_of_agree h rfl rfl rfl ?_ rfl rfl rfl
  have hd : ∀ l ∈ debugOffLocs, separate l := by unfold separate; decide +kernel
  exact fun l hl => stable n e b s l (hd l hl)

private theorem changed_quiet : V1.v1Observers.Quiet (changed n e b stS) := by
  refine ⟨fun _ => maintained.noStep, fun _ _ => changed_debug n e b maintained.debugOff,
    fun _ => maintained.pmuUserOff, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> rfl
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  · intro a ha
    have kept := quiet.2.2.2.2.2 rfl a ha
    simp only [kernelMaintainedCfgAtoms, List.take_succ_cons, List.take_zero, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact kept

set_option maxHeartbeats 2000000 in
private theorem changed_inv (tid : Nat) :
    linuxResumeInv (changed n e b stS) (kW tid) tid ∧ userSide (changed n e b stS) = userSide stS := by
  have hc : ∀ va, Translate.cfgAt (changed n e b stS) va = Translate.cfgAt stS va :=
    IsaWitness.Release.Export.WalkCongr.cfgAt_eq_of_walkRegsEq_closed
      ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨base, _, keys, cfg, db⟩ := resume_inv_matched tid
  have hd : ∀ l ∈ IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs, separate l := by
    unfold separate
    decide +kernel
  have le := IsaWitness.Release.Export.S3RebuildMem.littleEndian_of_agree (a := stS) (b := changed n e b stS)
    (fun l hl => stable n e b stS l (hd l hl))
    ⟨base.1, base.2.1, chip.noAArch32Above, chip.aa64el0⟩
    ⟨base.1, base.2.1, chip.noAArch32Above, chip.aa64el0⟩ db.littleEndian
  exact ⟨⟨base, fun _ _ _ => ⟨V1LaunchK.fullRegion, rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl⟩, keys,
    ⟨cfg.edscrNonDebug, cfg.mair, cfg.e0pd1,
      IsaWitness.Release.Export.S3RebuildCfg.noAlignCheck_of_agree (a := stS) (b := changed n e b stS)
        (fun l hl => stable n e b stS l (hd l hl)) base.1 chip.noAArch32Above
        ⟨0, db.cfg 0⟩ cfg.noAlignCheck⟩,
    dataMemoryBacked_of_cfg_mem (s := stS) (t := changed n e b stS) hc (mem_eq n e b stS) le db⟩,
    same_view hc (mem_eq n e b stS) rfl⟩

/-- At this matched V1 model endpoint the local OS conditions admit every
combination of the pending type, last encoding and branch tag. The same
PE, kernel and user view work for all three single-field mutations. -/
theorem return_fields (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (tid : Nat) (path : List UInt8) (fp : State → List Buffer) (runs : RealRun → Prop) :
    let features := featureAt stS.regs
    let D := V1.v1Deploy (linuxOS vvar vdso fa) path fp (V1Cfg.gb10Chip features)
      (V1Cfg.gb10Chip_agree features _)
      (fun _ _ _ hR hQ hC hE => V1Cfg.v1Maintains hR hQ hC hE) runs
    ∃ pe : Fin gb10.peCount,
    ∀ (n : BitVec 2) (e : ArmFull.__InstrEnc) (b : ArmFull.BranchType), ∃ s : State,
      s = { stS with regs :=
        { stS.regs with BTypeNext := n, «__ThisInstrEnc» := e, Branchtypetaken := b } } ∧
      pe.val ∈ D.placement.cpus ∧ CoreMatches (gb10.core pe) stS.regs ∧
      D.chip.onCore pe.val stS ∧ D.observers.Quiet stS ∧ SysCfgR stS ∧
      linuxResumeInv stS (kW tid) tid ∧
      (linuxOS vvar vdso fa).ReturnAs (userSide stS) (kW tid) tid (.resume stS tid (kW tid)) ∧
      CoreMatches (gb10.core pe) s.regs ∧ D.chip.onCore pe.val s ∧ D.observers.Quiet s ∧
      userSide s = userSide stS ∧ linuxResumeInv s (kW tid) tid ∧
      (linuxOS vvar vdso fa).ReturnAs (userSide stS) (kW tid) tid (.resume s tid (kW tid)) ∧
      IsaWitness.Std.Release.OsMaintainedPremises s ∧
      (SysCfgR s → n = 0#2 ∧ e ≠ .__T16 ∧ b ≠ .BranchType_RESET) ∧
      (∀ (real : Type) [Sail.SailReal real] (u : State), Resume real u s → n = 0#2) := by
  intro features D
  obtain ⟨pe, cpu, sve, _⟩ := EntryPlatform.chipExample
  have placed : pe.val ∈ D.placement.cpus := List.mem_range.mpr pe.isLt
  obtain ⟨midr, revidr, feat⟩ := cpu
  refine ⟨pe, ?_⟩
  intro n e b
  have actual : CoreMatches (gb10.core pe) (changed n e b stS).regs := ⟨midr, revidr, feat⟩
  have here : D.chip.onCore pe.val (changed n e b stS) :=
    ⟨EntryPlatform.selectedMatch (s := changed n e b stS) pe actual sve, (on_core pe.val).2⟩
  obtain ⟨inv, view⟩ := changed_inv n e b tid
  have os := D.maintains _ _ _ inv (changed_quiet n e b) ⟨pe.val, placed, here⟩ emu
  have noSig := fun sig => V1LaunchK.launchKFor_noDeliverable vvar vdso fa
    Evidence.Release.Export.LtbSealWitness.stS tid tid sig
  have good : (linuxOS vvar vdso fa).ReturnAs (userSide stS) (kW tid) tid
      (.resume stS tid (kW tid)) := .inl ⟨noSig, _, rfl, resume_inv_matched tid, rfl⟩
  have ret : (linuxOS vvar vdso fa).ReturnAs (userSide stS) (kW tid) tid
      (.resume (changed n e b stS) tid (kW tid)) :=
    .inl ⟨noSig, _, view, inv, rfl⟩
  refine ⟨changed n e b stS, rfl, placed, ⟨midr, revidr, feat⟩, on_core _, quiet,
    initialized_system.2.2.1, resume_inv_matched tid, good, actual, here,
    changed_quiet n e b, view, inv, ret, os, ?_, ?_⟩
  · exact fun sys => ⟨sys.btypeNext, sys.a64, sys.run.hnoReset⟩
  · intro real inst u resume
    exact IsaWitness.Release.Export.BtypeNextCycle.instructionExecute_ok_btypeNext
      (real := real) (u := u) (t := changed n e b stS) resume.2.1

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
  obtain ⟨pe, all⟩ := return_fields vvar vdso fa tid path fp runs
  obtain ⟨s, eq, placed, cpu, here, q, sys, inv, good, cpu', here', q', view,
    inv', ret, os, necessary, machine⟩ :=
    all 1#2 stS.regs.«__ThisInstrEnc» stS.regs.Branchtypetaken
  subst s
  exact ⟨pe, _, rfl, placed, cpu, here, q, sys, inv, good, cpu', here', q', view,
    inv', ret, os, rfl, fun h => absurd (necessary h).1 (by decide),
    fun real _ u h => absurd (machine real u h) (by decide)⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
