/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SystemTrapProj
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Step.Export.UserSys
import IsaWitness.ModelIface.Step.Export.UserSystemTrap128
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags

public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.ModelIface.Step.Export.UserSystemTrap128
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open CertiFFI.Card.Execution.Release.Export.SystemTrapProj
namespace CertiFFI.Card.Execution.Release.Export.SysTrapPC
set_option autoImplicit false
set_option maxHeartbeats 800000
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

/-- EL0 system-access traps save the faulting PC and write the ESR computed from
the actual exception record and the entry queries. No dispatch premise is needed. -/
theorem sysTrapPC {x s : State} {el : BitVec 2} {ec : Int}
    (h : ExecW x s)
    (route : el = EL1 ∨ (el = EL2 ∧ (el2Enabled s).1 = true))
    (supported : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    ∃ (t entry : State) (rec : ExceptionRecord) (q : EntryQ),
      AArch64_SystemAccessTrap el ec s = .error (.User (.Error_ExceptionTaken ())) t ∧
      Drive.Same s entry ∧ AArch64_TakeException el rec s.regs._PC 0 entry =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      t.regs.PSTATE.EL = el ∧ t.regs.bank_BitVec_64 (elrOf el) = s.regs._PC ∧
      q.Reads el rec 0 entry ∧ reports rec = true ∧
      t.regs.bank_BitVec_64 (esrOf el) = esrValue q rec ∧
      projRegs t = projRegs s ∧ CycleEpilogueReady t ∧
      ∀ u, SyncEnd t u → projRegs u = projRegs s := by
  have user := h.1.1.user
  have frame := h.2.1
  obtain ⟨_,_,t,_,_,_,_,_,run,_⟩ := IsaWitness.ModelIface.Step.UserSys.Facts.sys_take s h.1
    frame.1.1 frame.1.2.1 frame.2 el ec route supported
  have lvl : el = EL1 ∨ el = EL2 ∨ el = EL3 := route.imp_right fun r => .inl r.1
  have nz : el ≠ EL0 := by rcases lvl with rfl | rfl | rfl <;> decide
  have on2 : el = EL2 → (el2Enabled s).1 = true := by
    rcases route with rfl | ⟨_,on⟩
    · intro e; cases e
    · exact fun _ => on
  have avail : haveEL s.regs el = true := by
    rcases route with rfl | ⟨rfl,on⟩
    · rfl
    · cases a : haveEL s.regs EL2
      · simp [el2Enabled, a] at on
      · rfl
  obtain ⟨_,entry,⟨rec,kind,_,rfl⟩,same,path⟩ :=
    systemTrapClasses_handoff el ec s user.el0 nz avail user.aarch64 user.aa64el0 supported
  have take := path.symm.trans run
  have sync := h.2.1.1
  have ctx := Decode.exceptionEntry_ctx_of_available s entry same user
    (S4Proofs.HaltedOff.haltedAt_of_off h.1.1.off) sync.1.2.2.2.2.1 sync.2.1 el nz avail on2
  have quiet := IsaWitness.ModelIface.Arch.S3El3Traps.catchQuiet_of_off s entry h.1.1.off same
  obtain ⟨q,_,reads,saved,_,_,_,esr,_⟩ :=
    ((IsaWitness.Std.Exception.Iesb.takeException_observed el rec s.regs._PC 0 entry ctx
      quiet).2 _ t take).2
  have report : reports rec = true := by
    unfold reports
    rcases kind with e | e | e <;> rw [e] <;> rfl
  obtain ⟨target,_,_,proj,ready,post⟩ :=
    faultingPC_projection h.1 sync same lvl avail on2 take
  exact ⟨t,entry,rec,q,run,same,take,target,saved,reads,report,esr report,proj,ready,post⟩

end CertiFFI.Card.Execution.Release.Export.SysTrapPC
