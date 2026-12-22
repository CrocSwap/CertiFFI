/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Export.InstructionFacts.P.Kit.Memory.Internal.MpamEL0
public import CertiFFI.Card.Execution.Release.Export.DirectExit
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.UserSystemTrap128

/-! # User Lane L5C (`#200` `SystemTrapProjection`): ELR, low Z and projected regs at system traps -/

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.ModelIface.Step.Export.UserFp
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.ModelIface.Step.Export.UserSystemTrap128

namespace CertiFFI.Card.Execution.Release.Export.SystemTrapProj
set_option autoImplicit false
set_option maxHeartbeats 800000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

/-- Recover target EL, saved ELR, low 128 bits of Z, projected registers, epilogue readiness,
and post-`SyncEnd` projected registers from any `AArch64_TakeException` at the faulting PC. -/
theorem faultingPC_projection {s before t : State} {el : BitVec 2} {rec : ExceptionRecord}
    (ready : CycleExecReady s) (sync : CycleSynchronousEntryConfig s.regs)
    (same : Drive.Same s before) (lvl : el = EL1 ∨ el = EL2 ∨ el = EL3)
    (avail : haveEL s.regs el = true) (on2 : el = EL2 → (el2Enabled s).1 = true)
    (tr : AArch64_TakeException el rec s.regs._PC 0 before =
      .error (.User (.Error_ExceptionTaken ())) t) :
    t.regs.PSTATE.EL = el ∧ t.regs.bank_BitVec_64 (elrOf el) = s.regs._PC ∧
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
    projRegs t = projRegs s ∧ CycleEpilogueReady t ∧
    ∀ u, SyncEnd t u → projRegs u = projRegs s := by
  have nz : el ≠ EL0 := by rcases lvl with rfl | rfl | rfl <;> decide
  have user := ready.1.user
  have hregs := same.1
  have ctx := Decode.exceptionEntry_ctx_of_available s before same user
    (S4Proofs.HaltedOff.haltedAt_of_off ready.1.off) sync.1.2.2.2.2.1 sync.2.1 el nz avail on2
  have quiet := IsaWitness.ModelIface.Arch.S3El3Traps.catchQuiet_of_off s before ready.1.off same
  have obs := ((IsaWitness.Std.Exception.Iesb.takeException_observed
    el rec s.regs._PC 0 before ctx quiet).2 _ t tr).2
  have enAt : el = EL2 → SimdAccess.el2At before.regs = true := fun h2 => by
    have en := (IsaWitness.Std.Exception.el2Enabled_congr s before hregs
      user.noAArch32Above.2.2).trans (on2 h2)
    have actual : EL2Enabled () before = .ok true (el2Enabled before).2 := by
      rw [IsaWitness.Std.Regime.el2Enabled_run, en]
    have known := IsaWitness.Std.Mem.el2_run before.regs (hregs.symm ▸ user.noAArch32Above)
      (hregs.symm ▸ user.aa64el0) before rfl
    exact (EStateM.Result.ok.inj (known.symm.trans actual)).1
  have ep0 : StepInt.CycleEpilogueReady t :=
    entry_epilogue_ready_at obs lvl (hregs.symm ▸ ready.2.1) (hregs.symm ▸ ready.2.2.1)
      (hregs.symm ▸ ready.2.2.2) (hregs.symm ▸ user.noAArch32Above) (hregs.symm ▸ user.aa64el0)
      enAt (hregs.symm ▸ ready.1.off.mdscr.1) (hregs.symm ▸ ready.1.off.speIdle)
  have ep : CycleEpilogueReady t := by
    obtain ⟨idle, step⟩ := (cycleEpilogueReady_iff t).1 ep0
    exact ⟨idle, fun hss => (cycleEndRouting_iff t).1 (step hss)⟩
  have lowB := takeException_vlow_iesb el rec s.regs._PC 0 before ctx quiet _ t tr
  have low : ∀ i : Fin 32,
      (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128 :=
    fun i => by rw [lowB i, hregs]
  have hr := obs
  obtain ⟨_, _, _, saved, _, ps, _, _, fp, _⟩ := hr
  have ht : t.regs.PSTATE.EL = el := by
    simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
  have kept := entryKept_of_receipt (extra := []) (s := before.regs) (t := t.regs)
    lvl rfl (by simpa only [List.append_nil] using fp)
  have eq := projRegs_of_receipt (sub := Iesb.entrySub) (rec := rec) (ret := s.regs._PC)
    (off := 0) (s := before) (M := fun a b => b.mem = a.mem ∧ b.tags = a.tags)
    (hregs.symm ▸ user.el0) (hregs.symm ▸ user.aarch64) lvl ht obs kept lowB
  have hpc : before.regs._PC = s.regs._PC := by rw [hregs]
  have proj : projRegs t = projRegs s := by
    rw [eq, ← hpc, IsaWitness.Cycle.Proof.User.projRegs_pc_el0 (hregs.symm ▸ user.el0),
      projRegs_congr hregs]
  have hSE : IsaWitness.ModelIface.Step.UserSyncEnd.Facts := inferInstance
  exact ⟨ht, saved, low, proj, ep, fun u post =>
    (hSE.projRegs_of_syncEnd post ep.1 ep.2 (by rw [ht]; exact nz)).1.trans proj⟩

/-- Recover return PC, low Z and projected registers at `AArch64_SystemAccessTrap` from EL0
for all four system-trap classes (`ec ∈ {20, 0, 7, 24}`) and all upper ELs (`EL1, EL2, EL3`). -/
theorem systemTrap_projection {x s t : State} {el : BitVec 2} {ec : Int}
    (h : ExecW x s) (lvl : el = EL1 ∨ el = EL2 ∨ el = EL3)
    (avail : haveEL s.regs el = true) (on2 : el = EL2 → (el2Enabled s).1 = true)
    (supported : ec = 20 ∨ ec = 0 ∨ ec = 7 ∨ ec = 24)
    (tr : AArch64_SystemAccessTrap el ec s = .error (.User (.Error_ExceptionTaken ())) t) :
    t.regs.PSTATE.EL = el ∧ t.regs.bank_BitVec_64 (elrOf el) = s.regs._PC ∧
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
    projRegs t = projRegs s ∧ CycleEpilogueReady t ∧
    ∀ u, SyncEnd t u → projRegs u = projRegs s := by
  have nz : el ≠ EL0 := by rcases lvl with rfl | rfl | rfl <;> decide
  have user := h.1.1.user
  rcases supported with rfl | base
  · obtain ⟨_, _, ⟨_, _, _, rfl⟩, same, route⟩ := systemTrap128_handoff el s user.el0 nz avail
    exact faultingPC_projection h.1 h.2.1.1 same lvl avail on2 (route.symm.trans tr)
  · obtain ⟨_, _, ⟨_, _, _, rfl⟩, same, route⟩ :=
      systemTrapClasses_handoff el ec s user.el0 nz avail user.aarch64 user.aa64el0 base
    exact faultingPC_projection h.1 h.2.1.1 same lvl avail on2 (route.symm.trans tr)

end CertiFFI.Card.Execution.Release.Export.SystemTrapProj
end
