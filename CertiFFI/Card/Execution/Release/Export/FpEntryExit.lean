/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.CycleEpilogue
public import CertiFFI.Card.Execution.Release.Export.FpLower
public import CertiFFI.Card.Execution.Release.Export.FpTrapClass
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import CertiFFI.Card.Execution.Proof.ProjOfExec
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection
public import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
public import IsaWitness.ModelIface.Step.Export.UserFpEpilogue

/-! The exception receipt for an FP trap preserves the faulting PC and all V registers. -/

open IsaWitness.Release.Export.UserAccess
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Forms.Impl.Forms.ScalarFP IsaWitness.ModelIface.Step.Export.UserFp
namespace CertiFFI.Card.Execution.Release.Export.Access
set_option autoImplicit false
public section

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Ec.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Feat.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]

theorem fpEntryExit {x s t : State} {el : BitVec 2} {rec : ExceptionRecord} {e : exception}
    (h : ExecW x s) (kind : rec.exceptype = .Exception_FPTrappedException)
    (levels : el = EL1 ∨ el = EL2) (enabled : el = EL2 → SimdAccess.el2At s.regs = true)
    (run : AArch64_TakeException el rec s.regs._PC 0 s = .error (.User e) t) :
    e = .Error_ExceptionTaken () ∧ CycleEpilogueReady t ∧ fpTrapExit t ∧
      ProjRegsFP (projRegs s) (projRegs t) := by
  have user := h.1.1.user
  have sync := h.2.1.1
  have route := fun he => routed h.1 (enabled he)
  obtain ⟨taken, receipt, low⟩ := routedEntry user h.1.1.off sync.1.2.2.2.2.1 sync.2.1
    levels route run
  have ep : CycleEpilogueReady t := by
    obtain ⟨idle, step⟩ := (cycleEpilogueReady_iff t).1 (epilogue h.1 receipt levels route)
    exact ⟨idle, fun hss => (cycleEndRouting_iff t).1 (step hss)⟩
  have ht : t.regs.PSTATE.EL = el := by
    obtain ⟨_, _, _, _, _, ps, _⟩ := receipt
    simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]

  refine ⟨taken, ep, CertiFFI.Card.Execution.Release.Export.Entry.fpTrapClass user h.2.1.2 kind levels ht receipt, ?_⟩
  have he : el = 1#2 ∨ el = 2#2 ∨ el = 3#2 := levels.imp_right Or.inl
  have hr := receipt
  obtain ⟨_, _, _, _, _, _, _, _, fp, _⟩ := hr
  have kept := entryKept_of_receipt (extra := []) (s := s.regs) (t := t.regs)
    he rfl (by simpa only [List.append_nil] using fp)
  have eq := projRegs_of_receipt (sub := Iesb.entrySub) (rec := rec) (ret := s.regs._PC)
    (off := 0) (s := s) (M := fun a b => b.mem = a.mem ∧ b.tags = a.tags)
    user.el0 user.aarch64 he ht receipt kept low
  rw [eq, IsaWitness.Cycle.Proof.User.projRegs_pc_el0 user.el0]
  exact projRegsFP_refl _

end
end CertiFFI.Card.Execution.Release.Export.Access
