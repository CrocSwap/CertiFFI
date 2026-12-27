/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Paired
public import CertiFFI.Card.Execution.Release.Export.SveEsr
public import IsaWitness.Release.Export.UserSveFar
public import IsaWitness.Release.Export.UserSveMatched
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3DataAbort

/-! What the kernel reads of a data abort of a scalar access after the whole cycle: the exception
class of a data abort and the address of the access. -/
public section
namespace CertiFFI.Card.Interrupt
open ArmFull ArmFull.Functions
open IsaWitness.Std (State)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.UserView IsaWitness.Std.Release IsaWitness.Std.Exception
open IsaWitness.Chip IsaWitness.Chip.GB10
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
  IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem AbortedAt.reported {s tE t : State} {c : Cfg} {acc : AccessDescriptor} {al : Bool}
    {va : BitVec 64} (h : AbortedAt s c acc al va tE) (chip : MatchesChipFull gb10 s.regs)
    (hend : SyncEnd tE t) :
    ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧
      t.regs.bank_BitVec_64 (Exception.farOf t.regs.PSTATE.EL) = va := by
  have sync : IsaWitness.ModelIface.Step.UserSyncEnd.Facts := IsaWitness.Export.UserSyncEnd.facts
  have ec : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Ec.Facts := inferInstance
  have feat : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Feat.Facts := inferInstance
  obtain ⟨-, gpr, ready, fr, ⟨fault, before, alt, _, _, shape, eqA, rb, _, bad⟩, proj⟩ := h
  have data : (fault.access.acctype == .AccessType_IFETCH) = false := by rw [eqA, gpr]; rfl
  have a64 : s.regs.«__ThisInstrEnc» ≠ .__T16 := by rw [fr.2]; intro e; cases e
  obtain ⟨lv, rec, entry, v, levels, kind, ereg, -, -, -, -, -, taken, run, tEL, receipt, -, -, idle,
    step⟩ := IsaWitness.ModelIface.Step.S3DataAbort.dataAbort_take_log s before va fault ready
      fr.1.1 fr.1.2.1 fr.1.2.2 a64 rb shape data
  rw [bad] at run
  cases run
  refine ⟨?_, IsaWitness.Std.SveV1.abortEndFar ready chip rb shape data bad idle hend.1⟩
  have el0 : s.regs.PSTATE.EL = 0#2 := ready.1.user.el0
  have nz : tE.regs.PSTATE.EL ≠ 0#2 := by rw [tEL]; rcases levels with rfl | rfl <;> decide
  have level : t.regs.PSTATE.EL = lv := hend.2.1.elPreserved.trans tEL
  have bank := (sync.projRegs_of_syncEnd hend idle step nz).2
  obtain ⟨q, _, reads, _, _, _, _, esr, _⟩ := receipt
  have rep : reports rec = true := by simp only [reports, kind]; rfl
  have low : entry.regs.PSTATE.EL.toNat < lv.toNat := by
    rw [ereg, el0]; rcases levels with rfl | rfl <;> decide
  have mode := feat.usingAArch32_false entry (by rw [ereg]; exact ready.1.user.aarch64)
    (by simp [ereg, ready.1.user.aa64el0])
  obtain ⟨_, actual, _⟩ := ec.exceptionClassLowerV2 .Exception_DataAbort 36 lv entry rfl low mode
    (by rw [ereg]; exact a64)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, query, _⟩ := reads
  obtain ⟨_, ok, _⟩ := query rep
  have same : entryExc lv rec q.nv2 = rec := by
    have ne : (Exception.Exception_DataAbort == Exception.Exception_NV2DataAbort) = false := by
      decide
    simp [entryExc, kind, ne]
  rw [same, kind, actual] at ok
  have code : q.ec = (36 : Int) := by
    injection ok with eq
    exact (congrArg Prod.fst eq).symm
  have sel : Boundary.entryEsr t = tE.regs.bank_BitVec_64 (esrOf lv) := by
    unfold Boundary.entryEsr
    rw [level, bank]
    rcases levels with rfl | rfl <;> rfl
  rw [sel, esr rep, esrValue_class, code]
  decide

end CertiFFI.Card.Interrupt
end
