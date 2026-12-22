/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Entry.Internal.InterruptSError
public import CertiFFI.Card.Execution.Release.Export.SveObserver
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.SveV1.C.Body
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.SveV1.C.Mid
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved

import IsaWitness.ModelIface.Step.Export.HalfA4
public section
open CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 Exception.SvcDecode Exception.Iesb Exception
set_option autoImplicit false
attribute [local instance] stepSupplier

theorem preempted {real : Type} [SailReal real]
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (absent : cycleA64Word s = none) :
    final.regs.PSTATE.EL ≠ EL0 ∧ BttNotReset final.regs ∧
    ∃ (el : BitVec 2) (rec : ExceptionRecord) (off : Int) (cls : ExceptionClass),
      (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧
      cls = ExceptionClass.ofException rec.exceptype ∧
      (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧
      final.regs.PSTATE.EL = el ∧
      Exception.Iesb.Receipt { entrySub with spe := entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
        el rec s.regs._PC off s final ∧
      Exception.reportsFar rec.exceptype = false ∧
      (Register._EDSCR.get final.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
  obtain ⟨req, t, _, taken, actual⟩ := (observedNone real H matched aligned view).mp absent
  rw [ok] at actual
  cases actual
  have kept := a64PendingInterrupts_btt H.execReady.1.user H.hnoReset H.syncCfg.2.1 taken
  have receipt := pollReceipt H matched taken
  refine ⟨?_, kept, receipt⟩
  obtain ⟨_, _, _, _, _, _, levels, target, _⟩ := receipt
  rw [target]
  rcases levels with rfl | rfl | rfl <;> decide

theorem interruptReturn {real : Type} [SailReal real]
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (absent : cycleA64Word s = none) :
    final.regs.PSTATE.EL ≠ EL0 ∧ BttNotReset final.regs ∧
    final.regs.bank_BitVec_64 (elrOf final.regs.PSTATE.EL) = s.regs._PC ∧
    ∃ (rec : ExceptionRecord) (off : Int) (cls : ExceptionClass) (q : EntryQ) (d : EntryDraws),
      (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧
      cls = ExceptionClass.ofException rec.exceptype ∧
      q.Reads final.regs.PSTATE.EL rec off s ∧ final.regs._PC = q.pc ∧
      final.regs.bank_BitVec_64 (spsrOf final.regs.PSTATE.EL) = entrySpsr q rec d ∧
      Exception.reportsFar rec.exceptype = false := by
  obtain ⟨ne,reset,el,rec,off,cls,kind,eq,_,target,receipt,far,_⟩ :=
    preempted H matched aligned view ok absent
  obtain ⟨q,d,reads,saved,ps,_,pc,_⟩ := receipt
  refine ⟨ne,reset,?_,rec,off,cls,q,d,kind,eq,?_,pc,?_,far⟩ <;> rw [target] <;> assumption

end CertiFFI.Card.Execution.Std.SveV1
