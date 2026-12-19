/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.OtherCycleSyndrome
public import CertiFFI.Card.Execution.Proof.Entry.RetryInventory
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.EntryEndRegs
public import IsaWitness.Cycle.Export.UserStepConditions
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Ec
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.Cycle.Interface.UserEntry

/-! # User L2 (A40) The reported FP trap class from an actual exception receipt. -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Release
open IsaWitness.Std.Cycle.Proof
namespace CertiFFI.Card.Execution.Release.Export.Entry
set_option autoImplicit false

public theorem fpTrapClass [IsaWitness.ModelIface.ModelFacts.ForArch]
    [ec : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Ec.Facts]
    [feat : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Feat.Facts]
    {s u : State} {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64} {off : Int}
    (user : Debug.UserCtx s) (ha : ThisInstrA64 s.regs)
    (kind : rec.exceptype = .Exception_FPTrappedException) (levels : el = 1#2 ∨ el = 2#2)
    (ht : u.regs.PSTATE.EL = el) (receipt : Iesb.Receipt Iesb.entrySub el rec ret off s u) :
    fpTrapExit u := by
  obtain ⟨q, _, reads, _, _, _, _, esr, _⟩ := receipt
  have lower : s.regs.PSTATE.EL.toNat < el.toNat := by
    rw [user.el0]; rcases levels with rfl | rfl <;> decide
  have mode := feat.usingAArch32_false s user.aarch64 (by simp [user.aa64el0])
  have enc : s.regs.«__ThisInstrEnc» ≠ .__T16 := by
    unfold ThisInstrA64 at ha
    rw [ha]; intro h; cases h
  have cls := ec.exceptionClassLowerV2 .Exception_FPTrappedException 44 el s rfl lower mode enc
  have rep : reports rec = true := by simp [reports, kind] <;> decide
  obtain ⟨_, _, _, _, _, _, _, _, _, _, query, _⟩ := reads
  obtain ⟨_, ok, _⟩ := query rep
  have same : entryExc el rec q.nv2 = rec := by
    have ne : (Exception.Exception_FPTrappedException == Exception.Exception_NV2DataAbort) =
        false := by decide
    simp [entryExc, kind, ne]
  rw [same, kind] at ok
  obtain ⟨_, actual, _⟩ := cls
  rw [ok] at actual
  have hq : q.ec = (44 : Int) := by
    injection actual with eq
    exact congrArg Prod.fst eq
  have bank : Boundary.entryEsr u = u.regs.bank_BitVec_64 (esrOf el) := by
    unfold Boundary.entryEsr
    rw [ht]; rcases levels with rfl | rfl <;> rfl
  have code : ((Boundary.entryEsr u).toNat >>> 26) % 64 = 0x2C := by
    rw [bank, esr rep, esrValue_class, hq]
    decide
  unfold fpTrapExit
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat]
  exact code

end CertiFFI.Card.Execution.Release.Export.Entry
