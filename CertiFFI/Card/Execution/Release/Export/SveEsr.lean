/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FpTrapClass
public import IsaWitness.ModelIface.Step.Export.SveV1.M

public section
open IsaWitness
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Execution.Std.SveV1
open UserView Exception IsaWitness.Std.Release Cycle Cycle.Proof
set_option autoImplicit false

theorem abortEsr [IsaWitness.ModelIface.ModelFacts.ForArch]
    [ec : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Ec.Facts]
    [feat : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Feat.Facts]
    {x u : State} (phase : CycleExecReady x) (latch : ThisInstrA64 x.regs)
    (trace : AbortEntry x.regs u) :
    ((Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24 ∧
    ∃ (before : State) (rec : ExceptionRecord),
      before.regs = x.regs ∧ rec.exceptype = .Exception_DataAbort ∧
      Iesb.Receipt Iesb.entrySub u.regs.PSTATE.EL rec x.regs._PC 0 before u ∧
      (Boundary.entryEsr u).getLsbD 6 = rec.syndrome.getLsbD 6 := by
  obtain ⟨_, hook, s, rec, el, hr, log, kind, levels, _, ht, receipt⟩ := trace
  have regs : s.regs = x.regs := by cases log; exact hr
  have user := phase.1.user
  have ha : ThisInstrA64 s.regs := regs.symm ▸ latch
  refine ⟨?_, s, rec, regs, kind, ht.symm ▸ receipt, ?_⟩
  all_goals
    have bank : Boundary.entryEsr u = u.regs.bank_BitVec_64 (esrOf el) := by
      unfold Boundary.entryEsr
      rw [ht]; rcases levels with rfl | rfl <;> rfl
    obtain ⟨q, _, reads, _, _, _, _, esr, _⟩ := receipt
    have rep : reports rec = true := by simp only [reports, kind]; rfl
    rw [bank, esr rep]
  · have lower : s.regs.PSTATE.EL.toNat < el.toNat := by
      rw [regs, user.el0]; rcases levels with rfl | rfl <;> decide
    have mode := feat.usingAArch32_false s (by rw [regs]; exact user.aarch64)
      (by simp [regs, user.aa64el0])
    have enc : s.regs.«__ThisInstrEnc» ≠ .__T16 := by
      unfold ThisInstrA64 at ha
      rw [ha]; intro h; cases h
    have cls := ec.exceptionClassLowerV2 .Exception_DataAbort 36 el s rfl lower mode enc
    obtain ⟨_, _, _, _, _, _, _, _, _, _, query, _⟩ := reads
    obtain ⟨_, ok, _⟩ := query rep
    have same : entryExc el rec q.nv2 = rec := by
      have ne : (Exception.Exception_DataAbort == Exception.Exception_NV2DataAbort) =
          false := by decide
      simp [entryExc, kind, ne]
    rw [same, kind] at ok
    obtain ⟨_, actual, _⟩ := cls
    rw [ok] at actual
    have hq : q.ec = (36 : Int) := by
      injection actual with eq
      exact congrArg Prod.fst eq
    rw [esrValue_class, hq]
    decide
  · simp only [esrValue, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
      show 6 < 64 by decide, show 6 < 25 by decide, decide_true, Bool.true_and, ite_true]

theorem abortEndEsr [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Ec.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Feat.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    {s t final : State} (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (trace : AbortEntry s.regs t) (idle : Register.SPESampleInFlight.get t.regs = false)
    (branch : t.regs.__BranchTaken = true) (done : userEnd t = .ok () final) :
    ((Boundary.entryEsr final).toNat >>> 26) % 64 = 0x24 ∧
    ∃ (before : State) (rec : ExceptionRecord),
      before.regs = s.regs ∧ rec.exceptype = .Exception_DataAbort ∧
      Iesb.Receipt Iesb.entrySub final.regs.PSTATE.EL rec s.regs._PC 0 before t ∧
      (Boundary.entryEsr final).getLsbD 6 = rec.syndrome.getLsbD 6 := by
  rw [takenEsr idle branch done, (takenBank idle branch done).2.1]
  exact abortEsr phase latch trace

end CertiFFI.Card.Execution.Std.SveV1
