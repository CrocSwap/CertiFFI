/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Agreement
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.Phases

/-! The user registers after two instruction ends are equal when the two
states before the ends agree on the user locations and on what the end
reads. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Retire
open OSWitness.Machine
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts (agree_trans agree_symm)
set_option autoImplicit false
set_option maxRecDepth 20000

/-- The user locations that the end of an instruction does not write. -/
inductive Kept : Loc → Prop where
  | gpr (i : Fin 31) : Kept (.gpr i)
  | sp : Kept (.field .SP_EL0)
  | flags : Kept .nzcv
  | dit : Kept (.pstate .DIT)
  | ssbs : Kept (.pstate .SSBS)
  | il : Kept (.pstate .IL)
  | vlow (i : Fin 32) : Kept (.vlow i)
  | fpcr : Kept (.field .FPCR)
  | fpsr : Kept (.field .FPSR)
  | tls : Kept (.bBitVec_64 .TPIDR_EL0)
  | tlsRO : Kept (.bBitVec_64 .TPIDRRO_EL0)

theorem Kept.off {l : Loc} (k : Kept l) :
    ∀ y ∈ IsaWitness.Std.Cycle.InstrFrame.endFp, y.overlaps l = false := by
  cases k <;> simp [IsaWitness.Std.Cycle.InstrFrame.endFp, CycleAmbient,
    IsaWitness.ModelIface.Step.UserEndFrame.userEndFp, Loc.overlaps]

theorem low (d s : BitVec 2048) :
    ((d &&& ~~~vlowMask) ||| (s &&& vlowMask)).extractLsb' 0 128 = s.extractLsb' 0 128 := by
  ext j hj
  have lt : j < 2048 := by omega
  have m : vlowMask.getLsbD j = true := by
    show ((BitVec.allOnes 128).setWidth 2048).getLsbD j = true
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
    simp [hj, lt]
  simp only [BitVec.getElem_extractLsb', Nat.zero_add, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, m]
  simp

theorem sameUser {r v : State} (el : r.regs.PSTATE.EL = 0#2) (el' : v.regs.PSTATE.EL = 0#2)
    (kept : ∀ l, Kept l → Agree [l] r.regs v.regs)
    (pc : r.regs._PC = v.regs._PC) (bt : r.regs.PSTATE.BTYPE = v.regs.PSTATE.BTYPE) :
    userRegs r = userRegs v := by
  have at1 : ∀ l, Kept l → l.copy r.regs v.regs = v.regs :=
    fun l k => kept l k l (List.mem_singleton_self l)
  have sp := congrArg (·.SP_EL0) (at1 _ .sp)
  have n := congrArg (·.PSTATE.N) (at1 _ .flags)
  have z := congrArg (·.PSTATE.Z) (at1 _ .flags)
  have c := congrArg (·.PSTATE.C) (at1 _ .flags)
  have vf := congrArg (·.PSTATE.V) (at1 _ .flags)
  have dit := congrArg (·.PSTATE.DIT) (at1 _ .dit)
  have ssbs := congrArg (·.PSTATE.SSBS) (at1 _ .ssbs)
  have il := congrArg (·.PSTATE.IL) (at1 _ .il)
  have fpcr := congrArg (·.FPCR) (at1 _ .fpcr)
  have fpsr := congrArg (·.FPSR) (at1 _ .fpsr)
  have tls := congrArg (·.bank_BitVec_64 .TPIDR_EL0) (at1 _ .tls)
  have tlsRO := congrArg (·.bank_BitVec_64 .TPIDRRO_EL0) (at1 _ .tlsRO)
  have gpr : ∀ i : Fin 31, r.regs.gpr[i] = v.regs.gpr[i] := fun i => by
    have h := congrArg (·.gpr[i]) (at1 _ (.gpr i))
    simpa [Loc.copy] using h
  have vl : ∀ i : Fin 32, (r.regs._Z[i]).extractLsb' 0 128 = (v.regs._Z[i]).extractLsb' 0 128 :=
    fun i => by
    have h := congrArg (fun x => (x._Z[i]).extractLsb' 0 128) (at1 _ (.vlow i))
    simp only [Loc.copy, Fin.getElem_fin, Vector.getElem_set_self, low] at h
    exact h
  simp only [Loc.copy, PField.get, PField.set, RegMap.set] at sp n z c vf dit ssbs il fpcr fpsr tls tlsRO
  simp only [userRegs, UserView.projRegs, el, el', beq_self_eq_true, ↓reduceIte,
    OSWitness.Machine.UserRegs.mk.injEq, UserView.UserRegs.mk.injEq]
  simp at tls tlsRO
  exact ⟨⟨pc, sp, funext gpr, funext vl, fpcr, fpsr, tls, tlsRO, n, z, c, vf⟩, dit, ssbs, bt, il⟩

/-- Two instruction ends from states that agree on the kept user locations
and on what the end reads give equal user registers. `plain` excludes the
words with bits 31:12 equal to 0xD69F0, whose end does not set the branch
type from the pending one. -/
theorem retired {b r z v : State} {w : BitVec 32}
    (refEnd : IsaWitness.Std.Cycle.EndOfInstructionPost b r)
    (actEnd : IsaWitness.Std.Cycle.EndOfInstructionPost z v)
    (refKeep : ∀ l, Kept l → Agree [l] b.regs r.regs)
    (actKeep : ∀ l, Kept l → Agree [l] z.regs v.regs)
    (same : ∀ l, Kept l → Agree [l] b.regs z.regs)
    (el : b.regs.PSTATE.EL = 0#2) (el' : z.regs.PSTATE.EL = 0#2)
    (pc : b.regs._PC = z.regs._PC)
    (taken : Register.__BranchTaken.get b.regs = Register.__BranchTaken.get z.regs)
    (next : Register.BTypeNext.get b.regs = Register.BTypeNext.get z.regs)
    (wordRef : Register.__ThisInstr.get b.regs = w)
    (wordAct : Register.__ThisInstr.get z.regs = w)
    (plain : w.extractLsb' 12 20 ≠ 0b11010110100111110000#20) :
    userRegs r = userRegs v ∧ r.mem = b.mem ∧ v.mem = z.mem := by
  refine ⟨sameUser (refEnd.elPreserved.trans el) (actEnd.elPreserved.trans el')
    (fun l k => agree_trans (agree_symm (refKeep l k)) (agree_trans (same l k) (actKeep l k)))
    ?_ ?_, refEnd.memPreserved, actEnd.memPreserved⟩
  · rw [refEnd.pcAdvance, actEnd.pcAdvance, taken, pc]
  · rw [refEnd.btypeUpdate (by rw [wordRef]; exact plain),
      actEnd.btypeUpdate (by rw [wordAct]; exact plain), next]

/-- The actual instruction end, in the shape the end-of-cycle fact gives it. -/
def Finished (z : State) : Prop :=
  ∃ u v, (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) z = .ok () u ∧ userEnd u = .ok () v ∧
    IsaWitness.Std.Cycle.EndOfInstructionPost z v ∧ v.regs.PSTATE.EL = 0#2 ∧
    ∀ l : Loc, (∀ y ∈ IsaWitness.Std.Cycle.InstrFrame.endFp, y.overlaps l = false) →
      Agree [l] z.regs v.regs

/-- The actual run retires to the user registers of the reference end. -/
theorem finished {b r z : State} {w : BitVec 32}
    (refEnd : IsaWitness.Std.Cycle.EndOfInstructionPost b r)
    (refKeep : ∀ l : Loc, (∀ y ∈ IsaWitness.Std.Cycle.InstrFrame.endFp, y.overlaps l = false) →
      Agree [l] b.regs r.regs)
    (act : Finished z)
    (same : ∀ l, Kept l → Agree [l] b.regs z.regs)
    (el : b.regs.PSTATE.EL = 0#2) (el' : z.regs.PSTATE.EL = 0#2)
    (pc : b.regs._PC = z.regs._PC)
    (taken : Register.__BranchTaken.get b.regs = Register.__BranchTaken.get z.regs)
    (next : Register.BTypeNext.get b.regs = Register.BTypeNext.get z.regs)
    (wordRef : Register.__ThisInstr.get b.regs = w)
    (wordAct : Register.__ThisInstr.get z.regs = w)
    (plain : w.extractLsb' 12 20 ≠ 0b11010110100111110000#20) :
    ∃ u v, (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) z = .ok () u ∧ userEnd u = .ok () v ∧
      v.regs.PSTATE.EL = 0#2 ∧ userRegs r = userRegs v ∧ r.mem = b.mem ∧ v.mem = z.mem ∧
      IsaWitness.Std.Cycle.EndOfInstructionPost z v ∧
      ∀ l : Loc, (∀ y ∈ IsaWitness.Std.Cycle.InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] z.regs v.regs := by
  obtain ⟨u, v, ev, done, post, low, frame⟩ := act
  obtain ⟨regs, m, m'⟩ := retired refEnd post (fun l k => refKeep l k.off)
    (fun l k => frame l k.off) same el el' pc taken next wordRef wordAct plain
  exact ⟨u, v, ev, done, low, regs, m, m', post, frame⟩

end CertiFFI.Card.Interrupt.Retire
end
