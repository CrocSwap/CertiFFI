/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Retire
public import CertiFFI.Card.Interrupt.BranchStatus
public import CertiFFI.Card.Interrupt.Template
public import IsaWitness.Release.Export.TwoRunReplayReady

/-! Transfer the architectural frame and retire an actual replay. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.TwoRunReplayReady
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts (agree_trans agree_symm)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 24000

private theorem mergeLow {x y : BitVec 2048}
    (eq : x.extractLsb' 0 128 = y.extractLsb' 0 128) :
    (y &&& ~~~vlowMask) ||| (x &&& vlowMask) = y := by
  ext j hj
  have mask : vlowMask.getLsbD j = decide (j < 128) := by
    show ((BitVec.allOnes 128).setWidth 2048).getLsbD j = _
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
    simp [hj]
  by_cases lt : j < 128
  · have h := congrArg (fun z : BitVec 128 => z[j]) eq
    simp only [BitVec.getElem_extractLsb',Nat.zero_add] at h
    simp [← BitVec.getLsbD_eq_getElem,mask,h,lt]
  · simp [← BitVec.getLsbD_eq_getElem,mask,lt,hj]

def retireReads : List Loc := userFields ++ [.field .__BranchTaken,.field .BTypeNext]

variable {obs : List Loc} {r a b z : State}

theorem RegPair.kept (h : RegPair obs replayWrites r.regs a.regs b z)
    (sub : retireReads ⊆ obs) (el : r.regs.PSTATE.EL = 0#2) (el' : a.regs.PSTATE.EL = 0#2)
    (eq : unbranched (userRegs r) = unbranched (userRegs a)) :
    ∀ l, Retire.Kept l → Agree [l] b.regs z.regs := by
  have direct {l : Loc} (mem : l ∈ retireReads) : Agree [l] b.regs z.regs := by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact h.agree x (sub mem)
  have via {l : Loc} (off : ∀ w ∈ replayWrites, w.overlaps l = false)
      (same : l.copy r.regs a.regs = a.regs) : Agree [l] b.regs z.regs := by
    exact agree_trans (agree_symm (h.left l off))
      (agree_trans (by simpa [Agree] using same : Agree [l] r.regs a.regs) (h.right l off))
  have viaCopy {l : Loc} (off : ∀ w ∈ replayWrites, w.overlaps l = false)
      (same : l.copy r.regs a.regs = l.copy a.regs a.regs) : Agree [l] b.regs z.regs :=
    via off (same.trans (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_refl
      (r := a.regs) (l := l) _ (.head _)))
  simp only [unbranched,userRegs,UserView.projRegs,el,el',beq_self_eq_true,↓reduceIte,
    OSWitness.Machine.UserRegs.mk.injEq,UserView.UserRegs.mk.injEq] at eq
  obtain ⟨⟨_,_,_,vl,fc,fs,tls,ro,_⟩,_⟩ := eq
  intro l k
  cases k with
  | gpr i => exact direct (by simp [retireReads,userFields])
  | sp | flags | dit | ssbs | il => exact direct (by decide +kernel)
  | vlow i =>
    apply viaCopy
    · exact (by decide +kernel : ∀ j : Fin 32, ∀ w ∈ replayWrites,
        w.overlaps (.vlow j) = false) i
    have lo := mergeLow (congrFun vl i)
    have self := mergeLow (x := a.regs._Z[i]) rfl
    simp only [Loc.copy,lo,self]
  | fpcr | fpsr | tls | tlsRO =>
    apply viaCopy (by decide +kernel)
    simp only [Loc.copy,fc,fs,tls,ro]

private theorem wordKept {rr : Regs} {t : State} {w : BitVec 32}
    (k : Keeps replayWrites rr t.regs) (h : Register.__ThisInstr.get rr = w) :
    Register.__ThisInstr.get t.regs = w := by
  have e := congrArg (fun q : Regs => q.bank_BitVec_32 .__ThisInstr) (k (.bBitVec_32 .__ThisInstr) (by decide +kernel) _ (.head _))
  have word : Register.__ThisInstr.get rr = Register.__ThisInstr.get t.regs := by
    simpa [Loc.copy,RegMap.set] using e
  exact word.symm.trans h

theorem RegPair.retire {t : State} {w : BitVec 32}
    (h : RegPair obs replayWrites r.regs a.regs b z) (sub : retireReads ⊆ obs)
    (eq : unbranched (userRegs r) = unbranched (userRegs a))
    (el : r.regs.PSTATE.EL = 0#2) (last : t.regs.PSTATE.EL = 0#2)
    (wordR : Register.__ThisInstr.get r.regs = w) (wordA : Register.__ThisInstr.get a.regs = w)
    (plain : w.extractLsb' 12 20 ≠ 0b11010110100111110000#20)
    (refEnd : EndOfInstructionPost b t)
    (refKeep : ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] b.regs t.regs)
    (refBtt : BttNotReset b.regs) (entry : CycleExecReady a) (frame : ExecFrame a.regs)
    (it : Register.ShouldAdvanceIT.get a.regs = false) :
    (∀ v, Translate.cfgAt z v = Translate.cfgAt a v) ∧
    ∃ u v, (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) z = .ok () u ∧ userEnd u = .ok () v ∧
      v.regs.PSTATE.EL = 0#2 ∧ userRegs t = userRegs v ∧ t.mem = b.mem ∧ v.mem = z.mem ∧
      EndOfInstructionPost z v ∧
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] z.regs v.regs := by
  obtain ⟨ready,fr,adv,cfg⟩ := ofKeeps (t := z) entry frame it
    (fun l off => h.right l (fun w hw => off w ((by decide +kernel : replayWrites ⊆ integerWrites) hw)))
    (h.notReset entry.1.btt refBtt)
  refine ⟨cfg,Retire.finished refEnd refKeep (finishFramed ready fr.2 adv)
    (h.kept sub el entry.1.user.el0 eq) (refEnd.elPreserved.symm.trans last) ready.1.user.el0
    ?_ ?_ ?_ (wordKept (t := b) h.left wordR) (wordKept (t := z) h.right wordA) plain⟩
  · have eq := congrArg Regs._PC (h.agree (.field ._PC) (sub (by decide +kernel)))
    exact eq
  · have eq := congrArg Regs.__BranchTaken (h.agree (.field .__BranchTaken) (sub (by decide +kernel)))
    exact eq
  · have eq := congrArg Regs.BTypeNext (h.agree (.field .BTypeNext) (sub (by decide +kernel)))
    exact eq

end CertiFFI.Card.Interrupt
end
