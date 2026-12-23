/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.DemoProbe.Function.TotalEntry

@[expose] public noncomputable section
namespace CertiFFI.Programs.DemoProbe.Function.Demo.total
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open OSWitness.Machine
attribute [local instance] SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

variable {img : Image} {plan : AccessPlan} {E : Env} {s : State} {xs : List (BitVec 64)}


theorem iteration (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (inp : Input s xs) (i : Nat) (hi : i < xs.length) (acc : BitVec 64) :
    RecordedContractN plan E (dataScope s xs) 4 (site img 3)
      (site img (if i + 1 < xs.length then 3 else 7))
      (Head s xs.length i acc) (Head s xs.length (i+1) (acc + xs[i])) := by
  rintro u start ⟨g,snap,preserved,value,count,cursor⟩
  let b := addr s.regs.gpr[0] i
  let sp := s.regs.SP_EL0
  let V := (initial s).V
  have ld := LoadPost.step good det (s₀ := s) (g := g) (sp := sp) (fl := none)
    (V := V) (b := b) (scope := dataScope s xs) ⟨1,8,3,2⟩ xs[i]
    (l.code 3 (by decide)) (l.code 4 (by decide)) (continues_of_ok (by decide +kernel))
    (by decide +kernel) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (by exact cursor) (by intro h; contradiction)
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (inp.read i hi)
    (l.planAt 3 (by decide)) (by decide) (inp.span hi)
  obtain ⟨v,r1,av,lv,h1⟩ := ld u start snap
  let g1 := Transfer.postG g 2 3 xs[i] b 8
  have add := stepAddShiftTimed good det (s₀ := s) (g := g1) (sp := sp) (fl := none) (V := V)
    ⟨1,0,2,0,0,0⟩ (l.code 4 (by decide)) (l.code 5 (by decide))
    (continues_of_ok (by decide +kernel)) (by decide +kernel) (by simp [Layout.pc, BitVec.add_assoc])
    (by decide +kernel) rfl (by decide)
  have sum := Transfer.loadAdd g 2 3 0 0 xs[i] b 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  change _ = g[0] + xs[i] at sum
  rw [value] at sum
  rw [sum] at add
  obtain ⟨w,_,r2,aw,lw⟩ := add v av lv
  have h2 := recordReg (P := dataScope s xs) l det (i := 4) (by decide) av r2
    (by decide +kernel) (by decide +kernel) rfl
  let g2 := g1.setIfInBounds 0 (acc + xs[i])
  let x : AddSubImm.Fields := ⟨1,1,1,1,0⟩
  let regs := snapRegs (site img 5) g2 sp 0#4
  have cnt : (KitL1.op64U x.Rn regs).toNat = xs.length - i := by
    change g2[1].toNat = _
    simpa [g2,g1,Transfer.postG,Vector.getElem_setIfInBounds] using count
  obtain ⟨dec,test⟩ := Loop.countdown64 x regs hi rfl (by rfl) cnt
  have sub := stepSubsImmTimed good det (s₀ := s) (g := g2) (sp := sp) (fl := none) (V := V)
    ⟨1,1,1,1,0⟩ (l.code 5 (by decide)) (l.code 6 (by decide))
    (continues_of_ok (by decide +kernel)) (by decide +kernel) (by simp [Layout.pc, BitVec.add_assoc])
    (by decide +kernel) rfl
  obtain ⟨z,_,r3,az,lz⟩ := sub w aw lw
  have h3 := recordReg (P := dataScope s xs) l det (i := 5) (by decide) aw r3
    (by decide +kernel) (by decide +kernel) rfl
  let t : StateSnap := ⟨g2.setIfInBounds 1 (KitL1.addSubImmU true x regs).1,sp,
    some (KitL1.addSubImmU true x regs).2,V⟩
  obtain ⟨dst,r4,stop,out,h4⟩ := Loop.latch (P := dataScope s xs) (t := t) (s := s)
    l good det 6 3 ⟨0x7fffd,1⟩ (decide (i+1 < xs.length)) rfl (by decide +kernel)
    az lz rfl test
  simp only [decide_eq_true_eq] at stop
  refine ⟨dst,((r1.append r2).append r3).append r4,stop,
    ⟨t.g,⟨out.1,out.2.1,out.2.2.1,trivial,out.2.2.2.2⟩,?_,?_,?_,?_⟩,
    ((h1.append h2).append h3).append h4⟩
  · intro j hj hj4
    simpa [t,g2,g1,Transfer.postG,Vector.getElem_setIfInBounds,
      show 0 ≠ j by omega,show 1 ≠ j by omega,show 2 ≠ j by omega,show 3 ≠ j by omega] using preserved j hj hj4
  · simp [t,g2,Vector.getElem_setIfInBounds]
  · simp only [t,Vector.getElem_setIfInBounds_self (by decide : 1 < 31),dec,BitVec.toNat_ofNat]
    have := s.regs.gpr[1].isLt
    have := inp.len
    omega
  · simp [t,g2,g1,Transfer.postG,Vector.getElem_setIfInBounds,b,addr,Nat.mul_add,
      BitVec.ofNat_add,BitVec.add_assoc]

end CertiFFI.Programs.DemoProbe.Function.Demo.total
end
