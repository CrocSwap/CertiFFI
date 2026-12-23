/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.DemoProbe.Function.Gen.ArrayHead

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

abbrev dataScope (s : State) (xs : List (BitVec 64)) := scope s.regs.gpr[0] xs.length

theorem recordReg {i : Nat} {u v : State} {P : BitVec 64 → Prop}
    (l : Loaded img plan E) (det : CodeDet E.code) (hi : i < 8)
    (start : At E (site img i) u) (run : Run E 1 u v)
    (plain : (ops i).encode.extractLsb' 12 20 ≠ 0xD69F0#20)
    (nr : CardNoRetry.NonRaiserWord (ops i).encode = true)
    (nd : CertiFFI.Card.Entry.shape (ops i) = .noData) :
    Recorded plan E P 1 u v :=
  Recorded.noData run det start (op := ops i) (l.code i hi) (l.planAt i hi) plain nr nd

theorem beginLoop (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (inp : Input s xs) :
    RecordedContractN plan E (dataScope s xs) 3 (site img 0)
      (site img (if xs.length == 0 then 7 else 3)) (fun u => u = s)
      (Head s xs.length 0 0) := by
  intro src start eq
  subst src
  have mov := stepOrrTimed good det (s₀ := s) (g := s.regs.gpr)
    (sp := s.regs.SP_EL0) (fl := none) (V := (initial s).V)
    ⟨1,0,0,0,31,3⟩ (l.code 0 (by decide)) (l.code 1 (by decide))
    (continues_of_ok (by decide +kernel)) (by decide +kernel) (by simp [Layout.pc, BitVec.add_assoc])
    (by decide +kernel) rfl (by decide)
  rw [Transfer.copyX _ _ _ (by decide)] at mov
  obtain ⟨u, _, run, atU, post⟩ := mov s start (startSnap s)
  have log := recordReg (P := dataScope s xs) l det (i := 0) (by decide) start run
    (by decide +kernel) (by decide +kernel) rfl
  let g := s.regs.gpr.setIfInBounds 3 s.regs.gpr[0]
  have zero := stepMovzTimed good det (s₀ := s) (g := g)
    (sp := s.regs.SP_EL0) (fl := none) (V := (initial s).V)
    ⟨1,0,0,0⟩ (l.code 1 (by decide)) (l.code 2 (by decide))
    (continues_of_ok (by decide +kernel)) (by decide +kernel) (by simp [Layout.pc, BitVec.add_assoc])
    (by decide +kernel) rfl (by decide)
  rw [Transfer.zeroX] at zero
  obtain ⟨v, _, run2, atV, post2⟩ := zero u atU post
  have log2 := recordReg (P := dataScope s xs) l det (i := 1) (by decide) atU run2
    (by decide +kernel) (by decide +kernel) rfl
  let t : StateSnap := { initial s with g := g.setIfInBounds 0 0 }
  have cnt : t.g[1].toNat = xs.length := by
    simpa [t,g,Vector.getElem_setIfInBounds] using inp.len
  obtain ⟨w,run3,atW,snap,log3⟩ := Loop.guardStep (P := dataScope s xs) (t := t)
    (s := s) l good det 2 7 ⟨1,5,1⟩ (xs.length == 0) rfl (by decide +kernel) atV post2
    (Loop.zero64 _ 1 (by decide) cnt)
  refine ⟨w,(run.append run2).append run3,atW,⟨t.g,snap,?_,?_,cnt,?_⟩,(log.append log2).append log3⟩
  · intro j hj hj4
    simp [t,g,Vector.getElem_setIfInBounds,show 0 ≠ j by omega,show 3 ≠ j by omega]
  · simp [t,Vector.getElem_setIfInBounds]
  · simp [t,g,addr,Vector.getElem_setIfInBounds]

end CertiFFI.Programs.DemoProbe.Function.Demo.total
end
