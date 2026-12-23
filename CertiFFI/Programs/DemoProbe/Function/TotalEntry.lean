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

end CertiFFI.Programs.DemoProbe.Function.Demo.total
end
