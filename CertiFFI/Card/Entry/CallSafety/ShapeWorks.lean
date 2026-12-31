/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.ShapeLanguage
@[expose] public noncomputable section
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
structure ShapeResult (answer : Answer) (blocks : List Block) where
  (number : answer.Value) (position : Option Nat) (outs : Outs blocks)
/-- `node`: the register of a returned node, the number of its kind, and the anchor in it. Without one, the model may not give a position. `allowed`: what the author demands of the contents; it stands in the statement, where a reader looks. -/
def Shaped (f : Code) (reaches : List Code) (blocks : List Block) (D : ShapeDesc) (inputs : List RegBits)
    (free18 : Bool) (kept : Nat) (answer : Answer) (node : Option (Nat × Nat × Nat)) (results : List RegBits)
    (allowed : State → Ins blocks → ShapeContents D → Prop)
    (steps : State → Ins blocks → ShapeContents D → Nat)
    (value : State → Ins blocks → ShapeContents D → ShapeResult answer blocks) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <| (∀ w ∈ inputs, w.ok s.regs.gpr) →
    ∀ xs, All E s blocks xs → ∀ (c : ShapeContents D) (addrs : AddrTable D.kinds), ShapeGivenAt D s c addrs → allowed s xs c →
    let all := areas s blocks xs ++ shapeAreas D c addrs
    let y := value s xs c
    ApartAll [] all → Returns plan E s (InAreas all) (steps s xs c) fun t =>
      ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ KeptAbi free18 kept s g ∧ answer.Holds s g y.number (fun _ => 0) ∧
        (∀ w ∈ results, w.ok g) ∧
        (match node with
          | some (r, k, a) => ShapePoints D.kinds addrs k a 0 (reg 64 g r) ⟨y.position, 0⟩
          | none => y.position = none) ∧
        OthersUnchanged s all V ∧ BlocksAfter s V blocks xs y.outs
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
