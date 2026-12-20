/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.SpanAt
public import CertiFFI.Card.Interrupt.AccessSite

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
set_option autoImplicit false

def Unchanged (p : RunStep) : Prop :=
  ∀ v : VA, v.getLsbD 55 = false → userMem p.pre v = userMem p.post v

def ScalarSize (n : Nat) : Prop := n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8

/-- The operation and address come from the actual call node. The
descriptor argument remains free for the independent draw on each side. -/
inductive Allowed (P : VA → Prop) (p : RunStep) :
    MemOp → {α : Type} → (AccessDescriptor → Mem.Call α) → Prop where
  | load {v n} (size : ScalarSize n) (span : SpanAt P v n n) (clean : Unchanged p) :
      Allowed P p .MemOp_LOAD (fun a => Mem.Call.read v n a)
  | store {v n} (value : BitVec (n * 8)) (size : ScalarSize n) (span : SpanAt P v n n) :
      Allowed P p .MemOp_STORE (fun a => Mem.Call.write v n a value)
  | loadPair {v} (span : SpanAt P v 16 8) (clean : Unchanged p) :
      Allowed P p .MemOp_LOAD (fun a => Mem.Call.readP v 16 a true)
  | storePair {v} (value : BitVec (16 * 8)) (span : SpanAt P v 16 8) :
      Allowed P p .MemOp_STORE (fun a => Mem.Call.writeP v 16 a true value)

end CertiFFI.Card.Interrupt.Replay
end
