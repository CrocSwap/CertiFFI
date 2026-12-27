/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.SpanAt
public import CertiFFI.Card.Interrupt.AccessSite

open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
set_option autoImplicit false

def Unchanged (p : RunStep) : Prop :=
  ∀ v : VA, v.getLsbD 55 = false → userMem p.pre v = userMem p.post v

def CleanSpan (p : RunStep) (v : VA) (n : Nat) : Prop :=
  ∀ i < n, userMem p.pre (v + BitVec.ofNat 64 i) = userMem p.post (v + BitVec.ofNat 64 i)

open IsaWitness.Release.Export.KitMem (Untagged)

theorem CleanSpan.ofView {P : VA → Prop} {v : VA} {n a : Nat} {p : RunStep}
    (span : SpanAt P v n a)
    (view : ∀ q : VA, Untagged q → userMem p.pre q = userMem p.post q) :
    CleanSpan p v n := by
  intro i hi
  apply view
  unfold Untagged
  have := span.low
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Unchanged.span {P : VA → Prop} {v : VA} {n a : Nat} {p : RunStep}
    (clean : Unchanged p) (span : SpanAt P v n a) : CleanSpan p v n :=
  CleanSpan.ofView span fun q lo => clean q lo.low

def ScalarSize (n : Nat) : Prop := n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8

/-- The operation and address come from the actual call node. The
descriptor argument remains free for the independent draw on each side. -/
inductive Allowed (P : VA → Prop) (p : RunStep) :
    MemOp → {α : Type} → (AccessDescriptor → Mem.Call α) → Prop where
  | load {v n} (size : ScalarSize n) (span : SpanAt P v n n) (clean : CleanSpan p v n) :
      Allowed P p .MemOp_LOAD (fun a => Mem.Call.read v n a)
  | store {v n} (value : BitVec (n * 8)) (size : ScalarSize n) (span : SpanAt P v n n) :
      Allowed P p .MemOp_STORE (fun a => Mem.Call.write v n a value)
  | loadPair {v} (span : SpanAt P v 16 8) (clean : CleanSpan p v 16) :
      Allowed P p .MemOp_LOAD (fun a => Mem.Call.readP v 16 a true)
  | storePair {v} (value : BitVec (16 * 8)) (span : SpanAt P v 16 8) :
      Allowed P p .MemOp_STORE (fun a => Mem.Call.writeP v 16 a true value)
  | storePairW {v} (value : BitVec (8 * 8)) (span : SpanAt P v 8 8) :
      Allowed P p .MemOp_STORE (fun a => Mem.Call.writeP v 8 a true value)
  | load4 {v al} (sp : SpanAt P v 4 al) (clean : CleanSpan p v 4) :
      Allowed P p .MemOp_LOAD (fun a => Mem.Call.read v 4 a)
  | load8 {v al} (sp : SpanAt P v 8 al) (clean : CleanSpan p v 8) :
      Allowed P p .MemOp_LOAD (fun a => Mem.Call.read v 8 a)
  | loadPairAny {v al} (sp : SpanAt P v 16 al) (clean : CleanSpan p v 16) :
      Allowed P p .MemOp_LOAD (fun a => Mem.Call.readP v 16 a true)
  | loadPairW {v al} (sp : SpanAt P v 8 al) (div : 4 ∣ al) (clean : CleanSpan p v 8) :
      Allowed P p .MemOp_LOAD (fun a => Mem.Call.readP v 8 a true)
  | storePairWAt {v al} (value : BitVec (8 * 8)) (sp : SpanAt P v 8 al) (div : 4 ∣ al) :
      Allowed P p .MemOp_STORE (fun a => Mem.Call.writeP v 8 a true value)

end CertiFFI.Card.Interrupt.Replay
end
