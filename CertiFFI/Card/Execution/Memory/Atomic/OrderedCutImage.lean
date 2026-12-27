/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Atomic.OrderedCutOrder
public import CertiFFI.Card.Execution.Memory.Atomic.OrderedCutRun
public import CertiFFI.Card.Execution.Memory.Atomic.OrderedCutSeparated

open IsaWitness.Std.Leak (CallReplays imageByte replayWrites)
@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Translation CertiFFI.Card.Execution.Memory.Translation
namespace CertiFFI.Card.Execution.Std.Leak
set_option autoImplicit false

/-- A successful flat execution and the corresponding faulting real one.
The flat image supplies the new values. The query restriction only excludes
writes to the queried byte on both sides of the fault. -/
theorem CutCoupled.abort_image {H : Handler} {cs : List CallKind} {p : Prog} {s f t g : State}
    (coupled : CutCoupled H plainAccsR plainWritesR p s f)
    (calls : CallReplays H plainWritesR cs)
    (hc : p.Calls cs) (na : .atomic ∉ cs) (hd : p.DrawsSafe)
    (flat : Prog.runWith H p f = .ok () g)
    (real : Prog.runWith (fun c => c.run) p s = .error (.User (.Error_ExceptionTaken ())) t)
    (old : BitVec 64 → BitVec 8) :
    let L := accLogR H plainAccsR p f
    ∃ n, n < (flatAccessBytes L).length ∧ EventsPrefix s t ∧
      (∀ b, b ∈ runBytes s t ↔ b ∈ (accBytes L).take n) ∧
      ∀ q : BitVec 64, q.toNat < 2 ^ 55 →
        (∀ b, Translate.el0ReadByte? s q = some b → old q = b) →
        ((true, q) ∈ (flatAccessBytes L).take n → (true, q) ∉ (flatAccessBytes L).drop n) →
        ∀ b, Translate.el0ReadByte? t q = some b →
          (if (true, q) ∈ (flatAccessBytes L).take n then imageByte g q else old q) = b := by
  have ho := coupled.ordered
  rw [real] at ho
  obtain ⟨-, n, wr, ⟨cut, hl⟩, hp⟩ := ho
  rw [accBytes_eq_map_flatAccessBytes, List.length_map] at hl
  refine ⟨n, hl, cut.events, cut.bytes, ?_⟩
  intro q hq ha sep b hb
  refine MemFaultCut.prefix_of_separated cut hp (writeLogR_order hc na H f) old (imageByte g) q hq sep ha ?_ hb
  intro v hv
  rw [CertiFFI.Card.Execution.Std.Leak.CallReplays.run calls hc hd flat, replayWrites, hv]
  rfl

end CertiFFI.Card.Execution.Std.Leak
