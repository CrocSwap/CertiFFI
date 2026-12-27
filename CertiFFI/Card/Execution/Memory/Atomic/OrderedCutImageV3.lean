/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Atomic.OrderedCutImage

open IsaWitness.Std.Leak (CallReplays imageByte)
@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Translation CertiFFI.Card.Execution.Memory.Translation
namespace CertiFFI.Card.Execution.Std.Leak
set_option autoImplicit false


theorem CutCoupled.abort_imageV3 {H : Handler} {cs : List CallKind} {p : Prog} {s f t g : State}
    (coupled : CutCoupled H plainAccsR plainWritesR p s f)
    (calls : CallReplays H plainWritesR cs)
    (hc : p.Calls cs) (na : .atomic ∉ cs) (hd : p.DrawsSafe)
    (flat : Prog.runWith H p f = .ok () g)
    (real : Prog.runWith (fun c => c.run) p s = .error (.User (.Error_ExceptionTaken ())) t)
    (ns : NoSveData s t)
    (old : BitVec 64 → BitVec 8) :
    let L := accLogR H plainAccsR p f
    ∃ n, n < (flatAccessBytes L).length ∧ EventsPrefix s t ∧
      (∀ b, b ∈ runBytesV3 s t ↔ b ∈ (accBytes L).take n) ∧
      ∀ q : BitVec 64, q.toNat < 2 ^ 55 →
        (∀ b, Translate.el0ReadByte? s q = some b → old q = b) →
        ((true, q) ∈ (flatAccessBytes L).take n → (true, q) ∉ (flatAccessBytes L).drop n) →
        ∀ b, Translate.el0ReadByte? t q = some b →
          (if (true, q) ∈ (flatAccessBytes L).take n then imageByte g q else old q) = b := by
  intro L
  obtain ⟨n, hl, ev, hb, img⟩ := CutCoupled.abort_image coupled calls hc na hd flat real old
  exact ⟨n, hl, ev, bytesV3_of_bytes ns hb, img⟩

/-- The strict V3 byte prefix alone. -/
theorem CutCoupled.abort_prefixV3 {H : Handler} {cs : List CallKind} {p : Prog} {s f t g : State}
    (coupled : CutCoupled H plainAccsR plainWritesR p s f)
    (calls : CallReplays H plainWritesR cs)
    (hc : p.Calls cs) (na : .atomic ∉ cs) (hd : p.DrawsSafe)
    (flat : Prog.runWith H p f = .ok () g)
    (real : Prog.runWith (fun c => c.run) p s = .error (.User (.Error_ExceptionTaken ())) t)
    (ns : NoSveData s t) :
    ∃ n, n < (accBytes (accLogR H plainAccsR p f)).length ∧ EventsPrefix s t ∧
      ∀ b, b ∈ runBytesV3 s t ↔ b ∈ (accBytes (accLogR H plainAccsR p f)).take n := by
  obtain ⟨n, hl, ev, hb, -⟩ := CutCoupled.abort_imageV3 coupled calls hc na hd flat real ns (fun _ => 0)
  refine ⟨n, ?_, ev, hb⟩
  rw [accBytes_eq_map_flatAccessBytes, List.length_map]; exact hl

end CertiFFI.Card.Execution.Std.Leak
