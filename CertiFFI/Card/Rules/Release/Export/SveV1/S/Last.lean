/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.ByteSites
public import IsaWitness.Release.Export.SveV1.Libc
public import IsaWitness.Release.Export.SveV1.S.Retired
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Sites

open IsaWitness.Std.SveV1.St1bBi (Writes)
public section
open IsaWitness.Std.SveV1.St1bBi
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open Bytes IsaWitness.Std.SimdLength
set_option autoImplicit false
set_option maxRecDepth 16000

theorem byteLastWriter {call : Nat → SailM Unit} {ids : List Nat} {s t : State}
    (fold : ByteFold (fun i u v => ∃ b, call i u = .ok b v) (fun _ _ _ => False)
      ids s t ids none) (p : Nat) (hits : Nat → Bool) (src : Nat → BitVec 8)
    (effect : ∀ pre i tail a b, ids = pre ++ i :: tail →
      ByteFold (fun j u v => ∃ q, call j u = .ok q v) (fun _ _ _ => False) pre s a pre none →
      call i a = .ok () b →
      ByteFold (fun j u v => ∃ q, call j u = .ok q v) (fun _ _ _ => False) tail b t tail none →
      b.mem.get? p = if hits i then some (src i) else a.mem.get? p) :
    t.mem.get? p = match ids.reverse.find? hits with
      | some i => some (src i)
      | none => s.mem.get? p := by
  induction ids generalizing s with
  | nil => cases fold; rfl
  | cons j js ih =>
    cases fold with
    | next pass rest =>
      obtain ⟨⟨⟩, step⟩ := pass
      have head := effect [] j js _ _ rfl (.done _) step rest
      have last := ih rest (by
        intro pre i tail a b split first run final
        exact effect (j :: pre) i tail a b (by rw [split]; rfl)
          (.next ⟨(), step⟩ first) run final)
      rw [last, List.reverse_cons, List.find?_append]
      cases js.reverse.find? hits with
      | some i => rfl
      | none => cases eq : hits j <;> simpa [eq] using head

namespace St1bBi
open IsaWitness.Std.SveV1.St1bBi

theorem Writes.lastWriter {x : Fields} {r : Regs} {y t : State}
    (walk : Writes x r y t) :
    let vl := (lengthAt r).toNat
    let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) r
    let addr := address x.imm4.toInt (lanes x vl) (base x.rn r)
    let src := zValue (zt x) vl r
    let ids := (List.range' 0 (lanes x vl)).filter fun j : Nat => Mask.active m (width x) j
    ∃ seed, let acc := accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) seed y.regs
            let call := fun i : Nat => Mem_set (addr i) 1 acc (lowByte src (width x) i)
            let pass := fun i a b => ∃ v, call i a = .ok v b
            ByteFold pass (fun _ _ _ => False) ids y t ids none ∧
            ∀ (p : Nat) (hits : Nat → Bool),
              (∀ pre i tail a b, ids = pre ++ i :: tail →
                ByteFold pass (fun _ _ _ => False) pre y a pre none →
                call i a = .ok () b →
                ByteFold pass (fun _ _ _ => False) tail b t tail none →
                b.mem.get? p = if hits i then some (lowByte src (width x) i) else a.mem.get? p) →
              t.mem.get? p = match ids.reverse.find? hits with
                | some i => some (lowByte src (width x) i)
                | none => y.mem.get? p := by
  intro vl m addr src ids
  obtain ⟨seed, fold⟩ := walk
  refine ⟨seed, ?_⟩
  intro acc call pass
  exact ⟨fold, fun p hits => byteLastWriter (call := call) fold p hits
    (fun i => lowByte src (width x) i)⟩

end St1bBi
end CertiFFI.Card.Rules.Std.SveV1
