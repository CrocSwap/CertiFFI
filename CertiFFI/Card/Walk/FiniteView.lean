/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Machine.Views

/-! Finite user observations, without enumerating any concrete address space. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.FirstReturn
open OSWitness.Machine
set_option autoImplicit false

def Covered (α : Type) (n : Nat) : Prop := ∃ xs : List α, xs.length = n ∧ ∀ a, a ∈ xs

namespace Covered
variable {α β : Type} {n r : Nat}

theorem image (a : Covered α n) (f : α → β) (onto : ∀ b, ∃ x, f x = b) : Covered β n := by
  obtain ⟨xs,len,h⟩ := a
  refine ⟨xs.map f, by rw [List.length_map,len],fun b => ?_⟩
  obtain ⟨x,rfl⟩ := onto b
  exact List.mem_map.mpr ⟨x,h x,rfl⟩

private theorem size (xs : List α) (ys : List β) :
    (xs.flatMap fun x => ys.map fun y => (x,y)).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons _ _ ih => rw [List.flatMap_cons, List.length_append, List.length_map, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem pair (a : Covered α n) (b : Covered β r) : Covered (α × β) (n * r) := by
  obtain ⟨xs,len,h⟩ := a
  obtain ⟨ys,l,g⟩ := b
  refine ⟨xs.flatMap fun x => ys.map fun y => (x,y), by rw [size,len,l], ?_⟩
  rintro ⟨x,y⟩
  exact List.mem_flatMap.mpr ⟨x,h x,List.mem_map.mpr ⟨y,g y,rfl⟩⟩

theorem opt (a : Covered α n) : Covered (Option α) (n+1) := by
  obtain ⟨xs,len,h⟩ := a
  refine ⟨none :: xs.map some, by rw [List.length_cons,List.length_map,len], ?_⟩
  rintro (_|x)
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,h x,rfl⟩)

theorem fn (a : Covered α n) (m : Nat) : Covered (Fin m → α) (n^m) := by
  induction m with
  | zero =>
    exact ⟨[fun i => i.elim0], by simp, fun _ => List.mem_singleton.mpr (funext fun i => i.elim0)⟩
  | succ m ih =>
    rw [Nat.pow_succ,Nat.mul_comm]
    apply (a.pair ih).image (fun t i => Fin.cases t.1 t.2 i)
    intro f
    refine ⟨(f 0, fun j => f j.succ), funext ?_⟩
    intro i
    cases i using Fin.cases <;> simp

theorem bv (w : Nat) : Covered (BitVec w) (2^w) := by
  have fin : Covered (Fin (2^w)) (2^w) := ⟨List.finRange _,by simp,fun x => by simp⟩
  exact fin.image BitVec.ofFin fun x => ⟨x.toFin,rfl⟩

theorem memory {count : Nat} (h : count = 2^64) :
    Covered (VA → Option (BitVec 8)) (257^count) := by
  subst count
  have byte : Covered (Option (BitVec 8)) 257 := (bv 8).opt
  apply (byte.fn (2^64)).image (fun f v => f v.toFin)
  exact fun g => ⟨fun i => g (BitVec.ofFin i), rfl⟩

set_option exponentiation.threshold 6500 in
/-- 37 64-bit words, 32 vector lanes of 128 bits, seven bits and BTYPE. -/
theorem regs : Covered UserRegs (2^6473) := by
  have flags := ((bv 1).fn 7).pair (bv 2)
  have data := ((bv 64).fn 6).pair (((bv 64).fn 31).pair ((bv 128).fn 32))
  have packed := data.pair flags
  simp only [← Nat.pow_mul, ← Nat.pow_add] at packed
  apply packed.image (fun x =>
    let r := x.1.1
    let b := x.2.1
    ⟨⟨r 0,r 1,x.1.2.1,x.1.2.2,r 2,r 3,r 4,r 5,b 0,b 1,b 2,b 3⟩,b 4,b 5,x.2.2,b 6⟩)
  intro r
  let w : Fin 6 → BitVec 64 := fun i => match i.val with
    | 0 => r.pc | 1 => r.sp | 2 => r.fpControl | 3 => r.fpStatus | 4 => r.tlsRW | _ => r.tlsRO
  let b : Fin 7 → BitVec 1 := fun i => match i.val with
    | 0 => r.n | 1 => r.z | 2 => r.c | 3 => r.v | 4 => r.dit | 5 => r.ssbs | _ => r.il
  exact ⟨((w,r.gpr,r.vlow),b,r.btype),rfl⟩

theorem limit (a : Covered α n) : ∀ xs : List α, xs.Nodup → xs.length ≤ n := by
  obtain ⟨ys,rfl,h⟩ := a
  exact fun xs nd => nd.length_le_of_subset (fun {x} _ => h x)

end Covered
/-- The list records precisely the pre-states in the finite projection.
The final state has no outgoing non-return transition. -/
inductive Stops {α : Type} (R : α → α → Prop) : α → List α → Prop
  | done {a} : (∀ b, ¬ R a b) → Stops R a []
  | cons {a b xs} : R a b → Stops R b xs → Stops R a (a :: xs)

namespace Stops
variable {α : Type} {R : α → α → Prop} {a b : α} {xs ys : List α}

theorem same (det : ∀ {x y z}, R x y → R x z → y = z)
    (p : Stops R a xs) (q : Stops R a ys) : xs = ys := by
  induction p generalizing ys with
  | done halt =>
    cases q with
    | done => rfl
    | cons e _ => exact (halt _ e).elim
  | cons e _ ih =>
    cases q with
    | done halt => exact (halt _ e).elim
    | cons f tail =>
      cases det e f
      exact congrArg (List.cons _) (ih tail)

theorem fromMem (p : Stops R b xs) (mem : a ∈ xs) :
    ∃ ys, Stops R a ys ∧ ys.length ≤ xs.length := by
  induction p with
  | done => cases mem
  | cons e tail ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · exact ⟨_,.cons e tail,Nat.le_refl _⟩
    obtain ⟨ys,q,le⟩ := ih h
    exact ⟨ys,q,Nat.le_succ_of_le le⟩

theorem nodup (det : ∀ {x y z}, R x y → R x z → y = z)
    (p : Stops R a xs) : xs.Nodup := by
  induction p with
  | done => exact List.nodup_nil
  | cons e tail ih =>
    refine List.nodup_cons.mpr ⟨fun mem => ?_,ih⟩
    obtain ⟨ys,q,le⟩ := tail.fromMem mem
    rw [same (R := R) det q (.cons e tail), List.length_cons] at le
    exact Nat.not_succ_le_self _ le

end Stops
end CertiFFI.Card.Walk.FirstReturn
end
