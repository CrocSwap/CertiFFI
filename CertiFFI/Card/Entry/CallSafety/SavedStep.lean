/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Saved
public import CertiFFI.Card.Entry.CallSafety.Versions
public import CertiFFI.Card.Rules.Release.Export.SvebSiteFrame

/-! Transitions for individual saved locations and a checked child projection.
Only the finite location and mask checks reduce over candidate data. The SP,
live bytes and preserved registers come from the actual reached snapshots. -/
open IsaWitness.Release.Export.SvebM1b (eq_of_bytes)
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.Saved
open CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open Versions
set_option autoImplicit false

variable {a t u : StateSnap} {bs : List Binding} {delta off : Int} {r j : Reg}

/-- A saved word in a bounded stack allocation is unaffected by a write
within a separate buffer. Both root equations come from the original entry. -/
theorem bufferApart {stack sp base dst : Word} (depth size start n k m : Nat)
    (off : Int) (top : sp = stack + BitVec.ofNat 64 depth) (reg : dst = base)
    (lowStack : stack.toNat + depth ≤ 2 ^ 55) (lowBase : base.toNat + size ≤ 2 ^ 55)
    (sep : stack.toNat + depth ≤ base.toNat ∨ base.toNat + size ≤ stack.toNat)
    (bounds : (depth : Int) + off = ↑k ∧ k + m ≤ depth ∧ start + n ≤ size) :
    Apart (dst + BitVec.ofInt 64 (↑start)) n (addr sp off) m := by
  obtain ⟨shift,fit,within⟩ := bounds
  have slot : addr sp off = stack + BitVec.ofNat 64 k := by
    rw [addr,top,BitVec.add_assoc,← BitVec.ofInt_natCast,← BitVec.ofInt_add,shift,
      BitVec.ofInt_natCast]
  intro i hi
  rw [slot,reg,BitVec.ofInt_natCast,BitVec.toNat_sub,BitVec.toNat_add,
    BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : start < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : stack.toNat + k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : stack.toNat + k + i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + start < 2 ^ 64)]
  omega

theorem Spill.unique {V : Walk.Bytes} {p : Word} {n : Nat} {x y : BitVec (n*8)}
    (h : Spill V p n x) (k : Spill V p n y) : x = y :=
  eq_of_bytes fun i hi => Option.some.inj ((h i hi).symm.trans (k i hi))

theorem Live.cons {b : Binding} (h : Live a t delta bs) (val : Holds a t b) :
    Live a t delta (b :: bs) := by
  refine ⟨h.sp, ?_⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl | tail
  · exact val
  · exact h.value c tail

theorem Live.empty (sp : t.sp = addr a.sp delta) : Live a t delta [] :=
  ⟨sp,by simp⟩

theorem Live.register (h : Live a t delta bs) (r j : Reg)
    (eq : t.g[j.val] = a.g[r.val]) : Live a t delta (⟨r,.reg j⟩ :: bs) :=
  h.cons eq

theorem Live.spilled (h : Live a t delta bs) (r : Reg) (off : Int)
    (eq : wordView t.V (addr a.sp off) 8 a.g[r.val]) :
    Live a t delta (⟨r,.slot off⟩ :: bs) :=
  h.cons eq

theorem Live.regEq (h : Live a t delta bs) (src dst : Reg)
    (mem : (⟨src,.reg dst⟩ : Binding) ∈ bs) : t.g[dst.val] = a.g[src.val] :=
  h.value _ mem

theorem Live.slotEq (h : Live a t delta bs) (src : Reg) (k : Int)
    (mem : (⟨src,.slot k⟩ : Binding) ∈ bs) :
    Spill t.V (addr a.sp k) 8 a.g[src.val] :=
  h.value _ mem

theorem Live.save (h : Live a t delta bs) (src : (⟨r,.reg j⟩ : Binding) ∈ bs)
    (st : Spill u.V (addr a.sp off) 8 t.g[j.val]) :
    Holds a u ⟨r,.slot off⟩ := by
  have eq : t.g[j.val] = a.g[r.val] := h.value _ src
  rw [eq] at st
  exact st

theorem Live.reload (h : Live a t delta bs) (slot : (⟨r,.slot off⟩ : Binding) ∈ bs)
    (ld : Spill t.V (addr a.sp off) 8 u.g[j.val]) :
    Holds a u ⟨r,.reg j⟩ := by
  have eq : Spill t.V (addr a.sp off) 8 a.g[r.val] := h.value _ slot
  exact ld.unique eq

/-- A child may retain an extra caller-saved register. X30 still receives
the link before the child starts. -/
def retained (mask : List Reg) (b : Binding) : Bool :=
  match b.place with
  | .reg i => decide (i.val ≠ 30 ∧ i ∈ mask)
  | .slot _ => true

def check (pre post : List Binding) (mask : List Reg) : Bool :=
  post.all fun b => decide (b ∈ pre) && retained mask b

def slots : List Binding → List Int
  | [] => []
  | ⟨_,.reg _⟩ :: tail => slots tail
  | ⟨_,.slot k⟩ :: tail => k :: slots tail

theorem slot_mem (hb : (⟨r,.slot off⟩ : Binding) ∈ bs) : off ∈ slots bs := by
  induction bs with
  | nil => simp at hb
  | cons x xs ih =>
    rcases List.mem_cons.mp hb with eq | rest
    · subst x
      exact List.mem_cons_self
    · rcases x with ⟨s,l|k⟩
      · exact ih rest
      · exact List.mem_cons_of_mem _ (ih rest)

def Preserved (a t u : StateSnap) (offsets : List Int) : Prop :=
  ∀ k ∈ offsets, SameOn t.V u.V (addr a.sp k) 8

theorem Preserved.nil : Preserved a t u [] := by
  intro k hk
  cases hk

theorem Preserved.cons {ks : List Int} (here : SameOn t.V u.V (addr a.sp off) 8)
    (tail : Preserved a t u ks) : Preserved a t u (off :: ks) := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl | rest
  · exact here
  · exact tail k rest

theorem Live.project (h : Live a t delta bs) {post : List Binding} {mask : List Reg}
    {pc : Word} (ok : check bs post mask = true)
    (child : Restored (linked pc t) u (fun i => i ∈ mask))
    (mem : Preserved a t u (slots post)) : Live a u delta post := by
  have each := List.all_eq_true.mp ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at each
  refine h.child (pc := pc) ?_ child ?_ ?_
  · intro b hb
    exact (each b hb).1
  · intro r i hi
    exact of_decide_eq_true (each _ hi).2
  · intro r k hk
    exact mem k (slot_mem hk)

end CertiFFI.Card.Entry.CallSafety.Saved
end
