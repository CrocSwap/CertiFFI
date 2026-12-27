/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SavedStep
public import CertiFFI.Card.Rules.Release.Export.KitMem
public import CertiFFI.Card.Rules.Release.Export.SeeResetView

/-! Project preservation from a return relative to the machine state before
the call. A child can overwrite its link register. Memory equality needs
only the low bytes of each live slot, outside the tagged footprints. -/
open IsaWitness.Release.Export.KitMem (InFoot Untagged)
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.Saved
open CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export KitMem
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Versions
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false

variable {a t u : StateSnap} {s₀ s v : State} {base p q : Word}
  {m n : Nat} {bs post : List Binding} {delta : Int}

theorem lowByte (low : p.toNat + n ≤ 2^55) {i : Nat} (hi : i < n) :
    Untagged (p + BitVec.ofNat 64 i) := by
  apply CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem outside (low : p.toNat + n ≤ 2^55) (atByte : Untagged q)
    (away : n ≤ (q - p).toNat) : ¬ InFoot p n q := by
  rintro ⟨i,hi,tag⟩
  have b := lowByte low hi
  unfold Untagged at atByte b
  have eq := (tagEq_iff_of_lt (by omega : q.toNat < 2^56)
    (by omega : (p + BitVec.ofNat 64 i).toNat < 2^56)).mp tag
  rw [eq,BitVec.add_comm p,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at away
  omega

theorem stackBase (depth k : Nat) (off : Int) {sp : Word}
    (top : sp = base + BitVec.ofNat 64 depth) (bound : (depth : Int) + off = ↑k) :
    base + BitVec.ofNat 64 k = addr sp off := by
  rw [addr,top,BitVec.add_assoc]
  simp only [← BitVec.ofInt_natCast,← BitVec.ofInt_add,bound]

theorem bufferBase (start : Nat) (reg : p = base) :
    base + BitVec.ofNat 64 start = p + BitVec.ofInt 64 (↑start) := by
  rw [reg,BitVec.ofInt_natCast]

theorem stackLow (depth k size : Nat) (off : Int) {sp : Word}
    (top : sp = base + BitVec.ofNat 64 depth)
    (low : base.toNat + depth ≤ 2^55)
    (bound : (depth : Int) + off = ↑k ∧ k + size ≤ depth) :
    (addr sp off).toNat + size ≤ 2^55 := by
  rw [addr,top,BitVec.add_assoc,← BitVec.ofInt_natCast,← BitVec.ofInt_add,
    bound.1,BitVec.ofInt_natCast,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem bufferLow (cap start size : Nat) (reg : p = base)
    (low : base.toNat + cap ≤ 2^55) (bound : start + size ≤ cap) :
    (p + BitVec.ofInt 64 (↑start)).toNat + size ≤ 2^55 := by
  rw [reg,BitVec.ofInt_natCast,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem sameRead (before : atSnap s₀ t s) (after : atSnap s₀ u v)
    (frame : ∀ x, Untagged x → el0ReadByte? v x = el0ReadByte? s x)
    (low : base.toNat + 8 ≤ 2^55) : SameOn t.V u.V base 8 := by
  intro i hi
  have small := lowByte low hi
  rw [← after.2.2.2.2 _ small,← before.2.2.2.2 _ small,
    IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset,IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset]
  exact frame _ small

theorem sameSlot {dst scratch : Word} (before : atSnap s₀ t s) (after : atSnap s₀ u v)
    (frame : ∀ x, Untagged x → ¬ InFoot dst n x → ¬ InFoot scratch m x →
      el0ReadByte? v x = el0ReadByte? s x)
    (d : dst = p) (z : scratch = q)
    (first : p.toNat + n ≤ 2^55) (second : q.toNat + m ≤ 2^55)
    (low : base.toNat + 8 ≤ 2^55)
    (left : Apart p n base 8) (right : Apart q m base 8) :
    SameOn t.V u.V base 8 := by
  intro i hi
  have small := lowByte low hi
  rw [← after.2.2.2.2 _ small,← before.2.2.2.2 _ small,
    IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset,IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset]
  rw [d,z] at frame
  exact frame _ small (outside first small (left i hi)) (outside second small (right i hi))

theorem Live.returned (h : Live a t delta bs) (before : atSnap s₀ t s)
    (after : atSnap s₀ u v) (sp : v.regs.SP_EL0 = s.regs.SP_EL0)
    (regs : ∀ i (hi : i < 30), 19 ≤ i → v.regs.gpr[i]'(by omega) = s.regs.gpr[i]'(by omega))
    (ok : check bs post [19,20,21,22,23,24,25,26,27,28,29] = true)
    (mem : Preserved a t u (slots post)) : Live a u delta post := by
  have each := List.all_eq_true.mp ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at each
  refine h.through (fun b hb => (each b hb).1)
    (after.2.2.1.symm.trans (sp.trans before.2.2.1)) ?_ ?_
  · intro r j hj
    have kept := of_decide_eq_true (each _ hj).2
    have limits : 19 ≤ j.val ∧ j.val < 30 := by
      have all : ∀ i : Reg, i ∈ ([19,20,21,22,23,24,25,26,27,28,29] : List Reg) →
          19 ≤ i.val ∧ i.val < 30 := by decide
      exact all j kept.2
    rw [← after.2.1,← before.2.1]
    exact regs j.val limits.2 limits.1
  · intro r k hk
    exact mem k (slot_mem hk)

end CertiFFI.Card.Entry.CallSafety.Saved
end
