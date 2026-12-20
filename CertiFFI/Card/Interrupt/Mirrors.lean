/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Actions
public import CertiFFI.Card.Interrupt.RegPair

/-! Relate changed user bytes via the untagged address of the write.
A later store may overwrite either side. The unchanged side can still
carry a value installed by an earlier attempt. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Std.Leak (el0WritePA?)
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
set_option autoImplicit false

def Mirrors (P : VA → Prop) (s t : State) (old m n : Memory) : Prop :=
  ∀ q, UserByte s q → old.get? q ≠ m.get? q →
    ∃ v : VA, P v ∧ v.toNat < 2^55 ∧ el0WritePA? s v = some q ∧
      ∃ p b, el0WritePA? t v = some p ∧ m.get? q = some b ∧ n.get? p = some b

structure PairedBytes (P : VA → Prop) (s t : State) (m n : Memory) : Prop where
  left : Mirrors P s t s.mem m n
  right : Mirrors P t s t.mem n m

variable {P : VA → Prop} {s t : State} {k l : LinuxK} {m n m' n' : Memory}
  {v w : VA} {q p : Nat}

theorem lowOfNat (h : v.toNat < 2^55) : v.getLsbD 55 = false := by
  rw [← BitVec.testBit_toNat,Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_false_iff_not]
  omega

theorem closedOfP (h : P v) : TagClosed P v := ⟨v,h,rfl⟩

theorem Access.uniqueWrite (a : Access P k s) (hv : P v)
    (lv : v.toNat < 2^55) (lw : w.toNat < 2^55)
    (x : el0WritePA? s v = some q) (y : el0WritePA? s w = some q) : v = w := by
  have eq := a.alias v w q (closedOfP hv) x (lowOfNat lw) (.inr (.inl y))
  unfold TagAlias at eq
  apply BitVec.eq_of_toNat_eq
  omega

theorem Mirrors.advance (old : Mirrors P s t s.mem m n) (access : Access P l t)
    (forward : Mirrors P s t m m' n') (backward : Mirrors P t s n n' m') :
    Mirrors P s t s.mem m' n' := by
  intro x byte diff
  by_cases e : m.get? x = m'.get? x
  · obtain ⟨u,hu,lo,wr,y,b,wr',a,z⟩ := old x byte (fun h => diff (h.trans e))
    by_cases d : n.get? y = n'.get? y
    · exact ⟨u,hu,lo,wr,y,b,wr',e.symm.trans a,d.symm.trans z⟩
    obtain ⟨u',_,lo',w',y',b',w'',f,g⟩ :=
      backward y ⟨u,lowOfNat lo,.inr (.inl wr')⟩ d
    obtain rfl := access.uniqueWrite hu lo lo' wr' w'
    obtain rfl := Option.some.inj (wr.symm.trans w'')
    exact ⟨u,hu,lo,wr,y,b',wr',g,f⟩
  · exact forward x byte e

theorem PairedBytes.start (a : ∀ x, UserByte s x → m.get? x = s.mem.get? x)
    (b : ∀ y, UserByte t y → n.get? y = t.mem.get? y) : PairedBytes P s t m n :=
  ⟨fun x h d => (d (a x h).symm).elim,fun y h d => (d (b y h).symm).elim⟩

theorem PairedBytes.advance (h : PairedBytes P s t m n) (left : Access P k s)
    (right : Access P l t) (f : Mirrors P s t m m' n') (g : Mirrors P t s n n' m') :
    PairedBytes P s t m' n' :=
  ⟨h.left.advance right f g,h.right.advance left g f⟩

end CertiFFI.Card.Interrupt
end
