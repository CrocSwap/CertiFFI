/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.SnapshotCall

/-! Values surviving a call. A slot address always refers to the entry SP,
including during a split allocation. A spill describes actual bytes. Reading
those bytes also requires normality and a low address at the load. -/
open IsaWitness.Release.Export.SvebM1b (pair16)
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.Saved
open CertiFFI.Card CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

abbrev Word := BitVec 64
abbrev Reg := Fin 31

def addr (sp : Word) (off : Int) : Word := sp + BitVec.ofInt 64 off

/-- The byte predicate is definitionally the byte field of ReadOK. -/
def Spill (V : Walk.Bytes) (p : Word) (n : Nat) (x : BitVec (n*8)) : Prop :=
  ∀ i < n, V (p + BitVec.ofNat 64 i) = some (x.extractLsb' (8 * i) 8)

variable {V U : Walk.Bytes} {p : Word} {n : Nat} {x : BitVec (n*8)} {lo hi : Word}

theorem Spill.carry (h : Spill V p n x)
    (eq : ∀ i < n, U (p + BitVec.ofNat 64 i) = V (p + BitVec.ofNat 64 i)) :
    Spill U p n x :=
  fun i lt => (eq i lt).trans (h i lt)

theorem Spill.read (h : Spill V p n x) {s : State}
    (normal : ∀ i < n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf
      (seeReset s) (p + BitVec.ofNat 64 i))
    (low : p.toNat + n ≤ 2^55) : ReadOK s V p n x :=
  ⟨h,normal,low⟩

theorem Spill.store (V : Walk.Bytes) (p : Word) (n : Nat) (x : BitVec (n*8))
    (small : n ≤ 2^64) :
    Spill (Walk.patch V p n (fun i => x.extractLsb' (8 * i) 8)) p n x := by
  intro i lt
  unfold Walk.patch
  rw [show p + BitVec.ofNat 64 i - p = BitVec.ofNat 64 i by bv_omega,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt small),ite_eq_left lt]

private theorem lower (a b : Word) (i : Nat) (lt : i < 8) :
    (pair16 a b).extractLsb' (8 * i) 8 = a.extractLsb' (8 * i) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [pair16,BitVec.getLsbD_extractLsb',BitVec.getLsbD_cast,BitVec.getLsbD_append,
    ite_eq_left (show 8 * i+j < 64 by omega)]

private theorem upper (a b : Word) (i : Nat) :
    (pair16 a b).extractLsb' (8 * (8 + i)) 8 = b.extractLsb' (8 * i) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [pair16,BitVec.getLsbD_extractLsb',BitVec.getLsbD_cast,BitVec.getLsbD_append,
    ite_eq_right (show ¬8 * (8 + i)+j < 64 by omega),show 8 * (8 + i)+j-64 = 8 * i+j by omega]

theorem Spill.split (h : Spill V p 16 (pair16 lo hi)) :
    Spill V p 8 lo ∧ Spill V (p + 8#64) 8 hi := by
  constructor
  · intro i lt
    rw [h i (by omega),lower _ _ i lt]
  · intro i lt
    rw [BitVec.add_assoc,← BitVec.ofNat_add,h _ (by omega),upper]

theorem Spill.pair (a : Spill V p 8 lo) (b : Spill V (p + 8#64) 8 hi) :
    Spill V p 16 (pair16 lo hi) := by
  intro i lt
  by_cases low : i < 8
  · rw [a i low,lower _ _ i low]
  · obtain ⟨j,hj,rfl⟩ : ∃ j < 8, i = 8+j := ⟨i-8,by omega,by omega⟩
    rw [upper,BitVec.ofNat_add,← BitVec.add_assoc]
    exact b j hj

inductive Location where
  | reg (r : Reg)
  | slot (off : Int)
  deriving DecidableEq, Repr

/-- The source may be any entry register, including the original LR. -/
structure Binding where
  src : Reg
  place : Location
  deriving DecidableEq, Repr

def Holds (a t : StateSnap) (b : Binding) : Prop :=
  match b.place with
  | .reg r => t.g[r.val] = a.g[b.src.val]
  | .slot off => Spill t.V (addr a.sp off) 8 a.g[b.src.val]

structure Live (a t : StateSnap) (delta : Int) (bs : List Binding) : Prop where
  sp : t.sp = addr a.sp delta
  value : ∀ b ∈ bs, Holds a t b

/-- Register effects are selected by the proved child postcondition. -/
structure Restored (a t : StateSnap) (keeps : Reg → Prop) : Prop where
  sp : t.sp = a.sp
  lr : t.g[30] = a.g[30]
  reg : ∀ r : Reg, keeps r → t.g[r.val] = a.g[r.val]

variable {a t u : StateSnap} {bs : List Binding} {delta : Int} {keeps : Reg → Prop}

theorem Live.start (a : StateSnap) (rs : List Reg) :
    Live a a 0 (rs.map fun r => ⟨r,.reg r⟩) := by
  refine ⟨by simp [addr],?_⟩
  intro b hb
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hb
  rfl

theorem Live.adjust (h : Live a t delta bs) {next : Int}
    (sp : u.sp = addr a.sp next) (regs : u.g = t.g) (mem : u.V = t.V) :
    Live a u next bs := by
  refine ⟨sp,?_⟩
  rintro ⟨r,loc⟩ hb
  have old := h.value _ hb
  cases loc <;> simp only [Holds,regs,mem] at * <;> exact old

/-- Only live locations require equality. A caller can drop dead bindings or
choose a saved copy when a child clobbers the original register. -/
theorem Live.through (h : Live a t delta bs) {next : List Binding}
    (sub : ∀ b ∈ next, b ∈ bs) (sp : u.sp = t.sp)
    (regs : ∀ r j : Reg, (⟨r,.reg j⟩ : Binding) ∈ next → u.g[j.val] = t.g[j.val])
    (mem : ∀ r off, (⟨r,.slot off⟩ : Binding) ∈ next → ∀ i < 8,
      u.V (addr a.sp off + BitVec.ofNat 64 i) = t.V (addr a.sp off + BitVec.ofNat 64 i)) :
    Live a u delta next := by
  refine ⟨sp.trans h.sp,?_⟩
  rintro ⟨r,j|off⟩ hb
  · exact (regs r j hb).trans (h.value _ (sub _ hb))
  · exact Spill.carry (V := t.V) (U := u.V) (p := addr a.sp off) (n := 8) (x := a.g[r.val]) (h.value _ (sub _ hb)) (mem r off hb)

theorem Live.child (h : Live a t delta bs) {next : List Binding} {pc : Word}
    (sub : ∀ b ∈ next, b ∈ bs) (child : Restored (linked pc t) u keeps)
    (safe : ∀ r j : Reg, (⟨r,.reg j⟩ : Binding) ∈ next → j.val ≠ 30 ∧ keeps j)
    (mem : ∀ r off, (⟨r,.slot off⟩ : Binding) ∈ next → ∀ i < 8,
      u.V (addr a.sp off + BitVec.ofNat 64 i) = t.V (addr a.sp off + BitVec.ofNat 64 i)) :
    Live a u delta next := by
  apply h.through sub child.sp _ mem
  intro r j hj
  obtain ⟨ne,k⟩ := safe r j hj
  rw [child.reg j k]
  simp [linked,Ne.symm ne]

theorem Live.finish (h : Live a t 0 bs)
    (lr : (⟨30,.reg 30⟩ : Binding) ∈ bs)
    (all : ∀ r, keeps r → (⟨r,.reg r⟩ : Binding) ∈ bs) :
    Restored a t keeps :=
  ⟨by simpa [addr] using h.sp,h.value _ lr,fun r k => h.value _ (all r k)⟩

end CertiFFI.Card.Entry.CallSafety.Saved
end
