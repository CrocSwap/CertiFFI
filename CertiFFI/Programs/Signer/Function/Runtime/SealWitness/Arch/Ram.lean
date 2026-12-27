/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.State
public import CertiFFI.Card.OS.Standard.V1W11M.LayoutDefs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
variable {bt : ProgramWitness.Boot}
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Cycle
open ProgramWitness
set_option autoImplicit false
set_option maxRecDepth 20000

/-- The lower tables occupy 1028 pages. The empty upper root needs one more. -/
def tables (x : Nat) := root ≤ x ∧ x < root + ((1028 + 1) * 4096)

def data (x : Nat) : Prop :=
  ∃ p < 0x80000, (pageClass (4096*p)).isSome = true ∧
    ∃ i < 4096, 0x400000000 + 4096*p + i = x

def ram : List Nat :=
  (List.range ((1028 + 1) * 4096)).map (root + ·) ++
  ((List.range 0x80000).filter fun p => (pageClass (4096*p)).isSome).flatMap
    fun p => (List.range 4096).map (0x400000000 + 4096*p + ·)

theorem in_ram (x : Nat) : x ∈ ram ↔ tables x ∨ data x := by
  simp only [ram, List.mem_append, List.mem_range, List.mem_map, List.mem_flatMap, List.mem_filter]
  unfold tables data
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨p, ⟨hp, hc⟩, h⟩)
    · left; omega
    · exact .inr ⟨p, hp, hc, h⟩
  · rintro (h | ⟨p, hp, hc, h⟩)
    · exact .inl ⟨x-root, by omega, by omega⟩
    · exact .inr ⟨p, ⟨hp, hc⟩, h⟩

def leaf (v : Nat) : Nat :=
  match pageClass v with
  | none => 0
  | some (w,x) => 0x400000000 + v + (if w then 0x743 else 0x7c3) +
      (if x then 0 else 2^54)

/-- Slot number relative to the root. Pages 0, 1, 2–3, 4–1027
cover the four levels. Page 1028 is the empty upper root. -/
def slot (n : Nat) : BitVec 64 := BitVec.ofNat 64 (
  if n = 0 then root + 4096 + 3
  else if 512 ≤ n ∧ n < 514 then root + (n-512+2)*4096 + 3
  else if 1024 ≤ n ∧ n < 2048 then root + (n-1024+4)*4096 + 3
  else if 2048 ≤ n ∧ n < 1028*512 then leaf ((n-2048)*4096)
  else 0)

def byteOf (bt : ProgramWitness.Boot) (x : Nat) : BitVec 8 :=
  if x < root then dataOf bt (BitVec.ofNat 64 (x-0x400000000))
  else (slot ((x-root)/8)).extractLsb' ((x-root)%8*8) 8

def memoryOf (bt : ProgramWitness.Boot) : Memory := ram.foldl (fun a j => a.insert j (byteOf bt j)) ∅
def stateOf (bt : ProgramWitness.Boot) : State := initial bt (memoryOf bt)

/-- The seal instance, under its original names. -/
abbrev memory : Memory := memoryOf .seal
abbrev state : State := stateOf .seal

private theorem lookup_aux (x : Nat) (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) :
    (l.foldl (fun a j => a.insert j (byteOf bt j)) m).get? x =
      if x ∈ l then some (byteOf bt x) else m.get? x := by
  revert m
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
    intro m
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h : a = x
    · subst a; simp [Std.ExtHashMap.get?_eq_getElem?]
    · simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, h, Ne.symm h]

theorem lookup {x : Nat} (h : tables x ∨ data x) :
    (stateOf bt).mem.get? x = some (byteOf bt x) := by
  have projection : ∀ m, (initial bt m).mem = m := fun _ => rfl
  rw [stateOf, projection]
  rw [memoryOf, lookup_aux, ite_eq_left ((in_ram x).mpr h)]

theorem backed {x : Nat} (h : tables x ∨ data x) : BackedRam (stateOf bt) x := by
  refine ⟨?_, ?_⟩
  · rw [lookup h]; rfl
  · have lo : 0x400000000 ≤ x := by
      rcases h with ⟨h,_⟩ | ⟨p, _, _, i, _, rfl⟩
      · exact Nat.le_trans (by decide : 0x400000000 ≤ root) h
      · omega
    unfold isMMIO
    rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne,
      Nat.shiftRight_eq_div_pow]
    have g : GIC_BASE.toNat < 65536 := by decide
    have u : UART_BASE.toNat < 65536 := by decide
    omega

end CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
end
