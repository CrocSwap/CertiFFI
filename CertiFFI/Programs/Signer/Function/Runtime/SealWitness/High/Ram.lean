/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.High.Bytes
public import CertiFFI.Card.OS.Standard.V1W11M.LayoutDefs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
open ArchWitness
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Cycle
open ProgramWitness
set_option autoImplicit false
set_option maxRecDepth 20000

/-- The lower tables occupy 1032 pages. The empty upper root needs one more. -/
def tables (x : Nat) := root ≤ x ∧ x < root + ((1032 + 1) * 4096)

def data (x : Nat) : Prop :=
  ∃ p < 0x80200, (pageClass (4096*p)).isSome = true ∧
    ∃ i < 4096, 0x400000000 + 4096*p + i = x

def ram : List Nat :=
  (List.range ((1032 + 1) * 4096)).map (root + ·) ++
  ((List.range 0x80200).filter fun p => (pageClass (4096*p)).isSome).flatMap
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

/-- Slot number relative to the root. Pages 0, 1, 2–4, 5–1028 are the four levels of the program
window, pages 0, 1030, 1031, 1029 those of the stack window. Page 1032 is the empty upper root. -/
def slot (n : Nat) : BitVec 64 := BitVec.ofNat 64 (
  if n = 451 then root + 4096 + 3
  else if n = 511 then root + 1030*4096 + 3
  else if 616 ≤ n ∧ n < 619 then root + (n-616+2)*4096 + 3
  else if 1177 ≤ n ∧ n < 2201 then root + (n-1177+5)*4096 + 3
  else if 2560 ≤ n ∧ n < 1030*512 then leaf ((n-2560)*4096)
  else if n = 1030*512 + 511 then root + 1031*4096 + 3
  else if n = 1031*512 + 91 then root + 1029*4096 + 3
  else 0)

theorem slotLeaf {n : Nat} (h : 2560 ≤ n ∧ n < 1030*512) :
    slot n = BitVec.ofNat 64 (leaf ((n-2560)*4096)) := by
  unfold slot; (repeat' split) <;> first | omega | rfl

theorem slotZero {n : Nat} (a : n ≠ 451) (b : n ≠ 511) (c : ¬(616 ≤ n ∧ n < 619))
    (d : ¬(1177 ≤ n ∧ n < 2201)) (e : ¬(2560 ≤ n ∧ n < 1030*512)) (f : n ≠ 1030*512 + 511)
    (g : n ≠ 1031*512 + 91) : slot n = 0 := by
  unfold slot; (repeat' split) <;> first | omega | rfl

def byteH (x : Nat) : BitVec 8 :=
  if x < root then highByte (BitVec.ofNat 64 (x-0x400000000))
  else (slot ((x-root)/8)).extractLsb' ((x-root)%8*8) 8

def memH : Memory := ram.foldl (fun a j => a.insert j (byteH j)) ∅

/-- Arguments of the signing call: output buffer and inputs in the caller's frame on the stack. -/
def startX (i : Fin 31) : BitVec 64 :=
  match i.val with
  | 0 => stk 0x1f240
  | 1 => stk 0x1f200
  | 2 => stk 0x1f220
  | 30 => up (bias + Facts.postSealRootOff)
  | _ => 0

/-- The landed start state with program counter, stack, arguments and thread pointer in the two windows. -/
def start (m : Memory) : State :=
  let s := initial .ctKernel m
  { s with regs := { s.regs with
      _PC := up (bias + Facts.ct.envelope)
      SP_EL0 := stk 0x1f000
      gpr := Vector.ofFn startX
      bank_BitVec_64 := s.regs.bank_BitVec_64.set .TPIDR_EL0 (up 0x50000800)
      bank_BitVec_128 := s.regs.bank_BitVec_128.set .TTBR1_EL2 (BitVec.ofNat 128 (root + 1032 * 0x1000)) } }
def stateH : State := start memH

private theorem lookup_aux (x : Nat) (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) :
    (l.foldl (fun a j => a.insert j (byteH j)) m).get? x =
      if x ∈ l then some (byteH x) else m.get? x := by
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
    stateH.mem.get? x = some (byteH x) := by
  have projection : ∀ m, (start m).mem = m := fun _ => rfl
  rw [stateH, projection]
  rw [memH, lookup_aux, ite_eq_left ((in_ram x).mpr h)]

theorem backed {x : Nat} (h : tables x ∨ data x) : BackedRam stateH x := by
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

end CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
end
