/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Base.Tools.InputDecide
public import CertiFFI.Card.Tests.State.W11.Ram
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep
/-!
# Single-transfer witness states

All generated A3–A5 fixtures vary only the page contents, GPRs, SP and page permission.
The writable variant updates the W11 leaf descriptor at 0x3000.
-/

@[expose] public noncomputable section
open CertiFFI.Card.Tests.State.W11
set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.SynCore
open CertiFFI.Card.Tests.State
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions

class Input where
  pageByte : Nat → BitVec 8
  gpr : Vector (BitVec 64) 31
  sp : BitVec 64
  writable : Bool

variable [d : Input]
open Input (pageByte)

/-- Physical memory: W11's table pages; the code page holds the card. -/
def byteC (x : Nat) : BitVec 8 :=
  if x / 4096 = 32 then pageByte (x % 4096) else
    if d.writable then (if x = 0x3000 then 0x43#8 else W11.byte x) else W11.byte x

/-- The entry state: W11 with the sealed card page, PC at the card and `SSBS = 1`. -/
def stS : State :=
  { W11.st with
    regs := { W11.st.regs with
      _PC := 0x48#64
      SP_EL0 := d.sp
      gpr := d.gpr
      bank_BitVec_64 := (W11.st.regs.bank_BitVec_64.set .CTR_EL0 0x9444c004#64).set .CNTFRQ_EL0
        1000000000#64
      PSTATE := { W11.st.regs.PSTATE with SSBS := 1#1 } }
    mem := W11.ram.foldl (fun m x => m.insert x (byteC x)) ∅ }

private theorem lookup_aux (x : Nat) (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) :
    (l.foldl (fun a j => a.insert j (byteC j)) m).get? x =
      if x ∈ l then some (byteC x) else m.get? x := by
  revert m
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
    intro m
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h : a = x
    · subst a; simp [Std.ExtHashMap.get?_eq_getElem?]
    · simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, h, Ne.symm h]

theorem lookup (x : Nat) :
    stS.mem.get? x = if x ∈ W11.ram then some (byteC x) else none := by
  unfold stS
  dsimp only
  rw [lookup_aux, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]

theorem mem : memOf stS = byteC := by
  funext x
  change stS.mem.getD x 0 = _
  simp only [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, lookup]
  split
  · rfl
  · rename_i h
    rw [W11.in_ram] at h
    change 0#8 = byteC x
    have h32 : ¬ x / 4096 = 32 := by omega
    have h3 : ¬ x = 0x3000 := by omega
    simp only [byteC, h32, h3, ite_false, ite_self]
    unfold W11.byte W11.word
    split
    · repeat' first | split | omega | simp
    · rfl

private theorem backed (x : Nat) (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) :
    BackedRam stS x := by
  refine ⟨?_, ?_⟩
  · rw [lookup, ite_eq_left ((W11.in_ram x).mpr h)]; rfl
  · unfold isMMIO
    have hx : x >>> 16 = 0 ∨ x >>> 16 = 2 := by rw [Nat.shiftRight_eq_div_pow]; omega
    rcases hx with hx | hx <;> rw [hx] <;> decide

/-- The table pages are W11's: below the code page the two memories agree. -/
private theorem byteC_tables (x : Nat) (h : x < 0x20000) (h0 : x ≠ 0x3000) : byteC x = W11.byte x
    := by
  have h32 : ¬ x / 4096 = 32 := by omega
  simp only [byteC, h32, h0, ite_false, ite_self]

theorem pc : stS.regs._PC = 0x48#64 := by input_decide
theorem el : stS.regs.PSTATE.EL = 0#2 := by input_decide
theorem btype : stS.regs.PSTATE.BTYPE = 0#2 := by input_decide
theorem il : stS.regs.PSTATE.IL = 0#1 := by input_decide
theorem btypeNext : Register.BTypeNext.get stS.regs = 0#2 := by input_decide
theorem ssbs : stS.regs.PSTATE.SSBS = 1#1 := by input_decide
theorem dit : stS.regs.PSTATE.DIT = 0#1 := by input_decide

section ClosedForms

/-- Closed form of `backed` (C17, hypothesis-free); its precondition is inhabited:
`backed_F_nonempty`. -/
theorem backed_F (p : {q : Nat // q < 0x4000 ∨ (0x20000 ≤ q ∧ q < 0x21000)}) :
    BackedRam stS p.1 :=
  @backed d p.1 p.2

omit d in
theorem backed_F_nonempty : Nonempty {q : Nat // q < 0x4000 ∨ (0x20000 ≤ q ∧ q < 0x21000)} :=
  ⟨⟨0, .inl (by decide)⟩⟩

/-- Closed form of `byteC_tables` (C17, hypothesis-free); its precondition is inhabited:
`byteC_tables_F_nonempty`. -/
theorem byteC_tables_F (p : {q : Nat // (q < 0x20000) ∧ (q ≠ 0x3000)}) :
    byteC p.1 = W11.byte p.1 :=
  @byteC_tables d p.1 p.2.1 p.2.2

omit d in
theorem byteC_tables_F_nonempty : Nonempty {q : Nat // (q < 0x20000) ∧ (q ≠ 0x3000)} :=
  ⟨⟨0, by decide⟩⟩

end ClosedForms

end CertiFFI.Card.Rules.Release.Export.SynCore
