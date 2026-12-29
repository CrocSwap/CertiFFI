import OpenDoor.bytesum
import OpenDoor.bytesum.Paths
import CertiFFI.Card.Entry.CallSafety.GuardedAnywhere
import CertiFFI.Card.Entry.CallSafety.LoopScalar
import CertiFFI.Card.Entry.CallSafety.WorksRules

/-! The function bytesum in a program that Linux may load at any address, compiled with `gcc -O2` on Ubuntu and nothing else. A loop writes a local array of
8 bytes, a second loop adds its elements. gcc also copies the stack guard behind the array and checks the copy before the return. -/
noncomputable section
namespace OpenDoor.bytesum
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 16000
set_option maxHeartbeats 200000
open Steps.bytesum

/-! ## 1. The model, and the slot -/

/-- Byte `i` of x. Byte 0 is the lowest. -/
def part (x : BitVec 64) (i : Nat) : BitVec 8 := x.extractLsb' (8 * i) 8

/-- What the function returns: the sum of the 8 bytes of x. -/
def model (x : BitVec 64) : BitVec 64 :=
  (part x 0).setWidth 64 + (part x 1).setWidth 64 + (part x 2).setWidth 64 + (part x 3).setWidth 64 +
  (part x 4).setWidth 64 + (part x 5).setWidth 64 + (part x 6).setWidth 64 + (part x 7).setWidth 64

/-- The sum of the first `i` bytes: what x0 holds after `i` rounds of the second loop. -/
def sumTo (x : BitVec 64) : Nat → BitVec 64
  | 0 => 0#64
  | i + 1 => sumTo x i + (part x i).setWidth 64

theorem sumAll (x : BitVec 64) : sumTo x 8 = model x := by
  simp only [sumTo, model, BitVec.zero_add]

/-- The slot, counted from the load address: in these 8 bytes of the section .got the loader writes the address of the guard. The code computes it: 0x1f000 + 4072. -/
def slot : Nat := 0x1ffe8
/-- Where the slot stands in memory. -/
def place_ (base : BitVec 64) : BitVec 64 := base + BitVec.ofNat 64 slot

/-- The load address: the start of a page, below 2^54. -/
class Moved (base : BitVec 64) : Prop where
  page : base.toNat % 4096 = 0
  low : base.toNat < 2^54
theorem slotLow (base : BitVec 64) [m : Moved base] : (place_ base).toNat + 8 ≤ 2^55 := by
  have := m.low
  simp only [place_, slot, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
theorem slotEven (base : BitVec 64) [m : Moved base] : (place_ base).toNat % 8 = 0 := by
  have := m.low; have := m.page
  simp only [place_, slot, BitVec.toNat_add, BitVec.toNat_ofNat]; omega


/-- The data that the function may touch: its 32 bytes of stack, the slot and the guard. -/
abbrev scope (base bottom guard : BitVec 64) : BitVec 64 → Prop := Claim.GuardScope bottom 32 (place_ base) guard

variable {base : BitVec 64} [Moved base]

/-! ## 2. The stack. `bottom` is the lowest byte of its 32 bytes:  0 to 7: the array | 8: the copy of the guard | 16: x29 | 24: x30
The caller promises that the stack can be written, and nothing about what it holds. So an element is known from its store on, never before. -/

/-- The first `i` elements hold the first `i` bytes of x. -/
def Filled (V : Bytes) (bottom x : BitVec 64) (i : Nat) : Prop :=
  ∀ j < i, Saved.Spill V (bottom + BitVec.ofNat 64 j) 1 (part x j)

/-- One more element: the store at place `i`. -/
theorem Filled.push {V : Bytes} {bottom x p : BitVec 64} {i : Nat} {d : BitVec 8} (old : Filled V bottom x i) (hi : i < 8)
    (h : p = bottom + BitVec.ofNat 64 i) (hd : d = part x i) :
    Filled (patch V p 1 (fun j => d.extractLsb' (8 * j) 8)) bottom x (i + 1) := by
  intro j hj
  by_cases e : j = i
  · subst e h hd
    exact Saved.Spill.store V _ 1 _ (by decide)
  · exact StackGuard.carry (old j (by omega)) (by omega) (by omega) h _

/-! ## 3. Registers -/

/-- The parts of a state that is written out. With VARIABLES in the four places Lean has nothing to compare. Without this lemma it compares whole states,
the new SP with the old one among them, and does not come back (after `sub sp` even the kernel does not). -/
theorem parts {a : StateSnap} {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes} (h : a = ⟨g, sp, fl, V⟩) :
    a.g = g ∧ a.sp = sp ∧ a.V = V := by
  subst h; exact ⟨rfl, rfl, rfl⟩

/-- mov x1, #1 (For #0 the library has `Transfer.zeroX`.) -/
theorem oneX (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_Z ⟨1, 0, 1, 1⟩ g = 1#64 := by
  change KitL1.moveWideG .MoveWideOp_Z ⟨1, 0, 1, 1⟩ (Vector.replicate 31 0) = 1#64
  decide +kernel

/-- `cmp` writes no register: the number 31 stands for "nowhere". -/
theorem nowhere (g : Vector (BitVec 64) 31) (y : BitVec 64) : g.setIfInBounds 31 y = g := by
  apply Vector.ext
  intro j hj
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]

/-- cmp x1, #9 -/
theorem flags (g : Vector (BitVec 64) 31) (pc sp : BitVec 64) :
    (KitL1.addSubImmU true ⟨1, 31, 1, 9, 0⟩ (snapRegs pc g sp 0#4)).2 = FlagValue.arithmetic true g[1] 9#64 := rfl

/-- add x3, x2, x1 -/
theorem add21 (g : Vector (BitVec 64) 31) : (AddSubShift.result false false ⟨1, 0, 1, 0, 2, 3⟩ (KitL1.onGpr g)).1 = g[2] + g[1] := by
  simpa using Scalar.addLslX g 1 2 3 0 (by decide) (by decide)

/-- add x0, x0, x3 -/
theorem add03 (g : Vector (BitVec 64) 31) : (AddSubShift.result false false ⟨1, 0, 3, 0, 0, 0⟩ (KitL1.onGpr g)).1 = g[0] + g[3] := by
  simpa using Scalar.addLslX g 3 0 0 0 (by decide) (by decide)

section
variable (t : StateSnap)

/-! Before the first loop. `d2` is the address of the guard, loaded from the slot, `d6` the guard. -/
variable (d2 d6 : BitVec 64)

theorem snap_regs (g : Vector (BitVec 64) 31) (p : BitVec 64) (fl : Option (BitVec 4)) (V) : (StateSnap.mk g p fl V).g = g := rfl
theorem snap_memory (g : Vector (BitVec 64) 31) (p : BitVec 64) (fl : Option (BitVec 4)) (V) : (StateSnap.mk g p fl V).V = V := rfl
theorem snap_sp (g : Vector (BitVec 64) 31) (p : BitVec 64) (fl : Option (BitVec 4)) (V) : (StateSnap.mk g p fl V).sp = p := rfl
theorem base31 (g : Vector (BitVec 64) 31) (p : BitVec 64) : baseOf g p 31 = p := rfl
theorem base1 (g : Vector (BitVec 64) 31) (p : BitVec 64) : baseOf g p 1 = g[1] := rfl

/-- adrp x1, 0x1f000, at its two places -/
theorem page1 [m : Moved base] (g : Vector (BitVec 64) 31) (sp : BitVec 64) :
    KitL1.addrRelU true (AddressRelative.Adrp.operands ⟨3, 7, 1⟩) (snapRegs (site (image base) 1) g sp 0#4) = base + 0x1f000#64 := by
  have at_ : site (image base) 1 = base + BitVec.ofNat 64 (0x860 + 4 * 1) := Claim.Memory.pc_moved (addr := 0x860) (i := 1) (t := listing) rfl
  rw [at_]
  exact Claim.Memory.adrp_moved m.page g ⟨3, 7, 1⟩ (0x860 + 4 * 1) sp (destPage := 0x1f000) (by decide +kernel)
theorem page24 [m : Moved base] (g : Vector (BitVec 64) 31) (sp : BitVec 64) :
    KitL1.addrRelU true (AddressRelative.Adrp.operands ⟨3, 7, 1⟩) (snapRegs (site (image base) 24) g sp 0#4) = base + 0x1f000#64 := by
  have at_ : site (image base) 24 = base + BitVec.ofNat 64 (0x860 + 4 * 24) := Claim.Memory.pc_moved (addr := 0x860) (i := 24) (t := listing) rfl
  rw [at_]
  exact Claim.Memory.adrp_moved m.page g ⟨3, 7, 1⟩ (0x860 + 4 * 24) sp (destPage := 0x1f000) (by decide +kernel)
/-- mov x2, sp -/
theorem copySP (g : Vector (BitVec 64) 31) (pc sp : BitVec 64) : (KitL1.addSubImmU false ⟨1, 2, 31, 0, 0⟩ (snapRegs pc g sp 0#4)).1 = sp :=
  (Transfer.addSP _ _ _ _ _).trans (BitVec.add_zero _)

theorem E0 : (path0.after0 (image base) t).g = t.g := snap_regs _ _ _ _
theorem E1 : (path0.after1 (image base) t).g = t.g.setIfInBounds 1 (base + 0x1f000#64) := by
  have h : (path0.after1 (image base) t).g = (path0.after0 (image base) t).g.setIfInBounds 1 (base + 0x1f000#64) := congrArg ((path0.after0 (image base) t).g.setIfInBounds 1) (page1 _ _)
  rw [h, E0]
theorem E2 : (path0.after2 (image base) t d2).g = (path0.after1 (image base) t).g.setIfInBounds 1 d2 := congrArg ((path0.after1 (image base) t).g.setIfInBounds 1) (Transfer.loadX d2)
theorem S2 : (path0.after2 (image base) t d2).sp = (path0.after0 (image base) t).sp := (snap_sp _ _ _ _ : _ = (path0.after1 (image base) t).sp).trans (snap_sp _ _ _ _)
theorem E3 : (path0.after3 (image base) t d2).g = (path0.after2 (image base) t d2).g.setIfInBounds 2 (path0.after0 (image base) t).sp :=
  congrArg ((path0.after2 (image base) t d2).g.setIfInBounds 2) ((copySP _ _ _).trans (S2 t d2))
theorem S3 : (path0.after3 (image base) t d2).sp = (path0.after0 (image base) t).sp := (snap_sp _ _ _ _ : _ = (path0.after2 (image base) t d2).sp).trans (S2 t d2)
theorem E4 : (path0.after4 (image base) t d2).g = (path0.after3 (image base) t d2).g := snap_regs _ _ _ _
theorem S4 : (path0.after4 (image base) t d2).sp = (path0.after0 (image base) t).sp := (snap_sp _ _ _ _ : _ = (path0.after3 (image base) t d2).sp).trans (S3 t d2)
theorem E5 : ∃ y, (path0.after5 (image base) t d2).g = (path0.after4 (image base) t d2).g.setIfInBounds 29 y := ⟨_, snap_regs _ _ _ _⟩
theorem S5 : (path0.after5 (image base) t d2).sp = (path0.after0 (image base) t).sp := (snap_sp _ _ _ _ : _ = (path0.after4 (image base) t d2).sp).trans (S4 t d2)
theorem E6 : (path0.after6 (image base) t d2 d6).g = (path0.after5 (image base) t d2).g.setIfInBounds 3 d6 := congrArg ((path0.after5 (image base) t d2).g.setIfInBounds 3) (Transfer.loadX d6)
theorem S6 : (path0.after6 (image base) t d2 d6).sp = (path0.after0 (image base) t).sp := (snap_sp _ _ _ _ : _ = (path0.after5 (image base) t d2).sp).trans (S5 t d2)
theorem E7 : (path0.after7 (image base) t d2 d6).g = (path0.after6 (image base) t d2 d6).g := snap_regs _ _ _ _
theorem S7 : (path0.after7 (image base) t d2 d6).sp = (path0.after0 (image base) t).sp := (snap_sp _ _ _ _ : _ = (path0.after6 (image base) t d2 d6).sp).trans (S6 t d2 d6)
theorem E8 : ∃ y, (path0.after8 (image base) t d2 d6).g = (path0.after7 (image base) t d2 d6).g.setIfInBounds 3 y := ⟨_, snap_regs _ _ _ _⟩
theorem E9 : (path0.out (image base) t d2 d6).g = (path0.after8 (image base) t d2 d6).g.setIfInBounds 1 1#64 := congrArg ((path0.after8 (image base) t d2 d6).g.setIfInBounds 1) (oneX _)
theorem S9 : (path0.out (image base) t d2 d6).sp = (path0.after0 (image base) t).sp :=
  ((snap_sp _ _ _ _ : _ = (path0.after8 (image base) t d2 d6).sp).trans (snap_sp _ _ _ _ : _ = (path0.after7 (image base) t d2 d6).sp)).trans (S7 t d2 d6)
theorem V3 : (path0.after3 (image base) t d2).V = t.V :=
  (snap_memory _ _ _ _ : _ = (path0.after2 (image base) t d2).V).trans ((snap_memory _ _ _ _ : _ = (path0.after1 (image base) t).V).trans
    ((snap_memory _ _ _ _ : _ = (path0.after0 (image base) t).V).trans (snap_memory _ _ _ _)))
theorem V6 : (path0.after6 (image base) t d2 d6).V = (path0.after4 (image base) t d2).V := (snap_memory _ _ _ _ : _ = (path0.after5 (image base) t d2).V).trans (snap_memory _ _ _ _)
theorem V9 : (path0.out (image base) t d2 d6).V = (path0.after7 (image base) t d2 d6).V := (snap_memory _ _ _ _ : _ = (path0.after8 (image base) t d2 d6).V).trans (snap_memory _ _ _ _)

theorem enterNumbers : (path0.out (image base) t d2 d6).g[1] = 1#64 ∧ (path0.out (image base) t d2 d6).g[2] = (path0.after0 (image base) t).sp ∧
    ∀ j (hj : j < 31), j ≠ 1 → j ≠ 2 → j ≠ 3 → j ≠ 29 → (path0.out (image base) t d2 d6).g[j] = t.g[j] := by
  obtain ⟨y, h5⟩ := E5 (base := base) t d2
  obtain ⟨z, h8⟩ := E8 (base := base) t d2 d6
  refine ⟨?_, ?_, fun j hj a b c d => ?_⟩
  · simp only [E9, Vector.getElem_setIfInBounds_self]
  · simp (disch := omega) only [E9, h8, E7, E6, h5, E4, E3, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
  · simp (disch := omega) only [E9, h8, E7, E6, h5, E4, E3, E2, E1, Vector.getElem_setIfInBounds_ne]

section
variable {t} {bottom : BitVec 64} (down : (path0.after0 (image base) t).sp = bottom + BitVec.ofNat 64 0)
include down
theorem at16 : (path0.after0 (image base) t).sp + BitVec.ofInt 64 16 = bottom + BitVec.ofNat 64 16 := FrameSlots.move down (by decide)
theorem at8 : (path0.after0 (image base) t).sp + BitVec.ofInt 64 8 = bottom + BitVec.ofNat 64 8 := FrameSlots.move down (by decide)

/-- stp x29, x30, [sp, #16] and str x3, [sp, #8]: the slots before the first loop, and nothing outside has changed. -/
theorem enterSlots : Saved.Spill (path0.out (image base) t d2 d6).V (bottom + BitVec.ofNat 64 8) 8 d6 ∧
    Saved.Spill (path0.out (image base) t d2 d6).V (bottom + BitVec.ofNat 64 16) 8 t.g[29] ∧
    Saved.Spill (path0.out (image base) t d2 d6).V (bottom + BitVec.ofNat 64 24) 8 t.g[30] ∧
    Versions.Effect t.V (path0.after4 (image base) t d2).V bottom 32 ∧
    Versions.Effect t.V (path0.out (image base) t d2 d6).V bottom 32 := by
  have a : (path0.after3 (image base) t d2).g[29] = t.g[29] := by simp (disch := omega) only [E3, E2, E1, Vector.getElem_setIfInBounds_ne]
  have b : (path0.after3 (image base) t d2).g[30] = t.g[30] := by simp (disch := omega) only [E3, E2, E1, Vector.getElem_setIfInBounds_ne]
  have c : (path0.after6 (image base) t d2 d6).g[3] = d6 := by simp only [E6, Vector.getElem_setIfInBounds_self]
  have p16 : (path0.after3 (image base) t d2).sp + BitVec.ofInt 64 16 = bottom + BitVec.ofNat 64 16 := by rw [S3]; exact at16 down
  have p8 : (path0.after6 (image base) t d2 d6).sp + BitVec.ofInt 64 8 = bottom + BitVec.ofNat 64 8 := by rw [S6]; exact at8 down
  have links : Saved.Spill (path0.after4 (image base) t d2).V (bottom + BitVec.ofNat 64 16) 8 t.g[29] ∧
      Saved.Spill (path0.after4 (image base) t d2).V (bottom + BitVec.ofNat 64 24) 8 t.g[30] :=
    FrameSlots.storePair (V := (path0.after3 (image base) t d2).V) ((Versions.storeReg _ 29 (by decide)).trans a) ((Versions.storeReg _ 30 (by decide)).trans b) p16
  have copy : Saved.Spill (path0.after7 (image base) t d2 d6).V (bottom + BitVec.ofNat 64 8) 8 d6 :=
    FrameSlots.storeWord (V := (path0.after6 (image base) t d2 d6).V) ((Versions.storeReg _ 3 (by decide)).trans c) p8
  obtain ⟨f, h⟩ : ∃ f, (path0.after4 (image base) t d2).V = patch (path0.after3 (image base) t d2).V ((path0.after3 (image base) t d2).sp + BitVec.ofInt 64 16) 16 f :=
    ⟨_, snap_memory _ _ _ _⟩
  obtain ⟨f', h'⟩ : ∃ f, (path0.after7 (image base) t d2 d6).V = patch (path0.after6 (image base) t d2 d6).V ((path0.after6 (image base) t d2 d6).sp + BitVec.ofInt 64 8) 8 f :=
    ⟨_, snap_memory _ _ _ _⟩
  have e4 : Versions.Effect t.V (path0.after4 (image base) t d2).V bottom 32 := by
    rw [h, V3]; exact FrameSlots.effect (j := 16) (fun _ _ => rfl) (by decide) (by decide) p16 f
  rw [V9]
  refine ⟨copy, ?_, ?_, e4, ?_⟩
  · rw [h', V6]; exact FrameSlots.carry (j := 8) links.1 (.inr (by decide)) (by decide) p8 f'
  · rw [h', V6]; exact FrameSlots.carry (j := 8) links.2 (.inr (by decide)) (by decide) p8 f'
  · rw [h', V6]; exact FrameSlots.effect (j := 8) e4 (by decide) (by decide) p8 f'
end

/-! One round of the first loop: x3 = the place behind the element, x1 one more, x0 without its lowest byte. -/

theorem fill5 : (path1.after11 (image base) t).g = (t.g.setIfInBounds 3 (t.g[2] + t.g[1])).setIfInBounds 1 (t.g[1] + 1#64) := by
  have a : (path1.after10 (image base) t).g = t.g.setIfInBounds 3 (t.g[2] + t.g[1]) := congrArg (t.g.setIfInBounds 3) (add21 t.g)
  have b : (path1.after11 (image base) t).g = (path1.after10 (image base) t).g.setIfInBounds 1 ((path1.after10 (image base) t).g[1] + 1#64) :=
    congrArg ((path1.after10 (image base) t).g.setIfInBounds 1) (Transfer.addImm _ _ _ _ _ _ (by decide))
  simp (disch := omega) only [b, a, Vector.getElem_setIfInBounds_ne]

theorem fill7 : (path1.after13 (image base) t).g = (path1.after11 (image base) t).g.setIfInBounds 0 (t.g[0] >>> 8) := by
  have a : (path1.after13 (image base) t).g = (path1.after11 (image base) t).g.setIfInBounds 0 ((path1.after11 (image base) t).g[0] >>> 8) :=
    congrArg ((path1.after11 (image base) t).g.setIfInBounds 0) (by
      refine Scalar.lsrX (path1.after12 (image base) t).g 0 0 8 _ _ (by decide) ?_ ?_
      · apply BitVec.eq_of_toNat_eq; decide +kernel
      · apply BitVec.eq_of_toNat_eq; decide +kernel)
  simp (disch := omega) only [a, fill5, Vector.getElem_setIfInBounds_ne]

theorem fillOut : (path1.out (image base) t).g =
    ((t.g.setIfInBounds 3 (t.g[2] + t.g[1])).setIfInBounds 1 (t.g[1] + 1#64)).setIfInBounds 0 (t.g[0] >>> 8) := by
  rw [← fill5 (base := base), ← fill7 (base := base)]
  exact nowhere _ _

/-- The last round: the same, and then mov x1, #1 and mov x0, #0. -/
theorem fillEnd : (path2.out (image base) t).g = ((path1.out (image base) t).g.setIfInBounds 1 1#64).setIfInBounds 0 0#64 ∧
    (path2.out (image base) t).sp = (path1.out (image base) t).sp ∧ (path2.out (image base) t).V = (path1.out (image base) t).V := by
  have same : path2.after15 (image base) t = path1.out (image base) t := rfl
  have p10 := parts (a := path2.after16 (image base) t) rfl
  have p11 := parts (a := path2.out (image base) t) rfl
  rw [p11.1, p11.2.1, p11.2.2, p10.1, p10.2.1, p10.2.2, same, oneX, Transfer.zeroX]
  exact ⟨rfl, rfl, rfl⟩

/-- The branch back is taken exactly when x1 is not 9 yet. -/
theorem fillAgain : ∃ fl, (path1.after14 (image base) t).fl = some fl ∧ condHolds 1 fl = decide (t.g[1] + 1#64 ≠ 9#64) := by
  refine ⟨_, rfl, ?_⟩
  rw [flags]
  change condHolds 1#4 _ = _
  rw [CompareValue.sub_ne (.inr rfl)]
  simp (disch := omega) only [fill7, fill5, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]

/-- The byte that `sturb w0` stores. -/
theorem stored : (path1.out (image base) t).V = patch t.V (baseOf (path1.after11 (image base) t).g (path1.after11 (image base) t).sp 3 + BitVec.ofInt 64 (-1)) 1
    (fun j => (t.g[0].extractLsb' 0 8).extractLsb' (8 * j) 8) := by
  have d : IsaWitness.Forms.Impl.LdstKit.storeData 8 0 (KitL1.onGpr (path1.after11 (image base) t).g) = t.g[0].extractLsb' 0 8 := by
    refine (Claim.Memory.stored_byte _ 0 (by decide)).trans ?_
    change ((path1.after11 (image base) t).g[0]).extractLsb' 0 8 = _
    simp (disch := omega) only [fill5, Vector.getElem_setIfInBounds_ne]
  change patch t.V _ 1 (fun j => (Sail.BitVec.castWidth (m := 8)
    (IsaWitness.Forms.Impl.LdstKit.storeData 8 0 (KitL1.onGpr (path1.after11 (image base) t).g))).extractLsb' (8 * j) 8) = _
  rw [d, KitLoad.castWidth_same]

/-! One round of the second loop. `d` is the byte that it loads. -/

variable (d : BitVec 8)

theorem read13 : (path3.after19 (image base) t).g = (t.g.setIfInBounds 3 (t.g[2] + t.g[1])).setIfInBounds 1 (t.g[1] + 1#64) := fill5 (base := base) t

theorem readOut : (path3.out (image base) t d).g =
    (((t.g.setIfInBounds 3 (t.g[2] + t.g[1])).setIfInBounds 1 (t.g[1] + 1#64)).setIfInBounds 3 (d.setWidth 64)).setIfInBounds 0
      (t.g[0] + d.setWidth 64) := by
  have a : (path3.after20 (image base) t d).g = (path3.after19 (image base) t).g.setIfInBounds 3 (d.setWidth 64) :=
    congrArg ((path3.after19 (image base) t).g.setIfInBounds 3) (Transfer.loadW d (by decide))
  have b : (path3.after21 (image base) t d).g = (path3.after20 (image base) t d).g.setIfInBounds 0 ((path3.after20 (image base) t d).g[0] + (path3.after20 (image base) t d).g[3]) :=
    congrArg ((path3.after20 (image base) t d).g.setIfInBounds 0) (add03 _)
  refine (nowhere (path3.after21 (image base) t d).g _).trans ?_
  simp (disch := omega) only [b, a, read13, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]

theorem readAgain : ∃ fl, (path3.after22 (image base) t d).fl = some fl ∧ condHolds 1 fl = decide (t.g[1] + 1#64 ≠ 9#64) := by
  refine ⟨_, rfl, ?_⟩
  rw [flags]
  change condHolds 1#4 _ = _
  rw [CompareValue.sub_ne (.inr rfl)]
  have same : (path3.after21 (image base) t d).g = (path3.out (image base) t d).g := (nowhere _ _).symm
  simp (disch := omega) only [same, readOut, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
end

/-- The address that both loops compute: x2 + x1 - 1. -/
theorem place {t : StateSnap} {bottom : BitVec 64} {i : Nat} (start : t.g[2] = bottom) (count : t.g[1] = BitVec.ofNat 64 (i + 1)) :
    baseOf (path1.after11 (image base) t).g (path1.after11 (image base) t).sp 3 + BitVec.ofInt 64 (-1) = bottom + BitVec.ofNat 64 i := by
  change (path1.after11 (image base) t).g[3] + BitVec.ofInt 64 (-1) = _
  simp (disch := omega) only [fill5, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, start, count]
  rw [show BitVec.ofInt 64 (-1) = 18446744073709551615#64 from rfl, BitVec.ofNat_add (x := i)]
  generalize BitVec.ofNat 64 i = y
  bv_omega

/-! ## 4. What holds before each round -/

/-- What both loops leave alone, and where they are: `i` rounds are done. -/
structure Common (s : State) (bottom v : BitVec 64) (i : Nat) (t : StateSnap) : Prop where
  sp : t.sp = bottom + BitVec.ofNat 64 0
  /-- x29 has another value until instruction 31 loads it back. -/
  same : ∀ j (hj : j < 31), 4 ≤ j → j ≠ 29 → t.g[j] = s.regs.gpr[j]
  start : t.g[2] = bottom
  count : t.g[1] = BitVec.ofNat 64 (i + 1)
  copy : Saved.Spill t.V (bottom + BitVec.ofNat 64 8) 8 v
  link29 : Saved.Spill t.V (bottom + BitVec.ofNat 64 16) 8 s.regs.gpr[29]
  link30 : Saved.Spill t.V (bottom + BitVec.ofNat 64 24) 8 s.regs.gpr[30]
  outside : Versions.Effect (Claim.memory s) t.V bottom 32

/-- First loop: `i` elements are written, x0 holds the bytes of x that are left. -/
def Writing (s : State) (bottom v x : BitVec 64) (i : Nat) (u : State) : Prop :=
  ∃ t, atSnap s t u ∧ Common s bottom v i t ∧ t.g[0] = x >>> (8 * i) ∧ Filled t.V bottom x i

/-- Second loop: all 8 elements are written, `i` of them are added. -/
def Reading (s : State) (bottom v x : BitVec 64) (i : Nat) (u : State) : Prop :=
  ∃ t, atSnap s t u ∧ Common s bottom v i t ∧ t.g[0] = sumTo x i ∧ Filled t.V bottom x 8

theorem lowByte (x : BitVec 64) (i : Nat) : (x >>> (8 * i)).extractLsb' 0 8 = part x i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [part, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, Nat.zero_add]

theorem last9 {i : Nat} (hi : i < 8) : (BitVec.ofNat 64 (i + 1) + 1#64 ≠ 9#64) ↔ i ≠ 7 := by
  refine not_congr ⟨fun h => ?_, fun h => by subst h; rfl⟩
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

/-- What a round of the first loop does to the numbers and to memory. -/
theorem fillStep {s : State} {bottom v x : BitVec 64} {i : Nat} (hi : i < 8) {t : StateSnap} (c : Common s bottom v i t) (val : t.g[0] = x >>> (8 * i)) (old : Filled t.V bottom x i) :
    Common s bottom v (i + 1) (path1.out (image base) t) ∧ (path1.out (image base) t).g[0] = x >>> (8 * (i + 1)) ∧
      Filled (path1.out (image base) t).V bottom x (i + 1) := by
  have at' := place (base := base) c.start c.count
  refine ⟨⟨c.sp, fun j hj from4 not29 => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [← c.same j hj from4 not29]
    simp (disch := omega) only [fillOut, Vector.getElem_setIfInBounds_ne]
  · simp (disch := omega) only [fillOut, Vector.getElem_setIfInBounds_ne, c.start]
  · simp (disch := omega) only [fillOut, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, c.count]
    rw [BitVec.ofNat_add (x := i + 1)]
  -- THE GUARD: element i lies below byte 8, because i < 8. So the store leaves the copy as it was, and x29 and x30 behind it.
  · rw [stored]; exact FrameSlots.carry (j := i) c.copy (.inr (by omega)) (by omega) at' _
  · rw [stored]; exact FrameSlots.carry (j := i) c.link29 (.inr (by omega)) (by omega) at' _
  · rw [stored]; exact FrameSlots.carry (j := i) c.link30 (.inr (by omega)) (by omega) at' _
  · rw [stored]; exact FrameSlots.effect (j := i) c.outside (by omega) (by decide) at' _
  · simp (disch := omega) only [fillOut, Vector.getElem_setIfInBounds_self, val]
    rw [← BitVec.shiftRight_add, Nat.mul_succ]
  · rw [stored]
    exact old.push hi at' (by rw [val, lowByte])

/-- What a round of the second loop does to the numbers. It stores nothing. -/
theorem readStep {s : State} {bottom v x : BitVec 64} {i : Nat} {t : StateSnap} (c : Common s bottom v i t) (val : t.g[0] = sumTo x i) :
    Common s bottom v (i + 1) (path3.out (image base) t (part x i)) ∧ (path3.out (image base) t (part x i)).g[0] = sumTo x (i + 1) := by
  have m : (path3.out (image base) t (part x i)).V = t.V := rfl
  refine ⟨⟨c.sp, fun j hj from4 not29 => ?_, ?_, ?_, by rw [m]; exact c.copy, by rw [m]; exact c.link29, by rw [m]; exact c.link30, by rw [m]; exact c.outside⟩, ?_⟩
  · rw [← c.same j hj from4 not29]
    simp (disch := omega) only [readOut, Vector.getElem_setIfInBounds_ne]
  · simp (disch := omega) only [readOut, Vector.getElem_setIfInBounds_ne, c.start]
  · simp (disch := omega) only [readOut, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, c.count]
    rw [BitVec.ofNat_add (x := i + 1)]
  · simp (disch := omega) only [readOut, Vector.getElem_setIfInBounds_self, val, sumTo]

/-- The load may read element `i`, and finds byte `i` of x: the first loop has written it. -/
theorem readable {E : Env} {s : State} {bottom guard v x : BitVec 64} (grant : ByteBudget E s bottom 32) {i : Nat} (hi : i < 8) {t : StateSnap} (c : Common s bottom v i t) (all : Filled t.V bottom x 8) :
    SpanAt (scope base bottom guard) (baseOf (path1.after11 (image base) t).g (path1.after11 (image base) t).sp 3 + BitVec.ofInt 64 (-1)) 1 1 ∧
    ReadOK s t.V (baseOf (path1.after11 (image base) t).g (path1.after11 (image base) t).sp 3 + BitVec.ofInt 64 (-1)) 1 (part x i) := by
  have at' := place (base := base) c.start c.count
  obtain ⟨span, perm⟩ := FrameSlots.grantAt grant i 1 1 (by omega) (by omega) (by decide) at'
  refine ⟨StackGuard.spanStack span, ?_⟩
  rw [at'] at perm ⊢
  exact (all i hi).read perm.normal perm.access.low

section
variable {plan : AccessPlan} {E : Env} (l : Loaded (image base) plan E) (good : E.Safe) (det : CodeDet E.code)
  (s : State) {bottom : BitVec 64} (grant : ByteBudget E s bottom 32) (guard v x : BitVec 64)
include l good det grant

theorem fillBack (i : Nat) (hi : i < 7) : RecordedContractN plan E (scope base bottom guard) 6 (site (image base) 10) (site (image base) 10)
    (Writing s bottom v x i) (Writing s bottom v x (i + 1)) := by
  intro u here ⟨t, snap, c, val, old⟩
  obtain ⟨span, perm⟩ := FrameSlots.grantAt grant i 1 1 (by omega) (by omega) (by decide) (place (base := base) c.start c.count)
  obtain ⟨fl, some, holds⟩ := fillAgain (base := base) t
  have go : condHolds 1 fl = true := by rw [holds, c.count]; exact decide_eq_true ((last9 (by omega)).2 (by omega))
  obtain ⟨w, path, there, snap', log⟩ := path1.body l good det s _ t (StackGuard.spanStack span) perm ⟨fl, some, go⟩ u here snap
  exact ⟨w, path, there, ⟨_, snap', fillStep (by omega) c val old⟩, log⟩

theorem fillLast : RecordedContractN plan E (scope base bottom guard) 8 (site (image base) 10) (site (image base) 18)
    (Writing s bottom v x 7) (Reading s bottom v x 0) := by
  intro u here ⟨t, snap, c, val, old⟩
  obtain ⟨span, perm⟩ := FrameSlots.grantAt grant 7 1 1 (by decide) (by decide) (by decide) (place (base := base) c.start c.count)
  obtain ⟨fl, some, holds⟩ := fillAgain (base := base) t
  have go : condHolds 1 fl = false := by rw [holds, c.count]; decide
  obtain ⟨w, path, there, snap', log⟩ := path2.body l good det s _ t (StackGuard.spanStack span) perm ⟨fl, some, go⟩ u here snap
  obtain ⟨c', _, all⟩ := fillStep (base := base) (by decide) c val old
  have g := (fillEnd (base := base) t).1
  have m := (fillEnd (base := base) t).2.2
  refine ⟨w, path, there, ⟨_, snap', ⟨(fillEnd (base := base) t).2.1.trans c'.sp, fun j hj from4 not29 => ?_, ?_, ?_, m ▸ c'.copy, m ▸ c'.link29, m ▸ c'.link30, m ▸ c'.outside⟩, ?_, m ▸ all⟩, log⟩
  · rw [← c'.same j hj from4 not29]; simp (disch := omega) only [g, Vector.getElem_setIfInBounds_ne]
  · simp (disch := omega) only [g, Vector.getElem_setIfInBounds_ne, c'.start]
  · simp (disch := omega) only [g, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
  · simp (disch := omega) only [g, Vector.getElem_setIfInBounds_self, sumTo]

theorem readBack (i : Nat) (hi : i < 7) : RecordedContractN plan E (scope base bottom guard) 6 (site (image base) 18) (site (image base) 18)
    (Reading s bottom v x i) (Reading s bottom v x (i + 1)) := by
  intro u here ⟨t, snap, c, val, all⟩
  obtain ⟨span, perm⟩ := readable (base := base) grant (by omega) c all
  obtain ⟨fl, some, holds⟩ := readAgain (base := base) t (part x i)
  have go : condHolds 1 fl = true := by rw [holds, c.count]; exact decide_eq_true ((last9 (by omega)).2 (by omega))
  obtain ⟨w, path, there, snap', log⟩ := path3.body l good det s _ t (part x i) span perm ⟨fl, some, go⟩ u here snap
  obtain ⟨c', val'⟩ := readStep (base := base) c val
  exact ⟨w, path, there, ⟨_, snap', c', val', all⟩, log⟩

end

/-! After the second loop: the check of the guard, x29 and x30 back, SP back. `d25` is loaded from the slot, `d26` is the copy, `d27` the guard. -/
section
variable (t : StateSnap) (d20 : BitVec 8) (d25 d26 d27 lo hi : BitVec 64)
theorem V24 : (path4.after24 (image base) t d20).V = (path3.out (image base) t d20).V := snap_memory _ _ _ _
theorem S24 : (path4.after24 (image base) t d20).sp = (path3.out (image base) t d20).sp := snap_sp _ _ _ _
theorem V25 : (path4.after25 (image base) t d20 d25).V = (path4.after24 (image base) t d20).V := snap_memory _ _ _ _
theorem S25 : (path4.after25 (image base) t d20 d25).sp = (path4.after24 (image base) t d20).sp := snap_sp _ _ _ _
theorem V26 : (path4.after26 (image base) t d20 d25 d26).V = (path4.after25 (image base) t d20 d25).V := snap_memory _ _ _ _
theorem S26 : (path4.after26 (image base) t d20 d25 d26).sp = (path4.after25 (image base) t d20 d25).sp := snap_sp _ _ _ _
theorem V27 : (path4.after27 (image base) t d20 d25 d26 d27).V = (path4.after26 (image base) t d20 d25 d26).V := snap_memory _ _ _ _
theorem S27 : (path4.after27 (image base) t d20 d25 d26 d27).sp = (path4.after26 (image base) t d20 d25 d26).sp := snap_sp _ _ _ _
theorem V28 : (path4.after28 (image base) t d20 d25 d26 d27).V = (path4.after27 (image base) t d20 d25 d26 d27).V := snap_memory _ _ _ _
theorem S28 : (path4.after28 (image base) t d20 d25 d26 d27).sp = (path4.after27 (image base) t d20 d25 d26 d27).sp := snap_sp _ _ _ _
theorem V29 : (path4.after29 (image base) t d20 d25 d26 d27).V = (path4.after28 (image base) t d20 d25 d26 d27).V := snap_memory _ _ _ _
theorem S29 : (path4.after29 (image base) t d20 d25 d26 d27).sp = (path4.after28 (image base) t d20 d25 d26 d27).sp := snap_sp _ _ _ _
theorem V30 : (path4.after30 (image base) t d20 d25 d26 d27).V = (path4.after29 (image base) t d20 d25 d26 d27).V := rfl
theorem S30 : (path4.after30 (image base) t d20 d25 d26 d27).sp = (path4.after29 (image base) t d20 d25 d26 d27).sp := rfl
theorem T24 : (path4.after24 (image base) t d20).g = (path3.out (image base) t d20).g.setIfInBounds 1 (base + 0x1f000#64) :=
  congrArg ((path3.out (image base) t d20).g.setIfInBounds 1) (page24 _ _)
theorem T25 : (path4.after25 (image base) t d20 d25).g = (path4.after24 (image base) t d20).g.setIfInBounds 1 d25 :=
  congrArg ((path4.after24 (image base) t d20).g.setIfInBounds 1) (Transfer.loadX d25)
theorem T26 : (path4.after26 (image base) t d20 d25 d26).g = (path4.after25 (image base) t d20 d25).g.setIfInBounds 3 d26 :=
  congrArg ((path4.after25 (image base) t d20 d25).g.setIfInBounds 3) (Transfer.loadX d26)
theorem T27 : (path4.after27 (image base) t d20 d25 d26 d27).g = (path4.after26 (image base) t d20 d25 d26).g.setIfInBounds 2 d27 :=
  congrArg ((path4.after26 (image base) t d20 d25 d26).g.setIfInBounds 2) (Transfer.loadX d27)
theorem T28 : ∃ y, (path4.after28 (image base) t d20 d25 d26 d27).g = (path4.after27 (image base) t d20 d25 d26 d27).g.setIfInBounds 3 y := ⟨_, snap_regs _ _ _ _⟩
theorem T29 : ∃ y, (path4.after29 (image base) t d20 d25 d26 d27).g = (path4.after28 (image base) t d20 d25 d26 d27).g.setIfInBounds 2 y := ⟨_, snap_regs _ _ _ _⟩
theorem T30 : (path4.after30 (image base) t d20 d25 d26 d27).g = (path4.after29 (image base) t d20 d25 d26 d27).g := rfl
theorem T31 : (path4.after31 (image base) t d20 d25 d26 d27 lo hi).g = ((path4.after30 (image base) t d20 d25 d26 d27).g.setIfInBounds 29 lo).setIfInBounds 30 hi := snap_regs _ _ _ _
theorem T32 : (path4.out (image base) t d20 d25 d26 d27 lo hi).g = (path4.after31 (image base) t d20 d25 d26 d27 lo hi).g := snap_regs _ _ _ _
theorem S32 : (path4.out (image base) t d20 d25 d26 d27 lo hi).sp = (path3.out (image base) t d20).sp + 32#64 := by
  have h : (path4.out (image base) t d20 d25 d26 d27 lo hi).sp = (path4.after31 (image base) t d20 d25 d26 d27 lo hi).sp + 32#64 := Transfer.addSP _ _ _ _ _
  rw [h, show (path4.after31 (image base) t d20 d25 d26 d27 lo hi).sp = (path4.after30 (image base) t d20 d25 d26 d27).sp from snap_sp _ _ _ _, S30, S29, S28, S27, S26, S25, S24]
theorem V32 : (path4.out (image base) t d20 d25 d26 d27 lo hi).V = (path3.out (image base) t d20).V := by
  rw [show (path4.out (image base) t d20 d25 d26 d27 lo hi).V = (path4.after31 (image base) t d20 d25 d26 d27 lo hi).V from snap_memory _ _ _ _,
    show (path4.after31 (image base) t d20 d25 d26 d27 lo hi).V = (path4.after30 (image base) t d20 d25 d26 d27).V from snap_memory _ _ _ _, V30, V29, V28, V27, V26, V25, V24]

/-- Registers at the end: x29 and x30 are what instruction 31 loads, x1 to x3 are left out, the others are as after the loop. -/
theorem endNumbers : (path4.out (image base) t d20 d25 d26 d27 lo hi).g[29] = lo ∧ (path4.out (image base) t d20 d25 d26 d27 lo hi).g[30] = hi ∧
    ∀ j (hj : j < 31), j ≠ 1 → j ≠ 2 → j ≠ 3 → j ≠ 29 → j ≠ 30 → (path4.out (image base) t d20 d25 d26 d27 lo hi).g[j] = (path3.out (image base) t d20).g[j] := by
  obtain ⟨y, h28⟩ := T28 (base := base) t d20 d25 d26 d27
  obtain ⟨z, h29⟩ := T29 (base := base) t d20 d25 d26 d27
  refine ⟨?_, ?_, fun j hj a b c d e => ?_⟩
  · simp (disch := omega) only [T32, T31, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
  · simp only [T32, T31, Vector.getElem_setIfInBounds_self]
  · simp (disch := omega) only [T32, T31, T30, h29, h28, T27, T26, T25, T24, Vector.getElem_setIfInBounds_ne]

/-- THE CHECK. When the copy from the stack and the guard are the same number, the branch to the call of `__stack_chk_fail` is not taken. -/
theorem passes (v : BitVec 64) : ∃ fl, (path4.after29 (image base) t d20 d25 v v).fl = some fl ∧ condHolds 1 fl = false := by
  have x3 : (path4.after27 (image base) t d20 d25 v v).g[3] = v := by
    simp (disch := omega) only [T27, T26, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
  have x2 : (path4.after27 (image base) t d20 d25 v v).g[2] = v := by simp only [T27, Vector.getElem_setIfInBounds_self]
  exact ⟨_, rfl, (StackGuard.passes _ 3 2 3 (by decide) (by decide) (x3.trans x2.symm)).1⟩

theorem addr25 : (path4.after24 (image base) t d20).g[1] + BitVec.ofInt 64 4072 = place_ base := by
  simp only [T24, Vector.getElem_setIfInBounds_self]; rw [BitVec.add_assoc]; rfl
theorem addr27 (guard : BitVec 64) : (path4.after26 (image base) t d20 guard d26).g[1] + BitVec.ofInt 64 0 = guard := by
  simp (disch := omega) only [T26, T25, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]; exact BitVec.add_zero _
theorem addr2 : (path0.after1 (image base) t).g[1] + BitVec.ofInt 64 4072 = place_ base := by
  simp only [E1, Vector.getElem_setIfInBounds_self]; rw [BitVec.add_assoc]; rfl
theorem addr6 (guard : BitVec 64) : (path0.after5 (image base) t guard).g[1] + BitVec.ofInt 64 0 = guard := by
  obtain ⟨y, h⟩ := E5 (base := base) t guard
  simp (disch := omega) only [h, E4, E3, E2, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]; exact BitVec.add_zero _
end

/-- What holds before the return. -/
def Done (s : State) (bottom x : BitVec 64) (u : State) : Prop :=
  ∃ t, atSnap s t u ∧ t.sp = bottom + BitVec.ofNat 64 32 ∧ Claim.Kept 4 s t.g ∧ t.g[0] = model x ∧
    Versions.Effect (Claim.memory s) t.V bottom 32

theorem readLast {plan : AccessPlan} {E : Env} (l : Loaded (image base) plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) {bottom : BitVec 64} (grant : ByteBudget E s bottom 32) (guard v x : BitVec 64) (cell : Claim.GuardCell s bottom 32 (place_ base) guard) (value : Claim.GuardCell s bottom 32 guard v) (eight : guard.toNat % 8 = 0) :
    RecordedContractN plan E (scope base bottom guard) 15 (site (image base) 18) (site (image base) 33) (Reading s bottom v x 7) (Done s bottom x) := by
  intro u here ⟨t, snap, c, val, all⟩
  obtain ⟨span, perm⟩ := readable (base := base) grant (by decide) c all
  obtain ⟨fl, some, holds⟩ := readAgain (base := base) t (part x 7)
  have go : condHolds 1 fl = false := by rw [holds, c.count]; decide
  obtain ⟨c', val'⟩ := readStep (base := base) c val
  have at0 := c'.sp
  have at8 : (path3.out (image base) t (part x 7)).sp + BitVec.ofInt 64 8 = bottom + BitVec.ofNat 64 8 := FrameSlots.move at0 (by decide)
  have at16 : (path3.out (image base) t (part x 7)).sp + BitVec.ofInt 64 16 = bottom + BitVec.ofNat 64 16 := FrameSlots.move at0 (by decide)
  have even := FrameSlots.aligned grant 0 (by decide) at0
  have word8 := FrameSlots.grantAt grant 8 8 8 (by decide) (by decide) (by decide) at8
  have pair16 := FrameSlots.grantAt grant 16 16 8 (by decide) (by decide) (by decide) at16
  obtain ⟨w, path, there, snap', log⟩ := path4.body l good det s (scope base bottom guard) t (part x 7) guard v v s.regs.gpr[29] s.regs.gpr[30]
    span perm ⟨fl, some, go⟩
    (by rw [base1, addr25]; exact StackGuard.spanSlot (slotLow base) (slotEven base)) (by rw [base1, addr25, V24]; exact StackGuard.later cell c'.outside)
    (by rw [base31, S25, S24]; exact StackGuard.spanStack word8.1) (by rw [base31, S25, S24, V25, V24]; exact FrameSlots.readWord grant (by decide) at8 c'.copy)
    (by rw [S25, S24]; exact even)
    (by rw [base1, addr27]; exact StackGuard.spanGuard value eight) (by rw [base1, addr27, V26, V25, V24]; exact StackGuard.later value c'.outside)
    (passes t (part x 7) guard v)
    (by rw [S30, S29, S28, S27, S26, S25, S24]; exact StackGuard.spanStack pair16.1) (by rw [S30, S29, S28, S27, S26, S25, S24]; exact even)
    (by rw [S30, S29, S28, S27, S26, S25, S24, V30, V29, V28, V27, V26, V25, V24]
        exact FrameSlots.readPair grant (by decide) at16 c'.link29 c'.link30) u here snap
  obtain ⟨e29, e30, rest⟩ := endNumbers (base := base) t (part x 7) guard v v s.regs.gpr[29] s.regs.gpr[30]
  refine ⟨w, path, there, ⟨_, snap', ?_, fun j hj from4 => ?_, ?_, ?_⟩, log⟩
  · rw [S32, at0]; exact (BitVec.add_assoc _ _ _).trans (congrArg (bottom + ·) (by decide))
  · by_cases a : j = 29
    · subst a; exact e29
    by_cases b : j = 30
    · subst b; exact e30
    exact (rest j hj (by omega) (by omega) (by omega) a b).trans (c'.same j hj from4 a)
  · rw [← sumAll, ← val']; exact rest 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [V32]; exact c'.outside

/-! ## 5. The whole function -/

/-- `k` rounds of `D` instructions each, then a last one of `L`. (From the handbook, chapter 9.) -/
theorem roundsThen {plan : AccessPlan} {E : Env} {P : BitVec 64 → Prop} {pc next : BitVec 64} {Q : State → Prop}
    (inv : Nat → State → Prop) (k D L : Nat)
    (back : ∀ i < k, RecordedContractN plan E P D pc pc (inv (i + 1)) (inv i))
    (last : RecordedContractN plan E P L pc next (inv 0) Q) :
    RecordedContractN plan E P (k * D + L) pc next (inv k) Q := by
  induction k with
  | zero => simpa using last
  | succ k ih =>
    rw [show (k + 1) * D + L = D + (k * D + L) by rw [Nat.succ_mul]; omega]
    exact (back k (Nat.lt_succ_self _)).seq (ih fun i hi => back i (Nat.lt_succ_of_lt hi))

/-- 10 instructions, 7 rounds of 6 and one of 8, 7 rounds of 6 and one of 15, and the return. -/
theorem guarded : Claim.Guarded 64 (code base) 4 0 32 (place_ base) (fun _ => 118) (fun x => model (x 0)) := by
  intro guard v plan E s l good det start bottom grant room eight cell value low lr
  replace l : Loaded (image base) plan E := l
  dsimp only
  have x0 : Claim.arg 64 s 0 = (initial s).g[0] := by simp [Claim.arg, Claim.reg, initial]
  rw [x0]
  generalize hx : (initial s).g[0] = x
  have top : (initial s).sp = bottom + BitVec.ofNat 64 32 := FrameSlots.top _ _
  -- sub sp, sp, #32
  have down : (path0.after0 (image base) (initial s)).sp = bottom + BitVec.ofNat 64 0 :=
    (KitL1.addSubImmU_val64 _ _ _ rfl).trans (FrameSlots.lower top (by decide))
  have even : stackOK (path0.after0 (image base) (initial s)).sp 31 := FrameSlots.aligned grant 0 (by decide) down
  have word8 := FrameSlots.grantAt grant 8 8 8 (by decide) (by decide) (by decide) (at8 down)
  have pair16 := FrameSlots.grantAt grant 16 16 8 (by decide) (by decide) (by decide) (at16 down)
  have e1 : Versions.Effect (Claim.memory s) (path0.after1 (image base) (initial s)).V bottom 32 := by
    rw [show (path0.after1 (image base) (initial s)).V = (path0.after0 (image base) (initial s)).V from snap_memory _ _ _ _,
      show (path0.after0 (image base) (initial s)).V = Claim.memory s from snap_memory _ _ _ _]; exact fun _ _ => rfl
  obtain ⟨copy, link29, link30, e4, outside⟩ := enterSlots (base := base) guard v down
  obtain ⟨one, array, others⟩ := enterNumbers (base := base) (initial s) guard v
  have enter : RecordedContractN plan E (scope base bottom guard) 10 (site (image base) 0) (site (image base) 10) (atSnap s (initial s)) (Writing s bottom v x 0) := by
    intro w here snap
    obtain ⟨u, path, there, snap', log⟩ := path0.body l good det s (scope base bottom guard) (initial s) guard v
      (by rw [base1, addr2]; exact StackGuard.spanSlot (slotLow base) (slotEven base)) (by rw [base1, addr2]; exact StackGuard.later cell e1)
      (by rw [S3]; exact StackGuard.spanStack pair16.1) (by rw [S3]; exact even) (by rw [S3]; exact pair16.2)
      (by rw [base1, addr6]; exact StackGuard.spanGuard value eight)
      (by rw [base1, addr6, show (path0.after5 (image base) (initial s) guard).V = (path0.after4 (image base) (initial s) guard).V from snap_memory _ _ _ _]; exact StackGuard.later value e4)
      (by rw [base31, S6]; exact StackGuard.spanStack word8.1) (by rw [base31, S6]; exact word8.2) (by rw [S6]; exact even) w here snap
    exact ⟨u, path, there, ⟨_, snap', ⟨(S9 _ _ _).trans down, fun j hj from4 not29 => others j hj (by omega) (by omega) (by omega) not29,
      array.trans (down.trans (BitVec.add_zero _)), one, copy, link29, link30, outside⟩,
      (others 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by rw [hx, Nat.mul_zero, BitVec.ushiftRight_zero]),
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩, log⟩
  have first := roundsThen (fun k => Writing s bottom v x (7 - k)) 7 6 8
    (fun k hk => by rw [show 7 - k = 7 - (k + 1) + 1 by omega]; exact fillBack l good det s grant guard v x _ (by omega)) (fillLast l good det s grant guard v x)
  have second := roundsThen (fun k => Reading s bottom v x (7 - k)) 7 6 15
    (fun k hk => by rw [show 7 - k = 7 - (k + 1) + 1 by omega]; exact readBack l good det s grant guard v x _ (by omega)) (readLast l good det s grant guard v x cell value eight)
  obtain ⟨u, path, there, ⟨t, snap, sp, same, val, outside⟩, log⟩ := ((enter.seq first).seq second) s start (startSnap s)
  refine Finish.atRet (i := 33) (steps := 118) (out := t) l good det (by decide +kernel)
    path there snap log low lr (same 30 (by decide) (by decide)) (fun v h => ?_) rfl
  refine ⟨t.g, t.V, ⟨h.1, h.2.1, h.2.2.1.trans (sp.trans top.symm), trivial, h.2.2.2.2⟩, same, outside, ?_⟩
  simpa [Claim.reg] using val

/-- `bytesum` in a file that Linux may load at any address. -/
theorem works : Claim.Anywhere fun base => Claim.Memory.WorksGuarded false slot base [] (code base) [] [] [] [] [] false 4 (.bits 0 0 64) []
    (fun _ _ _ => True) (fun _ _ _ => 32) (some fun _ _ _ => 118) (fun x _ _ => (model (x 0), (), ())) := fun base page low =>
  have : Moved base := ⟨page, low⟩
  Claim.Memory.WorksGuarded.ofGuarded (steps := fun _ => 118) (value := fun x => model (x 0)) (.inl rfl) (by decide) guarded

end OpenDoor.bytesum
end
