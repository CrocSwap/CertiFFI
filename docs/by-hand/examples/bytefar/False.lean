module
public import OpenDoor.bytefar
public import OpenDoor.bytefar.Paths
public import CertiFFI.Card.Entry.CallSafety.Guarded
public import CertiFFI.Card.Entry.CallSafety.PlatformStack
public import CertiFFI.Card.Entry.CallSafety.LoopScalar
public import CertiFFI.Card.Entry.CallSafety.WorksRules
public import OSWitness.Standard.V1CallLinuxDefs

/-! A program that is wrong on purpose, and the proof that the claim is FALSE for it. `bytefar` is `bytesum` (examples/bytesum) with one number
changed: the first loop ends at 10 and not at 9. So it runs one round more, and that round stores to byte 8 of the stack, one byte past the array.
There lies the lowest byte of the copy of the guard. What is stored is 0.

`reached`: for every x and every guard whose lowest byte is not 0, instruction 122 is the call of `__stack_chk_fail`, and the run comes to it.
`claim_false`: so `Claim.Guarded`, which holds for `bytesum`, is false for `bytefar`, whatever number of steps and whatever result one writes into it.

Sections 1 to 4 are the proof of `bytesum`, with the round i = 8 added and without the result. How such a proof works: docs/by-hand/false-claim.md. -/
@[expose] public noncomputable section
namespace OpenDoor.bytefar
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 200000
open Steps.bytefar

/-! ## 1. The numbers, and the slot -/

/-- Byte `i` of x. Byte 0 is the lowest. -/
def part (x : BitVec 64) (i : Nat) : BitVec 8 := x.extractLsb' (8 * i) 8

/-- The sum of the first `i` bytes: what x0 holds after `i` rounds of the second loop. -/
def sumTo (x : BitVec 64) : Nat → BitVec 64
  | 0 => 0#64
  | i + 1 => sumTo x i + (part x i).setWidth 64

/-- The 8 bytes that hold the address of the guard (section .got). The code computes this address: 0x1008f000 + 3160. -/
def slot : BitVec 64 := 0x1008fc58

/-- The data that the function may touch: its 32 bytes of stack, the slot and the guard. -/
abbrev scope (bottom guard : BitVec 64) : BitVec 64 → Prop := Claim.GuardScope bottom 32 slot guard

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

/-- cmp x1, #10, in the first loop -/
theorem flags10 (g : Vector (BitVec 64) 31) (pc sp : BitVec 64) :
    (KitL1.addSubImmU true ⟨1, 31, 1, 10, 0⟩ (snapRegs pc g sp 0#4)).2 = FlagValue.arithmetic true g[1] 10#64 := rfl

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

/-- adrp x1, 0x1008f000, at its two places -/
theorem page1 (g : Vector (BitVec 64) 31) (sp : BitVec 64) :
    KitL1.addrRelU true (AddressRelative.Adrp.operands ⟨3, 35, 1⟩) (snapRegs (site image 1) g sp 0#4) = 0x1008f000#64 := by
  change KitL1.addrRelU true (AddressRelative.Adrp.operands ⟨3, 35, 1⟩) (snapRegs (site image 1) (Vector.replicate 31 0) 0 0#4) = _
  decide +kernel
theorem page24 (g : Vector (BitVec 64) 31) (sp : BitVec 64) :
    KitL1.addrRelU true (AddressRelative.Adrp.operands ⟨3, 35, 1⟩) (snapRegs (site image 24) g sp 0#4) = 0x1008f000#64 := by
  change KitL1.addrRelU true (AddressRelative.Adrp.operands ⟨3, 35, 1⟩) (snapRegs (site image 24) (Vector.replicate 31 0) 0 0#4) = _
  decide +kernel
/-- mov x2, sp -/
theorem copySP (g : Vector (BitVec 64) 31) (pc sp : BitVec 64) : (KitL1.addSubImmU false ⟨1, 2, 31, 0, 0⟩ (snapRegs pc g sp 0#4)).1 = sp :=
  (Transfer.addSP _ _ _ _ _).trans (BitVec.add_zero _)

theorem E0 : (path0.after0 image t).g = t.g := snap_regs _ _ _ _
theorem E1 : (path0.after1 image t).g = t.g.setIfInBounds 1 0x1008f000#64 := by
  have h : (path0.after1 image t).g = (path0.after0 image t).g.setIfInBounds 1 0x1008f000#64 := congrArg ((path0.after0 image t).g.setIfInBounds 1) (page1 _ _)
  rw [h, E0]
theorem E2 : (path0.after2 image t d2).g = (path0.after1 image t).g.setIfInBounds 1 d2 := congrArg ((path0.after1 image t).g.setIfInBounds 1) (Transfer.loadX d2)
theorem S2 : (path0.after2 image t d2).sp = (path0.after0 image t).sp := (snap_sp _ _ _ _ : _ = (path0.after1 image t).sp).trans (snap_sp _ _ _ _)
theorem E3 : (path0.after3 image t d2).g = (path0.after2 image t d2).g.setIfInBounds 2 (path0.after0 image t).sp :=
  congrArg ((path0.after2 image t d2).g.setIfInBounds 2) ((copySP _ _ _).trans (S2 t d2))
theorem S3 : (path0.after3 image t d2).sp = (path0.after0 image t).sp := (snap_sp _ _ _ _ : _ = (path0.after2 image t d2).sp).trans (S2 t d2)
theorem E4 : (path0.after4 image t d2).g = (path0.after3 image t d2).g := snap_regs _ _ _ _
theorem S4 : (path0.after4 image t d2).sp = (path0.after0 image t).sp := (snap_sp _ _ _ _ : _ = (path0.after3 image t d2).sp).trans (S3 t d2)
theorem E5 : ∃ y, (path0.after5 image t d2).g = (path0.after4 image t d2).g.setIfInBounds 29 y := ⟨_, snap_regs _ _ _ _⟩
theorem S5 : (path0.after5 image t d2).sp = (path0.after0 image t).sp := (snap_sp _ _ _ _ : _ = (path0.after4 image t d2).sp).trans (S4 t d2)
theorem E6 : (path0.after6 image t d2 d6).g = (path0.after5 image t d2).g.setIfInBounds 3 d6 := congrArg ((path0.after5 image t d2).g.setIfInBounds 3) (Transfer.loadX d6)
theorem S6 : (path0.after6 image t d2 d6).sp = (path0.after0 image t).sp := (snap_sp _ _ _ _ : _ = (path0.after5 image t d2).sp).trans (S5 t d2)
theorem E7 : (path0.after7 image t d2 d6).g = (path0.after6 image t d2 d6).g := snap_regs _ _ _ _
theorem S7 : (path0.after7 image t d2 d6).sp = (path0.after0 image t).sp := (snap_sp _ _ _ _ : _ = (path0.after6 image t d2 d6).sp).trans (S6 t d2 d6)
theorem E8 : ∃ y, (path0.after8 image t d2 d6).g = (path0.after7 image t d2 d6).g.setIfInBounds 3 y := ⟨_, snap_regs _ _ _ _⟩
theorem E9 : (path0.out image t d2 d6).g = (path0.after8 image t d2 d6).g.setIfInBounds 1 1#64 := congrArg ((path0.after8 image t d2 d6).g.setIfInBounds 1) (oneX _)
theorem S9 : (path0.out image t d2 d6).sp = (path0.after0 image t).sp :=
  ((snap_sp _ _ _ _ : _ = (path0.after8 image t d2 d6).sp).trans (snap_sp _ _ _ _ : _ = (path0.after7 image t d2 d6).sp)).trans (S7 t d2 d6)
theorem V3 : (path0.after3 image t d2).V = t.V :=
  (snap_memory _ _ _ _ : _ = (path0.after2 image t d2).V).trans ((snap_memory _ _ _ _ : _ = (path0.after1 image t).V).trans
    ((snap_memory _ _ _ _ : _ = (path0.after0 image t).V).trans (snap_memory _ _ _ _)))
theorem V6 : (path0.after6 image t d2 d6).V = (path0.after4 image t d2).V := (snap_memory _ _ _ _ : _ = (path0.after5 image t d2).V).trans (snap_memory _ _ _ _)
theorem V9 : (path0.out image t d2 d6).V = (path0.after7 image t d2 d6).V := (snap_memory _ _ _ _ : _ = (path0.after8 image t d2 d6).V).trans (snap_memory _ _ _ _)

theorem enterNumbers : (path0.out image t d2 d6).g[1] = 1#64 ∧ (path0.out image t d2 d6).g[2] = (path0.after0 image t).sp ∧
    ∀ j (hj : j < 31), j ≠ 1 → j ≠ 2 → j ≠ 3 → j ≠ 29 → (path0.out image t d2 d6).g[j] = t.g[j] := by
  obtain ⟨y, h5⟩ := E5 t d2
  obtain ⟨z, h8⟩ := E8 t d2 d6
  refine ⟨?_, ?_, fun j hj a b c d => ?_⟩
  · simp only [E9, Vector.getElem_setIfInBounds_self]
  · simp (disch := omega) only [E9, h8, E7, E6, h5, E4, E3, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
  · simp (disch := omega) only [E9, h8, E7, E6, h5, E4, E3, E2, E1, Vector.getElem_setIfInBounds_ne]

section
variable {t} {bottom : BitVec 64} (down : (path0.after0 image t).sp = bottom + BitVec.ofNat 64 0)
include down
theorem at16 : (path0.after0 image t).sp + BitVec.ofInt 64 16 = bottom + BitVec.ofNat 64 16 := FrameSlots.move down (by decide)
theorem at8 : (path0.after0 image t).sp + BitVec.ofInt 64 8 = bottom + BitVec.ofNat 64 8 := FrameSlots.move down (by decide)

/-- stp x29, x30, [sp, #16] and str x3, [sp, #8]: the slots before the first loop, and nothing outside has changed. -/
theorem enterSlots : Saved.Spill (path0.out image t d2 d6).V (bottom + BitVec.ofNat 64 8) 8 d6 ∧
    Saved.Spill (path0.out image t d2 d6).V (bottom + BitVec.ofNat 64 16) 8 t.g[29] ∧
    Saved.Spill (path0.out image t d2 d6).V (bottom + BitVec.ofNat 64 24) 8 t.g[30] ∧
    Versions.Effect t.V (path0.after4 image t d2).V bottom 32 ∧
    Versions.Effect t.V (path0.out image t d2 d6).V bottom 32 := by
  have a : (path0.after3 image t d2).g[29] = t.g[29] := by simp (disch := omega) only [E3, E2, E1, Vector.getElem_setIfInBounds_ne]
  have b : (path0.after3 image t d2).g[30] = t.g[30] := by simp (disch := omega) only [E3, E2, E1, Vector.getElem_setIfInBounds_ne]
  have c : (path0.after6 image t d2 d6).g[3] = d6 := by simp only [E6, Vector.getElem_setIfInBounds_self]
  have p16 : (path0.after3 image t d2).sp + BitVec.ofInt 64 16 = bottom + BitVec.ofNat 64 16 := by rw [S3]; exact at16 down
  have p8 : (path0.after6 image t d2 d6).sp + BitVec.ofInt 64 8 = bottom + BitVec.ofNat 64 8 := by rw [S6]; exact at8 down
  have links : Saved.Spill (path0.after4 image t d2).V (bottom + BitVec.ofNat 64 16) 8 t.g[29] ∧
      Saved.Spill (path0.after4 image t d2).V (bottom + BitVec.ofNat 64 24) 8 t.g[30] :=
    FrameSlots.storePair (V := (path0.after3 image t d2).V) ((Versions.storeReg _ 29 (by decide)).trans a) ((Versions.storeReg _ 30 (by decide)).trans b) p16
  have copy : Saved.Spill (path0.after7 image t d2 d6).V (bottom + BitVec.ofNat 64 8) 8 d6 :=
    FrameSlots.storeWord (V := (path0.after6 image t d2 d6).V) ((Versions.storeReg _ 3 (by decide)).trans c) p8
  obtain ⟨f, h⟩ : ∃ f, (path0.after4 image t d2).V = patch (path0.after3 image t d2).V ((path0.after3 image t d2).sp + BitVec.ofInt 64 16) 16 f :=
    ⟨_, snap_memory _ _ _ _⟩
  obtain ⟨f', h'⟩ : ∃ f, (path0.after7 image t d2 d6).V = patch (path0.after6 image t d2 d6).V ((path0.after6 image t d2 d6).sp + BitVec.ofInt 64 8) 8 f :=
    ⟨_, snap_memory _ _ _ _⟩
  have e4 : Versions.Effect t.V (path0.after4 image t d2).V bottom 32 := by
    rw [h, V3]; exact FrameSlots.effect (j := 16) (fun _ _ => rfl) (by decide) (by decide) p16 f
  rw [V9]
  refine ⟨copy, ?_, ?_, e4, ?_⟩
  · rw [h', V6]; exact FrameSlots.carry (j := 8) links.1 (.inr (by decide)) (by decide) p8 f'
  · rw [h', V6]; exact FrameSlots.carry (j := 8) links.2 (.inr (by decide)) (by decide) p8 f'
  · rw [h', V6]; exact FrameSlots.effect (j := 8) e4 (by decide) (by decide) p8 f'
end

/-! One round of the first loop: x3 = the place behind the element, x1 one more, x0 without its lowest byte. -/

theorem fill5 : (path1.after11 image t).g = (t.g.setIfInBounds 3 (t.g[2] + t.g[1])).setIfInBounds 1 (t.g[1] + 1#64) := by
  have a : (path1.after10 image t).g = t.g.setIfInBounds 3 (t.g[2] + t.g[1]) := congrArg (t.g.setIfInBounds 3) (add21 t.g)
  have b : (path1.after11 image t).g = (path1.after10 image t).g.setIfInBounds 1 ((path1.after10 image t).g[1] + 1#64) :=
    congrArg ((path1.after10 image t).g.setIfInBounds 1) (Transfer.addImm _ _ _ _ _ _ (by decide))
  simp (disch := omega) only [b, a, Vector.getElem_setIfInBounds_ne]

theorem fill7 : (path1.after13 image t).g = (path1.after11 image t).g.setIfInBounds 0 (t.g[0] >>> 8) := by
  have a : (path1.after13 image t).g = (path1.after11 image t).g.setIfInBounds 0 ((path1.after11 image t).g[0] >>> 8) :=
    congrArg ((path1.after11 image t).g.setIfInBounds 0) (by
      refine Scalar.lsrX (path1.after12 image t).g 0 0 8 _ _ (by decide) ?_ ?_
      · apply BitVec.eq_of_toNat_eq; decide +kernel
      · apply BitVec.eq_of_toNat_eq; decide +kernel)
  simp (disch := omega) only [a, fill5, Vector.getElem_setIfInBounds_ne]

theorem fillOut : (path1.out image t).g =
    ((t.g.setIfInBounds 3 (t.g[2] + t.g[1])).setIfInBounds 1 (t.g[1] + 1#64)).setIfInBounds 0 (t.g[0] >>> 8) := by
  rw [← fill5, ← fill7]
  exact nowhere _ _

/-- The last round: the same, and then mov x1, #1 and mov x0, #0. -/
theorem fillEnd : (path2.out image t).g = ((path1.out image t).g.setIfInBounds 1 1#64).setIfInBounds 0 0#64 ∧
    (path2.out image t).sp = (path1.out image t).sp ∧ (path2.out image t).V = (path1.out image t).V := by
  have same : path2.after15 image t = path1.out image t := rfl
  have p10 := parts (a := path2.after16 image t) rfl
  have p11 := parts (a := path2.out image t) rfl
  rw [p11.1, p11.2.1, p11.2.2, p10.1, p10.2.1, p10.2.2, same, oneX, Transfer.zeroX]
  exact ⟨rfl, rfl, rfl⟩

/-- The branch back is taken exactly when x1 is not 10 yet. -/
theorem fillAgain : ∃ fl, (path1.after14 image t).fl = some fl ∧ condHolds 1 fl = decide (t.g[1] + 1#64 ≠ 10#64) := by
  refine ⟨_, rfl, ?_⟩
  rw [flags10]
  change condHolds 1#4 _ = _
  rw [CompareValue.sub_ne (.inr rfl)]
  simp (disch := omega) only [fill7, fill5, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]

/-- The byte that `sturb w0` stores. -/
theorem stored : (path1.out image t).V = patch t.V (baseOf (path1.after11 image t).g (path1.after11 image t).sp 3 + BitVec.ofInt 64 (-1)) 1
    (fun j => (t.g[0].extractLsb' 0 8).extractLsb' (8 * j) 8) := by
  have d : IsaWitness.Forms.Impl.LdstKit.storeData 8 0 (KitL1.onGpr (path1.after11 image t).g) = t.g[0].extractLsb' 0 8 := by
    refine (Claim.Memory.stored_byte _ 0 (by decide)).trans ?_
    change ((path1.after11 image t).g[0]).extractLsb' 0 8 = _
    simp (disch := omega) only [fill5, Vector.getElem_setIfInBounds_ne]
  change patch t.V _ 1 (fun j => (Sail.BitVec.castWidth (m := 8)
    (IsaWitness.Forms.Impl.LdstKit.storeData 8 0 (KitL1.onGpr (path1.after11 image t).g))).extractLsb' (8 * j) 8) = _
  rw [d, KitLoad.castWidth_same]

/-! One round of the second loop. `d` is the byte that it loads. -/

variable (d : BitVec 8)

theorem read13 : (path3.after19 image t).g = (t.g.setIfInBounds 3 (t.g[2] + t.g[1])).setIfInBounds 1 (t.g[1] + 1#64) := fill5 t

theorem readOut : (path3.out image t d).g =
    (((t.g.setIfInBounds 3 (t.g[2] + t.g[1])).setIfInBounds 1 (t.g[1] + 1#64)).setIfInBounds 3 (d.setWidth 64)).setIfInBounds 0
      (t.g[0] + d.setWidth 64) := by
  have a : (path3.after20 image t d).g = (path3.after19 image t).g.setIfInBounds 3 (d.setWidth 64) :=
    congrArg ((path3.after19 image t).g.setIfInBounds 3) (Transfer.loadW d (by decide))
  have b : (path3.after21 image t d).g = (path3.after20 image t d).g.setIfInBounds 0 ((path3.after20 image t d).g[0] + (path3.after20 image t d).g[3]) :=
    congrArg ((path3.after20 image t d).g.setIfInBounds 0) (add03 _)
  refine (nowhere (path3.after21 image t d).g _).trans ?_
  simp (disch := omega) only [b, a, read13, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]

theorem readAgain : ∃ fl, (path3.after22 image t d).fl = some fl ∧ condHolds 1 fl = decide (t.g[1] + 1#64 ≠ 9#64) := by
  refine ⟨_, rfl, ?_⟩
  rw [flags]
  change condHolds 1#4 _ = _
  rw [CompareValue.sub_ne (.inr rfl)]
  have same : (path3.after21 image t d).g = (path3.out image t d).g := (nowhere _ _).symm
  simp (disch := omega) only [same, readOut, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
end

/-- The address that both loops compute: x2 + x1 - 1. -/
theorem place {t : StateSnap} {bottom : BitVec 64} {i : Nat} (start : t.g[2] = bottom) (count : t.g[1] = BitVec.ofNat 64 (i + 1)) :
    baseOf (path1.after11 image t).g (path1.after11 image t).sp 3 + BitVec.ofInt 64 (-1) = bottom + BitVec.ofNat 64 i := by
  change (path1.after11 image t).g[3] + BitVec.ofInt 64 (-1) = _
  simp (disch := omega) only [fill5, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, start, count]
  rw [show BitVec.ofInt 64 (-1) = 18446744073709551615#64 from rfl, BitVec.ofNat_add (x := i)]
  generalize BitVec.ofNat 64 i = y
  bv_omega

/-! ## 4. What holds before each round -/

/-- What both loops leave alone, and where they are: `i` rounds are done. -/
structure Common (s : State) (bottom v : BitVec 64) (i : Nat) (t : StateSnap) : Prop where
  sp : t.sp = bottom + BitVec.ofNat 64 0
  /-- x29 has another value. Instruction 31 loads it back, but this run never comes there. -/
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
    Common s bottom v (i + 1) (path1.out image t) ∧ (path1.out image t).g[0] = x >>> (8 * (i + 1)) ∧
      Filled (path1.out image t).V bottom x (i + 1) := by
  have at' := place c.start c.count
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

/-- The guard with its lowest byte made 0: what the copy holds after the ninth store. -/
def cleared (v : BitVec 64) : BitVec 64 := (v >>> 8) <<< 8

theorem cleared_low (v : BitVec 64) : (cleared v).extractLsb' 0 8 = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [cleared, hj]

theorem cleared_high (v : BitVec 64) {i : Nat} (one : i ≠ 0) (hi : i < 8) : (cleared v).extractLsb' (8 * i) 8 = v.extractLsb' (8 * i) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have a : ¬ 8 * i + j < 8 := by omega
  have b : 8 * i + j < 64 := by omega
  have c : 8 + (8 * i + j - 8) = 8 * i + j := by omega
  simp [cleared, hj, a, b, c]

/-- The ninth store: 0 into the lowest byte of the copy. -/
theorem clears {V : Bytes} {b p v : BitVec 64} {d : BitVec 8} (old : Saved.Spill V (b + BitVec.ofNat 64 8) 8 v)
    (h : p = b + BitVec.ofNat 64 8) (hd : d = 0#8) :
    Saved.Spill (patch V p 1 (fun j => d.extractLsb' (8 * j) 8)) (b + BitVec.ofNat 64 8) 8 (cleared v) := by
  subst h hd
  intro i hi
  by_cases e : i = 0
  · subst e
    exact (Saved.Spill.store V (b + BitVec.ofNat 64 8) 1 0#8 (by decide) 0 (by decide)).trans (congrArg some (cleared_low v).symm)
  · refine (Versions.Effect.ofPatch V _ 1 _ _ ?_).trans ((old i hi).trans (congrArg some (cleared_high v e hi).symm))
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

theorem part8 (x : BitVec 64) : part x 8 = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp (disch := omega) [part, BitVec.getLsbD_of_ge]

theorem last10 {i : Nat} (hi : i < 9) : (BitVec.ofNat 64 (i + 1) + 1#64 ≠ 10#64) ↔ i ≠ 8 := by
  refine not_congr ⟨fun h => ?_, fun h => by subst h; rfl⟩
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

/-- The ninth round. The array keeps its elements, the copy of the guard loses its lowest byte. -/
theorem ninth {s : State} {bottom v x : BitVec 64} {t : StateSnap} (c : Common s bottom v 8 t) (val : t.g[0] = x >>> (8 * 8)) (old : Filled t.V bottom x 8) :
    Common s bottom (cleared v) (8 + 1) (path1.out image t) ∧
      Filled (path1.out image t).V bottom x 8 := by
  have at' := place c.start c.count
  refine ⟨⟨c.sp, fun j hj from4 not29 => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← c.same j hj from4 not29]
    simp (disch := omega) only [fillOut, Vector.getElem_setIfInBounds_ne]
  · simp (disch := omega) only [fillOut, Vector.getElem_setIfInBounds_ne, c.start]
  · simp (disch := omega) only [fillOut, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, c.count]
    rw [BitVec.ofNat_add (x := 8 + 1)]
  · rw [stored]; exact clears c.copy at' (by rw [val, lowByte, part8])
  · rw [stored]; exact FrameSlots.carry (j := 8) c.link29 (.inr (by decide)) (by decide) at' _
  · rw [stored]; exact FrameSlots.carry (j := 8) c.link30 (.inr (by decide)) (by decide) at' _
  · rw [stored]; exact FrameSlots.effect (j := 8) c.outside (by decide) (by decide) at' _
  · rw [stored]
    exact fun j hj => StackGuard.carry (old j hj) (.inl (by omega)) (by omega) at' _

/-- What a round of the second loop does to the numbers. It stores nothing. -/
theorem readStep {s : State} {bottom v x : BitVec 64} {i : Nat} {t : StateSnap} (c : Common s bottom v i t) (val : t.g[0] = sumTo x i) :
    Common s bottom v (i + 1) (path3.out image t (part x i)) ∧ (path3.out image t (part x i)).g[0] = sumTo x (i + 1) := by
  have m : (path3.out image t (part x i)).V = t.V := rfl
  refine ⟨⟨c.sp, fun j hj from4 not29 => ?_, ?_, ?_, by rw [m]; exact c.copy, by rw [m]; exact c.link29, by rw [m]; exact c.link30, by rw [m]; exact c.outside⟩, ?_⟩
  · rw [← c.same j hj from4 not29]
    simp (disch := omega) only [readOut, Vector.getElem_setIfInBounds_ne]
  · simp (disch := omega) only [readOut, Vector.getElem_setIfInBounds_ne, c.start]
  · simp (disch := omega) only [readOut, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self, c.count]
    rw [BitVec.ofNat_add (x := i + 1)]
  · simp (disch := omega) only [readOut, Vector.getElem_setIfInBounds_self, val, sumTo]

/-- The load may read element `i`, and finds byte `i` of x: the first loop has written it. -/
theorem readable {E : Env} {s : State} {bottom guard v x : BitVec 64} (grant : ByteBudget E s bottom 32) {i : Nat} (hi : i < 8) {t : StateSnap} (c : Common s bottom v i t) (all : Filled t.V bottom x 8) :
    SpanAt (scope bottom guard) (baseOf (path1.after11 image t).g (path1.after11 image t).sp 3 + BitVec.ofInt 64 (-1)) 1 1 ∧
    ReadOK s t.V (baseOf (path1.after11 image t).g (path1.after11 image t).sp 3 + BitVec.ofInt 64 (-1)) 1 (part x i) := by
  have at' := place c.start c.count
  obtain ⟨span, perm⟩ := FrameSlots.grantAt grant i 1 1 (by omega) (by omega) (by decide) at'
  refine ⟨StackGuard.spanStack span, ?_⟩
  rw [at'] at perm ⊢
  exact (all i hi).read perm.normal perm.access.low

section
variable {plan : AccessPlan} {E : Env} (l : Loaded image plan E) (good : E.Safe) (det : CodeDet E.code)
  (s : State) {bottom : BitVec 64} (grant : ByteBudget E s bottom 32) (guard v x : BitVec 64)
include l good det grant

theorem fillBack (i : Nat) (hi : i < 8) : RecordedContractN plan E (scope bottom guard) 6 (site image 10) (site image 10)
    (Writing s bottom v x i) (Writing s bottom v x (i + 1)) := by
  intro u here ⟨t, snap, c, val, old⟩
  obtain ⟨span, perm⟩ := FrameSlots.grantAt grant i 1 1 (by omega) (by omega) (by decide) (place c.start c.count)
  obtain ⟨fl, some, holds⟩ := fillAgain t
  have go : condHolds 1 fl = true := by rw [holds, c.count]; exact decide_eq_true ((last10 (by omega)).2 (by omega))
  obtain ⟨w, path, there, snap', log⟩ := path1.body l good det s _ t (StackGuard.spanStack span) perm ⟨fl, some, go⟩ u here snap
  exact ⟨w, path, there, ⟨_, snap', fillStep (by omega) c val old⟩, log⟩

theorem fillLast : RecordedContractN plan E (scope bottom guard) 8 (site image 10) (site image 18)
    (Writing s bottom v x 8) (Reading s bottom (cleared v) x 0) := by
  intro u here ⟨t, snap, c, val, old⟩
  obtain ⟨span, perm⟩ := FrameSlots.grantAt grant 8 1 1 (by decide) (by decide) (by decide) (place c.start c.count)
  obtain ⟨fl, some, holds⟩ := fillAgain t
  have go : condHolds 1 fl = false := by rw [holds, c.count]; decide
  obtain ⟨w, path, there, snap', log⟩ := path2.body l good det s _ t (StackGuard.spanStack span) perm ⟨fl, some, go⟩ u here snap
  obtain ⟨c', all⟩ := ninth c val old
  have g := (fillEnd t).1
  have m := (fillEnd t).2.2
  refine ⟨w, path, there, ⟨_, snap', ⟨(fillEnd t).2.1.trans c'.sp, fun j hj from4 not29 => ?_, ?_, ?_, m ▸ c'.copy, m ▸ c'.link29, m ▸ c'.link30, m ▸ c'.outside⟩, ?_, m ▸ all⟩, log⟩
  · rw [← c'.same j hj from4 not29]; simp (disch := omega) only [g, Vector.getElem_setIfInBounds_ne]
  · simp (disch := omega) only [g, Vector.getElem_setIfInBounds_ne, c'.start]
  · simp (disch := omega) only [g, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
  · simp (disch := omega) only [g, Vector.getElem_setIfInBounds_self, sumTo]

theorem readBack (i : Nat) (hi : i < 7) : RecordedContractN plan E (scope bottom guard) 6 (site image 18) (site image 18)
    (Reading s bottom v x i) (Reading s bottom v x (i + 1)) := by
  intro u here ⟨t, snap, c, val, all⟩
  obtain ⟨span, perm⟩ := readable grant (by omega) c all
  obtain ⟨fl, some, holds⟩ := readAgain t (part x i)
  have go : condHolds 1 fl = true := by rw [holds, c.count]; exact decide_eq_true ((last9 (by omega)).2 (by omega))
  obtain ⟨w, path, there, snap', log⟩ := path3.body l good det s _ t (part x i) span perm ⟨fl, some, go⟩ u here snap
  obtain ⟨c', val'⟩ := readStep c val
  exact ⟨w, path, there, ⟨_, snap', c', val', all⟩, log⟩

end

/-! After the second loop: the check of the guard. `d25` is loaded from the slot, `d26` is the copy, `d27` the guard. -/
section
variable (t : StateSnap) (d20 : BitVec 8) (d25 d26 d27 : BitVec 64)
theorem V24 : (path4.after24 image t d20).V = (path3.out image t d20).V := snap_memory _ _ _ _
theorem S24 : (path4.after24 image t d20).sp = (path3.out image t d20).sp := snap_sp _ _ _ _
theorem V25 : (path4.after25 image t d20 d25).V = (path4.after24 image t d20).V := snap_memory _ _ _ _
theorem S25 : (path4.after25 image t d20 d25).sp = (path4.after24 image t d20).sp := snap_sp _ _ _ _
theorem V26 : (path4.after26 image t d20 d25 d26).V = (path4.after25 image t d20 d25).V := snap_memory _ _ _ _
theorem T24 : (path4.after24 image t d20).g = (path3.out image t d20).g.setIfInBounds 1 0x1008f000#64 :=
  congrArg ((path3.out image t d20).g.setIfInBounds 1) (page24 _ _)
theorem T25 : (path4.after25 image t d20 d25).g = (path4.after24 image t d20).g.setIfInBounds 1 d25 :=
  congrArg ((path4.after24 image t d20).g.setIfInBounds 1) (Transfer.loadX d25)
theorem T26 : (path4.after26 image t d20 d25 d26).g = (path4.after25 image t d20 d25).g.setIfInBounds 3 d26 :=
  congrArg ((path4.after25 image t d20 d25).g.setIfInBounds 3) (Transfer.loadX d26)
theorem T27 : (path4.after27 image t d20 d25 d26 d27).g = (path4.after26 image t d20 d25 d26).g.setIfInBounds 2 d27 :=
  congrArg ((path4.after26 image t d20 d25 d26).g.setIfInBounds 2) (Transfer.loadX d27)

/-- THE CHECK. When the copy from the stack and the guard are different numbers, the branch to the call of `__stack_chk_fail` IS taken. -/
theorem caught {w v : BitVec 64} (ne : w ≠ v) : ∃ fl, (path4.out image t d20 d25 w v).fl = some fl ∧ condHolds 1 fl = true := by
  have x3 : (path4.after27 image t d20 d25 w v).g[3] = w := by
    simp (disch := omega) only [T27, T26, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
  have x2 : (path4.after27 image t d20 d25 w v).g[2] = v := by simp only [T27, Vector.getElem_setIfInBounds_self]
  refine ⟨_, rfl, (congrArg (condHolds 1) (StackGuard.flags _ 3 2 3 (by decide) (by decide))).trans ?_⟩
  change condHolds 1#4 (FlagValue.arithmetic true (path4.after27 image t d20 d25 w v).g[3] (path4.after27 image t d20 d25 w v).g[2]) = true
  rw [x3, x2, CompareValue.sub_ne (.inr rfl)]
  exact decide_eq_true ne

theorem addr25 : (path4.after24 image t d20).g[1] + BitVec.ofInt 64 3160 = slot := by
  simp only [T24, Vector.getElem_setIfInBounds_self]; decide
theorem addr27 (guard : BitVec 64) : (path4.after26 image t d20 guard d26).g[1] + BitVec.ofInt 64 0 = guard := by
  simp (disch := omega) only [T26, T25, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]; exact BitVec.add_zero _
theorem addr2 : (path0.after1 image t).g[1] + BitVec.ofInt 64 3160 = slot := by
  simp only [E1, Vector.getElem_setIfInBounds_self]; decide
theorem addr6 (guard : BitVec 64) : (path0.after5 image t guard).g[1] + BitVec.ofInt 64 0 = guard := by
  obtain ⟨y, h⟩ := E5 t guard
  simp (disch := omega) only [h, E4, E3, E2, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]; exact BitVec.add_zero _
end

/-- The last round, the check, and the branch to the call. -/
theorem toCall {plan : AccessPlan} {E : Env} (l : Loaded image plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) {bottom : BitVec 64} (grant : ByteBudget E s bottom 32) (guard v x : BitVec 64) (cell : Claim.GuardCell s bottom 32 slot guard) (value : Claim.GuardCell s bottom 32 guard v) (eight : guard.toNat % 8 = 0)
    (bad : v.extractLsb' 0 8 ≠ 0#8) :
    RecordedContractN plan E (scope bottom guard) 13 (site image 18) (site image 34) (Reading s bottom (cleared v) x 7) (fun _ => True) := by
  intro u here ⟨t, snap, c, val, all⟩
  obtain ⟨span, perm⟩ := readable grant (by decide) c all
  obtain ⟨fl, some, holds⟩ := readAgain t (part x 7)
  have go : condHolds 1 fl = false := by rw [holds, c.count]; decide
  obtain ⟨c', _⟩ := readStep c val
  have at0 := c'.sp
  have at8 : (path3.out image t (part x 7)).sp + BitVec.ofInt 64 8 = bottom + BitVec.ofNat 64 8 := FrameSlots.move at0 (by decide)
  have even := FrameSlots.aligned grant 0 (by decide) at0
  have word8 := FrameSlots.grantAt grant 8 8 8 (by decide) (by decide) (by decide) at8
  obtain ⟨w, path, there, snap', log⟩ := path4.body l good det s (scope bottom guard) t (part x 7) guard (cleared v) v
    span perm ⟨fl, some, go⟩
    (by rw [base1, addr25]; exact StackGuard.spanSlot (by decide) (by decide)) (by rw [base1, addr25, V24]; exact StackGuard.later cell c'.outside)
    (by rw [base31, S25, S24]; exact StackGuard.spanStack word8.1) (by rw [base31, S25, S24, V25, V24]; exact FrameSlots.readWord grant (by decide) at8 c'.copy)
    (by rw [S25, S24]; exact even)
    (by rw [base1, addr27]; exact StackGuard.spanGuard value eight) (by rw [base1, addr27, V26, V25, V24]; exact StackGuard.later value c'.outside) u here snap
  obtain ⟨fl', some', holds'⟩ := caught t (part x 7) guard (w := cleared v) (v := v) (fun e => bad (by rw [← e]; exact cleared_low v))
  obtain ⟨w', path', there', _, log'⟩ := Loop.latch (P := scope bottom guard) (s := s) (t := path4.out image t (part x 7) guard (cleared v) v)
    l good det 30 34 ⟨4, 1⟩ true rfl (by decide +kernel) there snap' some' holds'
  exact ⟨w', path.append path', there', trivial, log.append log'⟩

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

/-- The first instruction of `__stack_chk_fail`, from the program file. -/
def target : BitVec 64 := 0x1000ba80

/-- 10 instructions, 8 rounds of 6 and one of 8, 7 rounds of 6 and one of 13: then the call, instruction 122. The run comes to it for every x and
every guard whose lowest byte is not 0. The code at the target must be there. What it does is not asked. -/
theorem reached {guard v : BitVec 64} {plan : AccessPlan} {E : Env} {s : State} (l : Claim.Loaded plan E [code]) (good : E.Safe) (det : CodeDet E.code)
    (start : At E (site image 0) s) (grant : ByteBudget E s (s.regs.SP_EL0 - BitVec.ofNat 64 32) 32) (eight : guard.toNat % 8 = 0)
    (cell : Claim.GuardCell s (s.regs.SP_EL0 - BitVec.ofNat 64 32) 32 slot guard) (value : Claim.GuardCell s (s.regs.SP_EL0 - BitVec.ofNat 64 32) 32 guard v)
    (bad : v.extractLsb' 0 8 ≠ 0#8) (there : ∃ w, E.code target w) : ∃ u, Run E 122 s u ∧ u.regs._PC = target := by
  generalize hb : s.regs.SP_EL0 - BitVec.ofNat 64 32 = bottom at grant cell value
  replace l : Loaded image plan E := l
  generalize hx : (initial s).g[0] = x
  have top : (initial s).sp = bottom + BitVec.ofNat 64 32 := by rw [← hb]; exact FrameSlots.top _ _
  -- sub sp, sp, #32
  have down : (path0.after0 image (initial s)).sp = bottom + BitVec.ofNat 64 0 :=
    (KitL1.addSubImmU_val64 _ _ _ rfl).trans (FrameSlots.lower top (by decide))
  have even : stackOK (path0.after0 image (initial s)).sp 31 := FrameSlots.aligned grant 0 (by decide) down
  have word8 := FrameSlots.grantAt grant 8 8 8 (by decide) (by decide) (by decide) (at8 down)
  have pair16 := FrameSlots.grantAt grant 16 16 8 (by decide) (by decide) (by decide) (at16 down)
  have e1 : Versions.Effect (Claim.memory s) (path0.after1 image (initial s)).V bottom 32 := by
    rw [show (path0.after1 image (initial s)).V = (path0.after0 image (initial s)).V from snap_memory _ _ _ _,
      show (path0.after0 image (initial s)).V = Claim.memory s from snap_memory _ _ _ _]; exact fun _ _ => rfl
  obtain ⟨copy, link29, link30, e4, outside⟩ := enterSlots guard v down
  obtain ⟨one, array, others⟩ := enterNumbers (initial s) guard v
  have enter : RecordedContractN plan E (scope bottom guard) 10 (site image 0) (site image 10) (atSnap s (initial s)) (Writing s bottom v x 0) := by
    intro w here snap
    obtain ⟨u, path, there, snap', log⟩ := path0.body l good det s (scope bottom guard) (initial s) guard v
      (by rw [base1, addr2]; exact StackGuard.spanSlot (by decide) (by decide)) (by rw [base1, addr2]; exact StackGuard.later cell e1)
      (by rw [S3]; exact StackGuard.spanStack pair16.1) (by rw [S3]; exact even) (by rw [S3]; exact pair16.2)
      (by rw [base1, addr6]; exact StackGuard.spanGuard value eight)
      (by rw [base1, addr6, show (path0.after5 image (initial s) guard).V = (path0.after4 image (initial s) guard).V from snap_memory _ _ _ _]; exact StackGuard.later value e4)
      (by rw [base31, S6]; exact StackGuard.spanStack word8.1) (by rw [base31, S6]; exact word8.2) (by rw [S6]; exact even) w here snap
    exact ⟨u, path, there, ⟨_, snap', ⟨(S9 _ _ _).trans down, fun j hj from4 not29 => others j hj (by omega) (by omega) (by omega) not29,
      array.trans (down.trans (BitVec.add_zero _)), one, copy, link29, link30, outside⟩,
      (others 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by rw [hx, Nat.mul_zero, BitVec.ushiftRight_zero]),
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩, log⟩
  have first := roundsThen (fun k => Writing s bottom v x (8 - k)) 8 6 8
    (fun k hk => by rw [show 8 - k = 8 - (k + 1) + 1 by omega]; exact fillBack l good det s grant guard v x _ (by omega)) (fillLast l good det s grant guard v x)
  have second := roundsThen (fun k => Reading s bottom (cleared v) x (7 - k)) 7 6 13
    (fun k hk => by rw [show 7 - k = 7 - (k + 1) + 1 by omega]; exact readBack l good det s grant guard (cleared v) x _ (by omega)) (toCall l good det s grant guard v x cell value eight bad)
  obtain ⟨u, path, at34, _, _⟩ := ((enter.seq first).seq second) s start (startSnap s)
  have call : BlSite E (site image 34) target 0x94002c82#32 11394#26 :=
    { mem := l.code 34 (by decide), targetMem := there, cont := continues_of_all (words := listing.words) (idxs := [34]) (by decide +kernel) 34 (by decide), cf := by decide +kernel, enc := by decide +kernel
      nr := by decide +kernel, low := by decide, tgt := by decide +kernel }
  obtain ⟨w, one, ⟨pc, _⟩, _, _⟩ := step_bl_at good det call at34
  exact ⟨w, path.append one, pc⟩

/-! ## 6. One start state: x = 0x0807060504030201, SP = 8192, and the guard holds 0x1122334455667701 -/

section
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep

/-! Two runs from the same state go through the same states. This is the text of the library's ReturnPath.lean, where it is private. -/
variable {a b c : LinuxK} {xs ys : List RunStep} {ks ls : List LinuxK} {os ps : List OSWitness.Standard.V1ProcessFrame.Source} {s₀ u v : State}

theorem postEq {p q : RunStep} {o r} {i j : LinuxK} (x : cycleEdge 0 a p o i) (y : cycleEdge 0 b q r j) (eq : p.pre = q.pre) : p.post = q.post := by
  have first := x.2.2.2.2.2.1
  have second := y.2.2.2.2.2.1
  rw [eq] at first
  unfold SailCycleV42 at first second
  injection first.symm.trans second

theorem comparePaths (x : PathOf (cycleEdge 0) a s₀ xs ks os b u) (y : PathOf (cycleEdge 0) a s₀ ys ls ps c v) :
    (xs.length = ys.length → u = v) ∧ (xs.length < ys.length → ∃ p ∈ ys, p.pre = u) := by
  induction x generalizing ys ls ps with
  | nil =>
    cases y with
    | nil => exact ⟨fun _ => rfl, fun h => False.elim ((Nat.lt_irrefl _) h)⟩
    | cons pre _ _ => exact ⟨by simp, fun _ => ⟨_, List.mem_cons_self .., pre⟩⟩
  | cons pre edge _ ih =>
    cases y with
    | nil => simp
    | cons eq next tail =>
      cases edge.2.2.2.2.1
      cases next.2.2.2.2.1
      rw [← postEq edge next (pre.trans eq.symm)] at tail
      obtain ⟨same, earlier⟩ := ih tail
      refine ⟨fun h => same (Nat.succ.inj h), fun h => ?_⟩
      obtain ⟨p, mem, e⟩ := earlier (Nat.lt_of_succ_lt_succ h)
      exact ⟨p, List.mem_cons_of_mem _ mem, e⟩
end

/-- Byte `j` of a list of 32-bit words. -/
def byteOf (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8

/-- Memory: the code at its address, the slot with the address of the guard, the guard, the first instruction of `__stack_chk_fail`, 0 elsewhere. The stack needs no contents. -/
def page (i : Nat) : BitVec 8 :=
  if 268437488 ≤ i ∧ i < 268437628 then byteOf [0xd10083ff, 0xf0000461, 0xf9462c21, 0x910003e2, 0xa9017bfd, 0x910043fd, 0xf9400023, 0xf90007e3, 0xd2800003, 0xd2800021, 0x8b010043, 0x91000421, 0x381ff060, 0xd348fc00, 0xf100283f, 0x54ffff61, 0xd2800021, 0xd2800000, 0x8b010043, 0x91000421, 0x385ff063, 0x8b030000, 0xf100243f, 0x54ffff61, 0xf0000461, 0xf9462c21, 0xf94007e3, 0xf9400022, 0xeb020063, 0xd2800002, 0x54000081, 0xa9417bfd, 0x910083ff, 0xd65f03c0, 0x94002c82] (i - 268437488) else
  if 269024344 ≤ i ∧ i < 269024352 then byteOf [0x1008dd50, 0] (i - 269024344) else
  if 269016400 ≤ i ∧ i < 269016408 then byteOf [0x55667701, 0x11223344] (i - 269016400) else
  if 268483200 ≤ i ∧ i < 268483204 then byteOf [0xa9bf7bfd] (i - 268483200) else 0

def sites : List Nat := [268437488, 268437492, 268437496, 268437500, 268437504, 268437508, 268437512, 268437516, 268437520, 268437524, 268437528, 268437532, 268437536, 268437540, 268437544, 268437548, 268437552, 268437556, 268437560, 268437564, 268437568, 268437572, 268437576, 268437580, 268437584, 268437588, 268437592, 268437596, 268437600, 268437604, 268437608, 268437612, 268437616, 268437620, 268437624, 268483200]
/-- Page 1, that is 4096 to 8191, may be written, and the page of the guard, too. -/
def mapping := Platform.Linked.mappingFor sites 269024344 [1, 65677]
abbrev back := 0x3000#64
/-- The function may write the 32 bytes from 8160 on and nothing else. -/
abbrev machine := Platform.Linked.outputEnv page sites back 8160 32
/-- The start: the registers, then SP. -/
abbrev args : SynCore.Input :=
  ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 0x0807060504030201).setIfInBounds 30 back,
    0x2000, false, 2#2⟩
abbrev start := @Platform.Linked.state args mapping 268437488#64

theorem checked : Platform.Linked.valid mapping page sites back = true := by decide +kernel
theorem writable : mapping.outputOK 8160 32 = true := by decide +kernel

theorem quietSafe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have apart : (sites.all fun i => decide (i + 4 ≤ 8160 ∨ 8160 + 32 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using apart

theorem placed : Loaded image accessPlan machine :=
  loaded (Platform.Linked.links (bytes := page) (sites := sites)
    (pc := site image) (words := listing.words) (count := listing.count) (ret := back) (by decide +kernel))

theorem entered : At machine (site image 0) start :=
  Platform.Linked.initialAt (d := args) (i := 268437488) rfl checked (by decide +kernel)

/-- The stack: 32 bytes below SP that can be written, one by one and in steps of 16. -/
theorem grant : ByteBudget machine start (start.regs.SP_EL0 - BitVec.ofNat 64 32) 32 :=
  Platform.Linked.byteBudget (d := args) 268437488#64 writable 8160 32 (by decide) (by decide) (by decide +kernel) rfl

abbrev bottom : BitVec 64 := start.regs.SP_EL0 - BitVec.ofNat 64 32

/-- The address of the guard, from the program file. -/
def guard : BitVec 64 := 0x1008dd50

/-- The slot holds the address of the guard. -/
theorem slotCell : Claim.GuardCell start bottom 32 slot guard :=
  ⟨Platform.Linked.readWord (d := args) mapping 268437488#64 269024344 guard rfl (by decide +kernel) (by decide +kernel), by unfold Versions.Apart; decide +kernel⟩
/-- The guard holds 0x1122334455667701. -/
theorem guardCell : Claim.GuardCell start bottom 32 guard 0x1122334455667701 :=
  ⟨Platform.Linked.readWord (d := args) mapping 268437488#64 269016400 0x1122334455667701 rfl (by decide +kernel) (by decide +kernel), by unfold Versions.Apart; decide +kernel⟩

/-- THE CLAIM IS FALSE for the wrong program: no number of steps and no result makes it true. `result` in examples/bytesum is the same claim for the
right program. The run comes to the call, and with it to an instruction that is not one of the function. A run that returns would have to go
through the same state. -/
theorem claim_false (steps : (Nat → BitVec 64) → Nat) (value : (Nat → BitVec 64) → BitVec 64) :
    ¬ Claim.Guarded 64 code 4 0 32 slot steps value := by
  intro h
  obtain ⟨t, path, log, stop, _⟩ := h guard 0x1122334455667701 accessPlan machine start placed quietSafe
    (Platform.Linked.det checked) entered grant (by decide +kernel) (by decide) slotCell guardCell (by decide +kernel) rfl
  obtain ⟨u, ran, pc⟩ := reached placed quietSafe (Platform.Linked.det checked) entered grant (by decide) slotCell guardCell (by decide)
    ⟨_, 268483200, by decide, by decide, rfl⟩
  obtain ⟨xs, ks, os, x, lx, wx⟩ := ran.path 0 (OSWitness.Standard.v1QuietK 0 0)
  obtain ⟨ys, ls, ps, y, ly, wy⟩ := log.visits 0 (OSWitness.Standard.v1QuietK 0 0)
  rcases Nat.lt_trichotomy (steps (Claim.arg 64 start)) 122 with less | same | more
  · obtain ⟨p, mem, e⟩ := (comparePaths y x).2 (by omega)
    exact (wx p mem).1 (by rw [e]; exact stop)
  · have e := (comparePaths x y).1 (by omega)
    rw [e] at pc
    exact absurd (pc.symm.trans stop) (by decide +kernel)
  · obtain ⟨p, mem, e⟩ := (comparePaths x y).2 (by omega)
    obtain ⟨_, _, op, align, row, _⟩ := wy p mem
    rw [e, pc, show accessPlan target = none by decide +kernel] at row
    cases row

end OpenDoor.bytefar
end
