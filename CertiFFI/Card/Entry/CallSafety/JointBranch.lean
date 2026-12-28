/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.JointSecond
public import CertiFFI.Card.Entry.CallSafety.KnownCall
public import CertiFFI.Card.Entry.CallSafety.BranchValue
public import CertiFFI.Card.Entry.CallSafety.CompareValue

/-! A branch on the result of a call, where only the low bits of the result register are
known, and a jump (`B`) into a certified function as the last step. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open Claim (Code)
open Claim.Memory
set_option autoImplicit false

/-! ## 1. What `Works` says of a result of `n` bits. The higher bits of the register are not known. -/
section
variable {g : Vector (BitVec 64) 31} {n : Nat} {v : BitVec n}

/-- From the callee's certificate (`Answer.bits r 0 n`) to the register. -/
theorem lowOf {r : Nat} (hr : r < 31) (h : slice g r n 0 = v) : g[r].setWidth n = v := by
  subst h
  show _ = Claim.reg n g r
  unfold Claim.reg
  by_cases full : n = 64
  · subst full
    simp [hr]
  · simp only [hr, full, dite_true, dite_false]
    exact BitVec.eq_of_getLsbD_eq fun i hi => by simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi]

variable (r : BitVec 5) (hr : r.toNat < 31)

/-- One bit of a number, as `BranchValue` writes it. -/
theorem bitZero {w : Nat} (x : BitVec w) (i : Nat) (hi : i < w) : (x &&& BitVec.twoPow w i = 0#w) ↔ x.getLsbD i = false := by
  rw [BitVec.and_twoPow]
  cases x.getLsbD i
  · simp
  · refine ⟨fun e => ?_, fun e => nomatch e⟩
    have := congrArg (fun y => y.getLsbD i) e
    simp [BitVec.getLsbD_twoPow, hi] at this

/-- TBZ, TBNZ on a bit that is known. -/
theorem lowBit (h : g[r.toNat].setWidth n = v) (b : BitVec 5) (hb : b.toNat < n) {m : BitVec n} (hm : m = BitVec.twoPow n b.toNat) :
    tbzIsZero 0#1 b r g = decide (v &&& m = 0#n) := by
  subst hm
  rw [BranchValue.bitLClear g r hr rfl b rfl, decide_eq_decide, bitZero _ _ (by omega), bitZero _ _ hb, ← h, BitVec.getLsbD_setWidth]
  simp [hb]

/-- `uxtb` or `and w, w, #255` on a result of 8 bits. -/
theorem lowByte {x : BitVec 64} {v : BitVec 8} (h : x.setWidth 8 = v) : x.setWidth 32 &&& 255#32 = v.setWidth 32 := by
  rw [CompareValue.maskByte (by decide), ← h]
  exact congrArg (BitVec.setWidth 32) (BitVec.setWidth_setWidth_of_le x (by decide))

/-- A bool: the program tests bit 0, the model says 0 or 1. For other values they can differ, for example for 2. -/
theorem boolBit {v : BitVec 8} (range : v = 0#8 ∨ v = 1#8) : (v &&& 1#8 = 0#8) ↔ (v = 0#8) := by
  rcases range with rfl | rfl <;> decide

/-- The same, for the whole register that the instruction writes. -/
theorem lowByteFull {x : BitVec 64} {v : BitVec 8} (h : x.setWidth 8 = v) : (x.setWidth 32 &&& 255#32).setWidth 64 = v.setWidth 64 := by
  rw [lowByte h]
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp only [BitVec.toNat_setWidth]
  omega

theorem lowSign {v : BitVec 32} (h : g[r.toNat].setWidth 32 = v) : tbzIsZero 0#1 31#5 r g = decide (0 ≤ v.toInt) := by
  rw [BranchValue.signWClear g r hr rfl 31#5 rfl, h]

theorem lowZero {v : BitVec 32} (h : g[r.toNat].setWidth 32 = v) : cbzIsZero 0#1 r g = decide (v = 0#32) := by
  rw [CompareValue.cbzW g r hr rfl, h]
end

/-- Back from a register that holds a 32-bit number to the number. -/
theorem lowBack (k : BitVec 32) : (k.setWidth 64).extractLsb' 0 32 = k := by
  apply BitVec.eq_of_toNat_eq
  have := k.isLt
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]
  omega

/-- MOV Wd, Wm: the upper half of the new register is 0. `Transfer.copyX` for 32 bits. -/
theorem copyW (g : Vector (BitVec 64) 31) (rm rd : BitVec 5) (hm : rm.toNat < 31) :
    (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands ⟨0, 0, rm, 0, 31, rd⟩) (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      BitVec.setWidth 64 (BitVec.setWidth 32 g[rm.toNat]) := by
  change BitVec.setWidth 64 (0#32 ||| (IsaWitness.Release.Export.KitL1.rd32G rm g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, BitVec.zero_or, WordResult.read g rm hm]
  rfl

/-- The flags of a comparison, from what is known of its two operands. -/
theorem lowFlags {w : Nat} {sub : Bool} {a b c d : BitVec w} (left : a = c) (right : b = d) :
    FlagValue.arithmetic sub a b = FlagValue.arithmetic sub c d := by rw [left, right]

/-! ## 2. The jump as the last step -/
/-- `callee` is what its certificate gives (`Works` with `steps = none`, or any other form) at its first instruction, for the caller's snapshot `out`
before the jump. Its return is ours, so X30 must hold our return address again. -/
theorem jumpLast {α : Type} {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {R : α → State → Prop} {base : BitVec 64} {t : Listing.Text}
    {width : Nat → Nat} {i : Nat} {f : Code} {reaches : List Code} {s u : State} {out : StateSnap} {a : α}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code) (loaded : Claim.Loaded plan E (f :: reaches))
    (live : 0 < f.text.count) (ok : KnownCall.tailOK base t i (Layout.pc f.pc f.text 0) = true)
    (cursor : At E (Layout.pc base t i) u) (snap : atSnap s out u) (link : out.g[30] = E.ret) (low : E.ret.toNat < 2^55)
    (callee : ∀ v, At E (Layout.pc f.pc f.text 0) v → atSnap s { out with fl := none } v → Claim.Stops plan E v scope (R a)) :
    GivesBack plan E scope R u a := by
  obtain ⟨v, one, first, entry, after⟩ :=
    KnownCall.tail (scope := scope) caller (Claim.loaded_mem _ loaded f (List.mem_cons_self ..)) live good det ok cursor snap
  have regs : v.regs.gpr = out.g := after.2.1
  obtain ⟨n, d, run, log, ret, post⟩ := callee v entry after low (by rw [regs]; exact link)
  exact ⟨1 + n, 1 + n, d, Nat.le_refl _, one.append run, first.append log, ret, post⟩

end CertiFFI.Card.Entry.CallSafety.Joint
end
