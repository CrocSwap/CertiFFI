/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SavedStep
public import CertiFFI.Card.Entry.CallSafety.VersionSnapshots
public import CertiFFI.Card.Entry.CallSafety.TransferOps
public import CertiFFI.Card.Walk.ByteBudget
public import CertiFFI.Card.Walk.Readback
public import CertiFFI.Card.Interrupt.SpanAt

/-! Private slots of one leaf frame. Offsets count up from the bottom of the
allocation, so separation is a comparison of numbers. The grant supplies no
contents: a load needs the slot fact left by an earlier store. -/
open IsaWitness.Release.Export.KitMem (InFootX)
open IsaWitness.Release.Export.SvebM1b (pair16)
open IsaWitness.Release.Export.Walk (stp_pair)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.FrameSlots
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export KitMem SvebM1b
open IsaWitness.Std
open IsaWitness.Forms.Impl.LdstKit (storeData)
open Saved (Word Spill)
open Versions (Effect)
set_option autoImplicit false

variable {E : Env} {s : State} {b sp p c x y : Word} {n k m j size : Nat} {V U : Bytes}

theorem top (sp : Word) (n : Nat) :
    sp = sp - BitVec.ofNat 64 n + BitVec.ofNat 64 n :=
  (BitVec.sub_add_cancel _ _).symm

theorem move (h : sp = b + BitVec.ofNat 64 k)
    (eq : BitVec.ofNat 64 k + c = BitVec.ofNat 64 m) :
    sp + c = b + BitVec.ofNat 64 m := by
  rw [h, BitVec.add_assoc, eq]

theorem lower (h : sp = b + BitVec.ofNat 64 k)
    (eq : BitVec.ofNat 64 k + -c = BitVec.ofNat 64 m) :
    sp - c = b + BitVec.ofNat 64 m := by
  rw [BitVec.sub_eq_add_neg]
  exact move h eq

theorem aligned (grant : ByteBudget E s b n) (k : Nat) (fit : 16 * k ≤ n)
    (h : sp = b + BitVec.ofNat 64 (16 * k)) : stackOK sp 31 := by
  intro _
  rw [h]
  exact grant.alignBits k fit

theorem grantAt (grant : ByteBudget E s b n) (k size al : Nat) (fit : k + size ≤ n)
    (lane : k % al = 0) (unit : 16 % al = 0) (h : p = b + BitVec.ofNat 64 k) :
    SpanAt (InFootX b n) p size al ∧ WriteNormalOK E s p size := by
  subst h
  have wr := grant.write k size fit
  refine ⟨⟨wr.access.low, ?_, ?_⟩, wr⟩
  · have bot := grant.alignBot
    unfold Mem.Store.isAligned at bot
    rw [beq_iff_eq] at bot
    have low := grant.low
    have dvd : al ∣ b.toNat :=
      Nat.dvd_trans (Nat.dvd_of_mod_eq_zero unit) (Nat.dvd_of_mod_eq_zero bot)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64),
      Nat.mod_eq_of_lt (by omega : b.toNat + k < 2^64)]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add dvd (Nat.dvd_of_mod_eq_zero lane))
  · intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ⟨k + i, by omega, rfl⟩

theorem readWord (grant : ByteBudget E s b n) (fit : k + 8 ≤ n)
    (h : p = b + BitVec.ofNat 64 k) (slot : Spill V (b + BitVec.ofNat 64 k) 8 x) :
    ReadOK s V p 8 x := by
  subst h
  have wr := grant.write k 8 fit
  exact slot.read wr.normal wr.access.low

private theorem next (b : Word) (k : Nat) :
    b + BitVec.ofNat 64 k + 8#64 = b + BitVec.ofNat 64 (k + 8) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem readPair (grant : ByteBudget E s b n) (fit : k + 16 ≤ n)
    (h : p = b + BitVec.ofNat 64 k) (lo : Spill V (b + BitVec.ofNat 64 k) 8 x)
    (hi : Spill V (b + BitVec.ofNat 64 (k + 8)) 8 y) :
    ReadOK s V p 16 (pair16 x y) := by
  subst h
  have wr := grant.write k 16 fit
  rw [← next] at hi
  exact (lo.pair hi).read wr.normal wr.access.low

theorem storeWord {g : Vector (BitVec 64) 31} {r : BitVec 5}
    (hx : storeData 64 r (IsaWitness.Release.Export.KitL1.onGpr g) = x) (h : p = b + BitVec.ofNat 64 k) :
    Spill (patch V p 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8)
      (storeData 64 r (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))
      (b + BitVec.ofNat 64 k) 8 x := by
  subst h
  rw [hx, IsaWitness.Release.Export.KitLoad.castWidth_same]
  exact Spill.store V _ 8 x (by decide)

theorem storePair {g : Vector (BitVec 64) 31} {r t : BitVec 5}
    (hx : storeData 64 r (IsaWitness.Release.Export.KitL1.onGpr g) = x) (hy : storeData 64 t (IsaWitness.Release.Export.KitL1.onGpr g) = y)
    (h : p = b + BitVec.ofNat 64 k) :
    let W := patch V p 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (storeData 64 r (IsaWitness.Release.Export.KitL1.onGpr g))
      (storeData 64 t (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8)
    Spill W (b + BitVec.ofNat 64 k) 8 x ∧ Spill W (b + BitVec.ofNat 64 (k + 8)) 8 y := by
  subst h
  dsimp only
  rw [hx, hy, stp_pair, ← next]
  exact (Spill.store V _ 16 (pair16 x y) (by decide)).split

/-- A store in the same frame leaves every other slot as it was. -/
theorem carry (slot : Spill V (b + BitVec.ofNat 64 k) 8 x)
    (away : k + 8 ≤ j ∨ j + size ≤ k) (small : k + 8 ≤ 2^55 ∧ j + size ≤ 2^55)
    (h : p = b + BitVec.ofNat 64 j) (f : Nat → BitVec 8) :
    Spill (patch V p size f) (b + BitVec.ofNat 64 k) 8 x := by
  subst h
  apply slot.carry
  intro i hi
  apply Effect.ofPatch V _ size f
  have eq : b + BitVec.ofNat 64 k + BitVec.ofNat 64 i - (b + BitVec.ofNat 64 j) =
      BitVec.ofNat 64 (k + i) - BitVec.ofNat 64 j := by
    rw [← BitVec.sub_sub, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm b,
      BitVec.add_sub_cancel]
  rw [eq, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- No store in the frame can change a byte outside it. -/
theorem effect (old : Effect V U b n) (fit : j + size ≤ n) (small : n ≤ 2^55)
    (h : p = b + BitVec.ofNat 64 j) (f : Nat → BitVec 8) :
    Effect V (patch U p size f) b n := by
  subst h
  intro q hq
  refine (Effect.ofPatch U _ size f q ?_).trans (old q hq)
  rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (q - b).isLt
  omega

end CertiFFI.Card.Entry.CallSafety.FrameSlots
end
