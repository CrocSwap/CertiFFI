/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Walk.StoreAnyAddress
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
/-! `sturh wzr, [x0, #42]` and `strh w1, [x0, #42]` with x0 = 0x100000fd5: the two bytes lie at 0x100000fff and 0x100001000, an odd address, on two pages. No premise is left open. -/
noncomputable section
namespace CertiFFI.Card.Tests.StoreHalfAnyAddress
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle Platform.Linked
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 20000
abbrev home : BitVec 64 := 0x5000#64
abbrev dataAt : Nat := 0x100000ff0
def words (i : Nat) : BitVec 32 := [0x7802a01f#32, 0x79005401#32, 0xd65f03c0#32].getD i 0
def pc (i : Nat) : BitVec 64 := BitVec.ofNat 64 (0x80000250 + 4 * i)
/-- The 24 bytes of data are 0xff before. -/
def page (i : Nat) : BitVec 8 :=
  if 0x80000250 ≤ i ∧ i < 0x8000025c then (words ((i - 0x80000250) / 4)).extractLsb' (8 * ((i - 0x80000250) % 4)) 8 else
  if dataAt ≤ i ∧ i < dataAt + 24 then 0xff else 0
def sites : List Nat := (List.range 3).map (0x80000250 + 4 * ·)
def pages : Mapping := mappingFor sites dataAt [0x100000, 0x100001]
abbrev machine : Env := outputEnv page sites home dataAt 24
abbrev regs : Vector (BitVec 64) 31 := (((Vector.replicate 31 0).setIfInBounds 0 0x100000fd5).setIfInBounds 1 0xabcd).setIfInBounds 30 home
abbrev args : SynCore.Input := ⟨page, regs, 0x2000, false, 0#2⟩
abbrev first : State := @Platform.Linked.state args pages 0x80000250#64
theorem checked : valid pages page sites home = true := by decide +kernel
theorem safe : machine.Safe := by
  apply outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ dataAt ∨ dataAt + 24 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
theorem placed : ∀ i < 3, machine.code (pc i) (words i) :=
  links (bytes := page) (sites := sites) (pc := pc) (words := words) (count := 3) (ret := home) (by decide +kernel)
theorem fine : [0, 1].all (fun i => wordContinuesOk (words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (words i)) = true := by decide +kernel
theorem window : pages.outputOK dataAt 24 = true := by decide +kernel
theorem writable : WriteNormalOK machine first 0x100000fff#64 2 :=
  Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := home) 0x80000250#64 window 0x100000fff 2 (by decide) (by decide)
/-- The address is odd, and its two bytes lie on two pages. -/
theorem places : 0x100000fff % 2 ≠ 0 ∧ 0x100000fff / 4096 ≠ (0x100000fff + 1) / 4096 := by decide

def zero : Nat → BitVec 8 := fun j => (Sail.BitVec.castWidth (m := 2 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 16 31 (IsaWitness.Release.Export.KitL1.onGpr regs))).extractLsb' (8 * j) 8
def low : Nat → BitVec 8 := fun j => (Sail.BitVec.castWidth (m := 2 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 16 1 (IsaWitness.Release.Export.KitL1.onGpr regs))).extractLsb' (8 * j) 8
theorem sturh (V : Bytes) : Timed 1 machine (pc 0) (pc 1) (atState first regs 0x2000 none V) (atState first regs 0x2000 none (patch V 0x100000fff 2 zero)) :=
  stepSturhNormalTimed safe (det checked) ⟨42, 0, 31⟩ (placed 0 (by decide)) (placed 1 (by decide))
    (continues_of_all fine 0 (by decide)) (nonRaiser_of_all fine 0 (by decide)) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun h => absurd h (by decide)) (.inr (.inl rfl)) writable
theorem strh (V : Bytes) : Timed 1 machine (pc 1) (pc 2) (atState first regs 0x2000 none V) (atState first regs 0x2000 none (patch V 0x100000fff 2 low)) :=
  stepStrhUNormalTimed safe (det checked) ⟨21, 0, 1⟩ (placed 1 (by decide)) (placed 2 (by decide))
    (continues_of_all fine 1 (by decide)) (nonRaiser_of_all fine 1 (by decide)) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun h => absurd h (by decide)) (.inr (.inl rfl)) writable
/-- What the two bytes are: 0 and 0; then the low half of w1, low byte first. -/
theorem bytes : zero 0 = 0 ∧ zero 1 = 0 ∧ low 0 = 0xcd ∧ low 1 = 0xab := by decide +kernel
end CertiFFI.Card.Tests.StoreHalfAnyAddress
end
