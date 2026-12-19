/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.View

@[expose] public section
open IsaWitness.Std IsaWitness.Std.Translate

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
set_option autoImplicit false

/-- A total byte map over virtual addresses. -/
abbrev ByteMap := BitVec 64 → BitVec 8

/-- `n` bytes at `a` hold `v`, little-endian: byte `j` of `v` is at `a + j`. -/
def Field (m : ByteMap) (a : BitVec 64) (n : Nat) (v : BitVec (n * 8)) : Prop :=
  ∀ j < n, m (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8

/-- The `n` little-endian bytes at `a`: byte `0` is the low byte. -/
def readLE (m : ByteMap) : BitVec 64 → (n : Nat) → BitVec (n * 8)
  | _, 0 => 0#0
  | a, n + 1 =>
    BitVec.cast (by omega : n * 8 + 8 = (n + 1) * 8)
      (BitVec.append (readLE m (a + 1#64) n) (m a))

/-- The byte map after writing `v` (`n` little-endian bytes) at `a`; nonwrapping use only. -/
def writeLE (m : ByteMap) (a : BitVec 64) (n : Nat) (v : BitVec (n * 8)) : ByteMap :=
  fun x => if a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n then
    v.extractLsb' (8 * (x.toNat - a.toNat)) 8 else m x

/-- The bytes of the field at `a` of length `n`. -/
def FieldAddr (a : BitVec 64) (n : Nat) (x : BitVec 64) : Prop :=
  ∃ j < n, x = a + BitVec.ofNat 64 j

/-- `m` mirrors `s` on `F`: every address of `F` reads `m`'s byte in the EL0 view. -/
def Mirrors (s : State) (m : ByteMap) (F : BitVec 64 → Prop) : Prop :=
  ∀ x, F x → el0ReadByte? s x = some (m x)

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
