/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.CompareValue

/-! Signed conditions after CMP, over the natural-number reading of both operands.

A value loop reads each register as a natural number. A signed test keeps the
machine meaning: the two numbers are compared as two's-complement values of the
comparison width. No range of either operand is assumed. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.ValueSigned
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open FlagValue
set_option autoImplicit false

theorem lt {w : Nat} (hw : CompareValue.Width w) {x y : BitVec w} {a b : Nat}
    (hx : x.toNat = a) (hy : y.toNat = b) :
    condHolds 11#4 (arithmetic true x y) =
      decide ((BitVec.ofNat w a).toInt < (BitVec.ofNat w b).toInt) := by
  subst hx hy
  rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]
  exact CompareValue.sub_lt hw x y

theorem ge {w : Nat} (hw : CompareValue.Width w) {x y : BitVec w} {a b : Nat}
    (hx : x.toNat = a) (hy : y.toNat = b) :
    condHolds 10#4 (arithmetic true x y) =
      !decide ((BitVec.ofNat w a).toInt < (BitVec.ofNat w b).toInt) := by
  subst hx hy
  rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq,
    CompareValue.sub_ge hw x y, ← decide_not, decide_eq_decide]
  exact Int.not_lt.symm

theorem gt {w : Nat} (hw : CompareValue.Width w) {x y : BitVec w} {a b : Nat}
    (hx : x.toNat = a) (hy : y.toNat = b) :
    condHolds 12#4 (arithmetic true x y) =
      decide ((BitVec.ofNat w b).toInt < (BitVec.ofNat w a).toInt) := by
  subst hx hy
  rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]
  exact CompareValue.sub_gt hw x y

theorem le {w : Nat} (hw : CompareValue.Width w) {x y : BitVec w} {a b : Nat}
    (hx : x.toNat = a) (hy : y.toNat = b) :
    condHolds 13#4 (arithmetic true x y) =
      !decide ((BitVec.ofNat w b).toInt < (BitVec.ofNat w a).toInt) := by
  subst hx hy
  rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq,
    CompareValue.sub_le hw x y, ← decide_not, decide_eq_decide]
  exact Int.not_lt.symm
