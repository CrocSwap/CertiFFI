/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.TwoRunRegAgree
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WF
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Entry

/-!
# `Card.LessThanBit.CT0Witness`: CT0's two-secret non-vacuity (review-ct HIGH-3)

`ct0_nonvacuous`: two states related at the card's entry label (`ltbLab 0x80 0 0x40 secK r0K 0`:
equal on every public register and every PA outside the two limb objects, both in the scope
`LtbScope`) whose limbs, as the card's LDPs read them through the EL0 view, give different
results (`flow`): `a = 1, b = 0` in one, `a = 0, b = 1` in the other. So `CT0LessThanBit`'s
antecedent `SLow (ltbLab … 0) s s'` holds of a pair with different secrets and different answers:
the claim is not vacuous, and not about a pair whose result is already equal.

The states are IsaWitness's `LtbCt0Witness.stK true/false` (surge's `stC` with `x1 = 0x40`, the
two objects on the code page below the card's words; the secret limb bytes at PA `0x20008` and
`0x20048`). Model-level witness (burn-3 20:55Z), like the TrustV witness: the limbs sit on the
code page (witness-only layout), which is not Linux-realistic. The scope is CT0 rev 2's
(`CT0Entry.scope_stK`: code image, limbs in the EL0 read view). Not shown here: that a scope
state runs the card's 35 cycles (`RunG (UserCycle …) 35`), the run-existence half of CT0's
non-vacuity.
-/

@[expose] public section
set_option autoImplicit false

open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK secK)
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit

private theorem va_eq (o i : Nat) :
    BitVec.ofNat 64 o + 8 + BitVec.ofNat 64 i = BitVec.ofNat 64 (o + 8 + i) := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem limbsA : ∀ k : Bool, ∀ i, i < 32 →
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.secByte k (0 + 8 + i) =
      limbByte (if k then 1#64 else 0#64) 0 0 0 i := by decide

private theorem limbsB : ∀ k : Bool, ∀ i, i < 32 →
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.secByte k (0x40 + 8 + i) =
      limbByte (if k then 0#64 else 1#64) 0 0 0 i := by decide

/-- The limbs at `stK k`, as the EL0 view reads them: `a` at `0 + 8`, `b` at `0x40 + 8`. -/
theorem limbs_stK (k : Bool) : ∀ i, i < 32 →
    el0ReadByte? (stK k) (0#64 + 8 + BitVec.ofNat 64 i) =
      some (limbByte (if k then 1#64 else 0#64) 0 0 0 i) ∧
    el0ReadByte? (stK k) (0x40#64 + 8 + BitVec.ofNat 64 i) =
      some (limbByte (if k then 0#64 else 1#64) 0 0 0 i) := by
  intro i hi
  refine ⟨?_, ?_⟩
  · rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, va_eq 0 i,
      CT0WF.readByte_stK k _ (by omega), limbsA k i hi]
  · rw [show (0x40#64 : BitVec 64) = BitVec.ofNat 64 0x40 from rfl, va_eq 0x40 i,
      CT0WF.readByte_stK k _ (by omega), limbsB k i hi]

/-- The two answers differ: `1 < 0` is false, `0 < 1` is true. -/
theorem flow_differs : flow 1 0 0 0 0 0 0 0 ≠ flow 0 0 0 0 1 0 0 0 := by decide

/-- The two witness states are related at the card's entry label. -/
theorem slow_stK :
    SLow (ltbLab 0x80#64 0#64 0x40#64 secK CT0Entry.r0K 0) (stK true) (stK false) := by
  refine ⟨⟨CertiFFI.Card.Rules.Release.Export.TwoRunRegAgree.agree_refl _ _, rfl, rfl,
    fun p hp => CT0WF.mem_stK_low true false p hp,
    trivial, trivial⟩, ?_, ?_⟩
  · exact CT0Entry.scope_stK true
  · exact CT0Entry.scope_stK false

/-- **CT0's two-secret non-vacuity** (review-ct HIGH-3): two states related at the entry label
whose limbs (read through the EL0 view) differ and give different answers. -/
theorem ct0_nonvacuous : ∃ s s' : State,
    SLow (ltbLab 0x80#64 0#64 0x40#64 secK CT0Entry.r0K 0) s s' ∧
    ∃ a0 b0 a0' b0' : BitVec 64,
      (∀ i, i < 32 →
        el0ReadByte? s (0#64 + 8 + BitVec.ofNat 64 i) = some (limbByte a0 0 0 0 i) ∧
        el0ReadByte? s (0x40#64 + 8 + BitVec.ofNat 64 i) = some (limbByte b0 0 0 0 i)) ∧
      (∀ i, i < 32 →
        el0ReadByte? s' (0#64 + 8 + BitVec.ofNat 64 i) = some (limbByte a0' 0 0 0 i) ∧
        el0ReadByte? s' (0x40#64 + 8 + BitVec.ofNat 64 i) = some (limbByte b0' 0 0 0 i)) ∧
      flow a0 0 0 0 b0 0 0 0 ≠ flow a0' 0 0 0 b0' 0 0 0 :=
  ⟨stK true, stK false, slow_stK, 1, 0, 0, 1, limbs_stK true, limbs_stK false, flow_differs⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
