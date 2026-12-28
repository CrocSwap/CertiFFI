/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImage
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.PieDefs
public import CertiFFI.Card.Rules.Release.Export.KitPie
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs
/-!
# `Release.TwoRun.CalleeSummary.Pie`: base-parametric callee contracts (Doug D2440)

For position-independent code, a callee summary is a family `S : BitVec 64 → Summary` over the load base,
and its contract is `PieHolds S hi`: `Holds (S b)` for EVERY 4 KiB-aligned base `b` that keeps
the image (highest link address `hi`) in the EL0 low half. Composition consumes it at the
actual load base (`PieHolds.at`); the link-address form is the `b := 0` instance
(`PieHolds.link`).
Code images at a base (for `Step.CodeImg`): `codeB_toNat` / `codeB_low` give the address
arithmetic and the low-half bound of `b + e + i` from `LowImage b hi` and `e + len ≤ hi`;
`codeB_assoc` re-associates `b + e + i` to `atB b (e + i)`, so link PCs carry over;
`CodeImg.codeAtB` gives `CodeAtPC` at the PC `atB b (e + k)`.
-/
open IsaWitness.Release.Export.KitPie (Aligned atB)
@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Pie
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.KitPie
open CertiFFI.Card.Rules.Release.Export.CalleeSummary
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.CodeFetchView
set_option autoImplicit false
set_option linter.unusedSectionVars false

section Hold
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
  (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)

/-- The contract at the actual load base. -/
theorem PieHolds.at {S : BitVec 64 → Summary} {hi : Nat} (h : PieHolds I hI real inv S hi)
    {b : BitVec 64} (ha : Aligned b) (hl : LowImage b hi) : Holds I hI real inv (S b) :=
  h b ha hl

/-- The link-address form is the `b := 0` instance. -/
theorem PieHolds.link {S : BitVec 64 → Summary} {hi : Nat} (h : PieHolds I hI real inv S hi)
    (hh : hi ≤ 2 ^ 55) : Holds I hI real inv (S 0) :=
  h 0 (by unfold Aligned; decide) (by unfold LowImage; simpa using hh)
end Hold

/-- The address of code byte `i` of an image at link address `e`, base `b`. -/
theorem codeB_toNat {b e : BitVec 64} {hi len : Nat} (hl : LowImage b hi)
    (he : e.toNat + len ≤ hi) {i : Nat} (hi' : i < len) :
    (atB b e + BitVec.ofNat 64 i).toNat = b.toNat + e.toNat + i :=
  atB_ofNat_toNat hl (by omega)

/-- Every byte of the image at base `b` is a low EL0 VA. -/
theorem codeB_low {b e : BitVec 64} {hi len : Nat} (hl : LowImage b hi)
    (he : e.toNat + len ≤ hi) {i : Nat} (hi' : i < len) :
    (atB b e + BitVec.ofNat 64 i).toNat < 2 ^ 55 := by
  rw [codeB_toNat hl he hi']
  unfold LowImage at hl
  omega

/-- Link PCs carry over: `b + e + i = atB b (e + i)`. -/
theorem codeB_assoc (b e : BitVec 64) (i : Nat) :
    atB b e + BitVec.ofNat 64 i = atB b (e + BitVec.ofNat 64 i) := by
  simp only [atB, BitVec.add_assoc]

/-- `CodeAtPC` for the word at link PC `e + k` of an image at base `b`. -/
theorem CodeImg.codeAtB {u : State} {b e : BitVec 64} {len : Nat} {img : Nat → BitVec 8}
    (h : Step.CodeImg u (atB b e) len img) {k : Nat} (hk : k + 3 < len) :
    IsaWitness.Release.Export.CodeFetchView.CodeAtPC u (atB b (e + BitVec.ofNat 64 k)) (img k) (img (k + 1)) (img (k + 2))
      (img (k + 3)) := by
  rw [← codeB_assoc]
  exact Step.CodeImg.codeAt h hk

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Pie
