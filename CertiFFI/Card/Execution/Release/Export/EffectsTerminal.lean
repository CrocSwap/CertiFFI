/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.EffectsTerminal
public import IsaWitness.Release.Export.FpLowerFacts
public import IsaWitness.Release.Export.UserFpOnlyConversions

/-! # User L2 (M9) Successful scalar FP write continuations. -/

open IsaWitness.Release.Export.Access (FpStop)
@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Release.Export.UserAccess
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects

namespace CertiFFI.Card.Execution.Release.Export.Access
set_option autoImplicit false
open IsaWitness.Forms IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release.Export.Proof.Faults

theorem compare_returns (sample : Option Bool) (flags : BitVec 4) :
    Prog.Returns (Compare.finish sample flags) := by
  intro s
  rw [Compare.finish, run_setRegs_l2]
  cases sample with
  | none => exact ⟨_, rfl⟩
  | some b =>
    change ∃ t, (Impl.Forms.Conditional.sampleProg b).run _ = .ok () t
    rw [Impl.Forms.Conditional.sampleProg, run_test_l2]
    split <;> exact ⟨_, rfl⟩

end CertiFFI.Card.Execution.Release.Export.Access
