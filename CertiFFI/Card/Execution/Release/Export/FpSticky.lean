/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpSticky
public import IsaWitness.Release.Export.FpStickyDefs
public import CertiFFI.Card.Execution.Release.Export.AccessDecode
public import IsaWitness.ModelIface.Core.Export.UserUpdate
public import IsaWitness.Release.Export.UserFpOnlyBind

/-! # User L2 (M9) Sticky FPSR writes and FP-only execution prefixes. -/

open IsaWitness.Release.Export.Access (AccessExit FpStop)
@[expose] public noncomputable section
open IsaWitness.Release.Export.UserAccess
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects

namespace CertiFFI.Card.Execution.Release.Export.Access
set_option autoImplicit false

theorem AccessExit.of_fpStop {W : Footprint} {x : State} {p : Prog} (hp : FpStop p) :
    AccessExit W x p := by
  intro G _ s _ hi t
  constructor
  · intro e hr bad
    obtain ⟨rfl, _⟩ := hp hi.1.1.1 hr
    contradiction
  · intro hr _
    obtain ⟨_, ready, ec, eq⟩ := hp hi.1.1.1 hr
    exact ⟨ready, Or.inr ⟨ec, eq⟩⟩

end CertiFFI.Card.Execution.Release.Export.Access
