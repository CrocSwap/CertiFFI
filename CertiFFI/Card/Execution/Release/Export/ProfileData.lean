/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.ProfileDataDefs
public import CertiFFI.Card.Execution.Release.Export.ProfileKit

@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
namespace CertiFFI.Card.Execution.Release.Export.Profile
set_option autoImplicit false

theorem profileCons {f : Form} (d : FormData f) {fs : List Form}
    (eq : fullInstance.data f = some d) (h : ProfileData d) (rest : CheckedProfile fullInventory
        fs) :
    CheckedProfile fullInventory (f :: fs) := by
  refine CheckedProfile.cons (fun w hw => ?_) rest
  have can : fullInventory f = some (fullInstance.valid f d eq).toWitness := by
    unfold fullInventory IsaWitness.Forms.Api.Instance.inventory
    split
    · rename_i d' hd
      cases Option.some.inj (hd.symm.trans eq)
      rfl
    · rename_i hd
      rw [eq] at hd
      cases hd
  obtain rfl := Option.some.inj (can.symm.trans hw)
  exact h

end CertiFFI.Card.Execution.Release.Export.Profile
