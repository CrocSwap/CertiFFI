/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunBlPair
public import CertiFFI.Card.Rules.Release.TwoRun.RetBrbeF
public import IsaWitness.Release.Export.KitBranchStep

/-! Branch-with-link pairing with guarded control stack and branch recording absent. -/
@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.BlPair
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.RetBrbeF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Step.TwoRun.ProfileOff
open IsaWitness.Std.UserView.SpeQuery (speReads)
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormsStep.BranchGcs
open Impl.Forms.Branch
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

local notation "R" => (Loc.field RField._PC :: Impl.Forms.Branch.branchReads)

variable {er : Event → Event} [A : Facts]

variable [ra : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.ModelFacts.ForArch]

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
variable {real : Type} [SailReal real]

end CertiFFI.Card.Rules.Release.TwoRun.BlPair
