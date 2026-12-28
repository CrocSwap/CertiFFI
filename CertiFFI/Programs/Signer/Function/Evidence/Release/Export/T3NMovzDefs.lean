/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
public import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
public import CertiFFI.Card.Rules.Release.Export.KitL1Arm
public import CertiFFI.Card.Rules.Release.Export.D2049.SvebKit24
public import CertiFFI.Card.Rules.Release.Export.WriteReadyView
public import CertiFFI.Card.Rules.Release.Export.KitLoadVal

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
set_option autoImplicit false
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardCore
open CertiFFI.Card.Rules.Release.Export.S3Rebuild IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.SvebM1b IsaWitness.Forms.Impl

def zeroMove (rd : BitVec 5) : Forms.MoveWide.Fields := ⟨1#1,0#2,0#16,rd⟩

abbrev setZero (rd : BitVec 5) :=
  Forms.MoveWide.writeResult .MoveWideOp_Z (zeroMove rd)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
