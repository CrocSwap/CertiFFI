/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NPageDefs
public import CertiFFI.Card.Rules.Release.Export.S3RebuildFetchFrame

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
set_option autoImplicit false
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.CardCore
open CertiFFI.Card.Rules.Release.Export.S3Rebuild IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.Forms.Impl
open IsaWitness.Release CertiFFI.Card.Rules.Release.Export.CardProgress
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open IsaWitness.Std.Cycle.InstrFrame
open Sail ArmFull ArmFull.Functions
open CertiFFI.Card.Rules.Release.Export.S3RebuildMem IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.S3RebuildFromFrame CertiFFI.Card.Rules.Release.Export.CodeFetchView

def descOk (v : BitVec 64) : Bool :=
  (cfgAt launch v).any fun c =>
    decide (c.oaBits < 56) &&
    (translate c byte fetchAccess v).reads.all (fun a => decide (a+8 ≤ 0x4000))

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
