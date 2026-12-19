/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NFrameDefs
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunchMemDefs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
set_option autoImplicit false
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.S3Rebuild IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open IsaWitness.Std.Cycle.InstrFrame

structure Page (s : State) : Prop where
  same : s.mem = launch.mem
  cfg : ∀ v, cfgAt s v = cfgAt launch v

def mapped (v : BitVec 64) (a : Nat) : Bool :=
  (cfgAt launch v).any fun c =>
    match okResult (translate c byte fetchAccess v) with
    | some (b,none) => b == a
    | _ => false

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
