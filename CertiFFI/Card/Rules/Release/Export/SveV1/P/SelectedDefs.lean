/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.OutcomeDefs
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.TerminalDefs
public import IsaWitness.Forms.Export.InstructionData.Proof.SveV1.B.Data
public import IsaWitness.ModelIface.Step.Export.InstructionData.Cycle.Internal.CycleNoME
public import IsaWitness.ModelIface.Step.Export.InstructionData.Decode.Outcome.Internal.Outcome

public section
open IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1

open IsaWitness.Std.UserView IsaWitness.Forms.Impl.Forms.Sve
set_option autoImplicit false

structure RegisterRelease (s : State) (idx : Int) (m : SailM Unit) : Prop where
  outcome : RegisterExit (m s)
  terminal : TerminalExit s idx (m s)
  noME : NoME m s
  noSee : Decode.NoSee (m s)
  keeps : KeepsBtt m s

structure SelectedRelease (k : DeltaKey) (floor : Option Int) (w : BitVec 32)
    (s : State) (m : SailM Unit) : Prop extends RegisterRelease s k.desc.see m where
  mask : w &&& k.desc.mask = k.desc.value
  rank : floor.getD (-1) < k.desc.see
  word : WordResult (inventory bytePrograms k) w s

end CertiFFI.Card.Rules.Std.SveV1
