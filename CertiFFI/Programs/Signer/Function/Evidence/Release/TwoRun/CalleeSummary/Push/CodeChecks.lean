/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.Next
public import CertiFFI.Card.Bridge.Release.Export.FormInventory

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
set_option autoImplicit false

/-- The per-word check: classified into the full inventory with every SEE re-decode there. -/
noncomputable def clsOk (w : BitVec 32) : Bool :=
  match classifyForm w with
  | some f => (IsaWitness.Release.Export.FormInventory.fullInventory f).isSome &&
      (classifyFormAbove f.seeIndex w).all
        (fun g => (IsaWitness.Release.Export.FormInventory.fullInventory g).isSome)
  | none => false

/-- The remaining per-word checks. -/
noncomputable def miscOk (w : BitVec 32) : Bool :=
  !LdxpOverlap128Word w && !ImpDefSysWord w && !EsbWord w && !SysTagZeroWord w &&
    !(w &&& 0xfff00000#32 == 0xd5300000#32) && !(w &&& 0xfff00000#32 == 0xd5100000#32) &&
    ls64Forms.all (fun g => !matchesForm g w)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
