/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeTable
public import CertiFFI.Card.Walk.Control
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeFlags
public import CertiFFI.Card.Walk.MemoryDecode
public import CertiFFI.Card.Walk.Decode
public import CertiFFI.Card.Walk.Thread
public import CertiFFI.Card.Walk.Terminal
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeSetup

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open SvebM1b KitL1 S3RebuildCfg CycleKeepsUserSplitPL
namespace FreeSite
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
variable {r : LaunchRecord} {P : VA → Prop} {e : FreeObj.Ent} {k : LinuxK} {s : State}

theorem finish (x : XF r P e k s) (front : (freeTable e).Block s 0 29) :
    ∃ t, (freeTable e).Returned s t ∧ (freeTable e).Row 30 t := by
  have ck : ChecksFor (rebuildAvoid ++ fpLocs) (FreeObj.words 29) :=
    ⟨by decide +kernel, by decide +kernel⟩
  refine Table.returnLR x.valid rfl x.site front x.start ?_ ?_ ?_ ?_
    (ck.indirect (w := FreeObj.words 29) rfl) (x30At29 e) rfl
    (gpSame (e := e) (i := 29) (fun _ => rfl)) rfl rfl ?_
  · dsimp only [freeTable]; decide +kernel
  · dsimp only [freeTable]; decide +kernel
  · dsimp only [freeTable]; decide +kernel
  · dsimp only [freeTable]; decide +kernel
  · intro t
    exact FreeObj.Conds.off (k := 30) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end FreeSite
end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
