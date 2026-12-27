/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.S3RebuildCfgDefs
public import IsaWitness.Release.Export.CycleKeepsUserDefs
public import IsaWitness.Release.Export.CycleKeepsUserSplitPLDefs
public import IsaWitness.Cycle.Export.InstructionData.Proof.InstrFrame.CfgLocs
public import IsaWitness.Release.Export.FormInventory

open IsaWitness.Release.Export.CycleKeepsUser (midLocs)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (avoidLocs)
@[expose] public noncomputable section
open IsaWitness.Release.Export.CycleKeepsUser

open IsaWitness.Release.Export.CycleKeepsUserSplitPL

namespace CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open IsaWitness.Release.Export.CycleKeepsUser
open IsaWitness.Release.Export.CycleKeepsUserSplitPL

set_option autoImplicit false

/-- The configuration list of M1a's cycle frame. -/
def rLocs : List Loc := cfgLocs ++ midLocs ++ [.pstate .EL]

/-- The locations the rebuild adds: translation control, `CPTR_EL3`, `PSTATE.SS`, `PSTATE.IL`. -/
def extraLocs : List Loc :=
  ArchFacts.translationControlLocs ++ [.bBitVec_64 .CPTR_EL3, .pstate .SS, .pstate .IL]

/-- The rebuild's cycle frame list. -/
def rebuildLocs : List Loc := rLocs ++ extraLocs

/-- The rebuild's program frame list (the card's `FormAvoidsOkPL` list). -/
def rebuildAvoid : List Loc := avoidLocs ++ extraLocs

section Main
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
end Main

/-- The per-word Bool check: every matching form's declared writes avoid `rebuildAvoid`, except
at `PSTATE.EL` (which the census covers). -/
def writesOkR (w : BitVec 32) : Bool :=
  (allForms.filter (matchesForm · w)).all fun f =>
    match IsaWitness.Release.Export.FormInventory.fullInventory f with
    | none => true
    | some W => W.effects.writes.all fun x =>
        rebuildAvoid.all fun l => l == .pstate .EL || !x.overlaps l

end CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
