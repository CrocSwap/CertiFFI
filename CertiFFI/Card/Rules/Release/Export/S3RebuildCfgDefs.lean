/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserDefs
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLDefs
public import IsaWitness.Cycle.Export.InstructionData.Proof.InstrFrame.CfgLocs
public import IsaWitness.Release.Export.FormInventory

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser

open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL

namespace CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL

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

/-- The `S3HypG` configuration fields that `rLocs` determines (with `CPTR_EL3` for `esm`). -/
structure CfgCarry (s : State) : Prop where
  syncCfg : CycleSynchronousEntryConfig s.regs
  intCfg : CycleInterruptEntryConfig s.regs
  nonSecure : NonSecureCycle s.regs
  gcsEnRes0 : featureAt s.regs .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get s.regs) = 0#1
  ls64Dep : featureAt s.regs .FEAT_LS64_V = true ∨ featureAt s.regs .FEAT_LS64_ACCDATA = true →
    featureAt s.regs .FEAT_LS64 = true
  noMteStoreOnly : featureAt s.regs .FEAT_MTE_STORE_ONLY = false
  mte4PAuth2 : featureAt s.regs .FEAT_MTE4 = true → featureAt s.regs .FEAT_PAuth2 = true
  pien : featureAt s.regs .FEAT_S1PIE = false → featureAt s.regs .FEAT_S1POE = false →
    _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get s.regs) = 0#1
  esm : featureAt s.regs .FEAT_SME = false →
    _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get s.regs) = 0#1
  pmuUserOff : PerfUserAccessOff s
  lse2 : featureAt s.regs .FEAT_LSE2 = true
  noMTE2 : featureAt s.regs .FEAT_MTE2 = false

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
