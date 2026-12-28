/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunLeafUpdateView
public import IsaWitness.Release.Export.TwoRunLeafUpdateViewDefs
public import IsaWitness.Cycle.Export.S3CallSub
public import IsaWitness.Release.Export.SvebCycleTaken
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep
public import IsaWitness.Release.Export.SvebReachFrame
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CoreFrame
public import IsaWitness.ModelIface.Step.Export.RetWriteKeep
/-!
# `Release.TwoRun.LeafUpdateView`: EL0 views kept by one walk's leaf update

A translation alternative's leaf update (`applyUpdate c.ee s.mem alt.update`, the hardware AF /
dirty-flag write of a walk at `s`) as a one-step `TakenInv`, and the EL0 views it keeps:
* `takenInv_leafUpdate`, `cfgAt_leafUpdate`: the update is a `TakenInv` step with the same
  registers, so every `cfgAt` is kept.
* `el0Read_leafUpdate`: under `ReadDescDisjoint s` (no EL0-readable PA is a descriptor byte) every
  EL0 read PA and byte is kept (`C3.walkUpdatePreservesEl0Read`).
* `fetchPA_leafUpdate`, `normalLeaf_leafUpdate`, `readDescDisjoint_leafUpdate`: fetchability,
  Normal leaves and `ReadDescDisjoint` itself are kept (`SvebCycleTaken`, `SvebLeafFlags`,
  `L3A.read_map_taken`).
* `codeAtPC_leafUpdate`: hence `CodeAtPC`.
* `stepReady_leafUpdate`: `StepReady` (so `Debug.Off`) is kept, the registers being unchanged.
For in-step invariant obligations of the form `hYup` (`CycleDecLdpX`). Not a CT0 claim.
-/
open IsaWitness.Release.TwoRun.LeafUpdateView (cfgAt_leafUpdate takenInv_leafUpdate upd)
@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open IsaWitness.Release.Export.CodeFetchView (CodeAtPC)
namespace CertiFFI.Card.Rules.Release.TwoRun.LeafUpdateView
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]

theorem readDescDisjoint_leafUpdate {s : State} {va : BitVec 64} {c : Cfg} {acc : Access}
    {alt : Alt} (hc : cfgAt s va = some c) (halt : alt ∈ (translate c (memOf s) acc va).alts)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s) :
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (upd s c alt) :=
  CertiFFI.Card.Rules.Release.Export.SvebViewKeep.readDesc_of_taken (takenInv_leafUpdate hc halt)
    (cfgAt_leafUpdate s c alt) sep

end CertiFFI.Card.Rules.Release.TwoRun.LeafUpdateView
