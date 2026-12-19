/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.LeafUpdateViewDefs
public import IsaWitness.Cycle.Export.S3CallSub
public import CertiFFI.Card.Rules.Release.Export.SvebCycleTaken
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep
public import CertiFFI.Card.Rules.Release.Export.SvebReachFrame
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
@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open IsaWitness.Release.Export.CodeFetchView (CodeAtPC)
namespace CertiFFI.Card.Rules.Release.TwoRun.LeafUpdateView
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]

omit hMF hAS hPW hSP in
theorem upd_none (s : State) (c : Cfg) (alt : Alt) (hu : alt.update = none) : upd s c alt = s := by
  cases s; simp [upd, applyUpdate, hu]

/-- The leaf update is a one-step `TakenInv`. -/
theorem takenInv_leafUpdate {s : State} {va : BitVec 64} {c : Cfg} {acc : Access} {alt : Alt}
    (hc : cfgAt s va = some c) (halt : alt ∈ (translate c (memOf s) acc va).alts) :
    TakenInv s (upd s c alt) := by
  cases hu : alt.update with
  | none => rw [upd_none s c alt hu]; exact CertiFFI.Card.Rules.Release.Export.S3RebuildMem.takenInv_refl s
  | some u =>
    exact takenInv_update_at' (CertiFFI.Card.Rules.Release.Export.S3RebuildMem.takenInv_refl s) hc halt
      hu rfl (by simp [hu])

omit hMF hAS hPW hSP in
theorem cfgAt_leafUpdate (s : State) (c : Cfg) (alt : Alt) :
    ∀ x, cfgAt (upd s c alt) x = cfgAt s x :=
  IsaWitness.Release.TwoRun.cfgAt_sameRegs rfl

theorem readDescDisjoint_leafUpdate {s : State} {va : BitVec 64} {c : Cfg} {acc : Access}
    {alt : Alt} (hc : cfgAt s va = some c) (halt : alt ∈ (translate c (memOf s) acc va).alts)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s) :
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (upd s c alt) :=
  CertiFFI.Card.Rules.Release.Export.SvebViewKeep.readDesc_of_taken (takenInv_leafUpdate hc halt)
    (cfgAt_leafUpdate s c alt) sep

theorem fetchPA_leafUpdate {s : State} {va : BitVec 64} {c : Cfg} {acc : Access} {alt : Alt}
    (hc : cfgAt s va = some c) (halt : alt ∈ (translate c (memOf s) acc va).alts)
    {x : BitVec 64} (h : (el0FetchPA? s x).isSome) : (el0FetchPA? (upd s c alt) x).isSome :=
  CertiFFI.Card.Rules.Release.Export.SvebCycleTaken.fetchPA_of_taken (takenInv_leafUpdate hc halt)
    (cfgAt_leafUpdate s c alt) h

theorem normalLeaf_leafUpdate {s : State} {va : BitVec 64} {c : Cfg} {acc : Access} {alt : Alt}
    (hc : cfgAt s va = some c) (halt : alt ∈ (translate c (memOf s) acc va).alts)
    {x : BitVec 64} (h : NormalLeaf s x) : NormalLeaf (upd s c alt) x :=
  CertiFFI.Card.Rules.Release.Export.SvebLeafFlags.normalLeaf_of_taken (takenInv_leafUpdate hc halt)
    (cfgAt_leafUpdate s c alt) h

omit hAS hSP in
/-- Under `ReadDescDisjoint s`, every EL0 read PA and byte is kept by the leaf update. -/
theorem el0Read_leafUpdate [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    {s : State} {va : BitVec 64} {c : Cfg} {acc : Access} {alt : Alt}
    (hc : cfgAt s va = some c) (halt : alt ∈ (translate c (memOf s) acc va).alts)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s) (x : BitVec 64) :
    el0ReadPA? (upd s c alt) x = el0ReadPA? s x ∧
      el0ReadByte? (upd s c alt) x = el0ReadByte? s x := by
  cases hu : alt.update with
  | none => rw [upd_none s c alt hu]; exact ⟨rfl, rfl⟩
  | some u =>
    have rd := (IsaWitness.Export.C3.walkUpdateIsFlags c (memOf s) _ _ alt u halt hu).2.1
    exact IsaWitness.Export.C3.walkUpdatePreservesEl0Read s (upd s c alt) va x acc c alt u hc
      halt hu rfl (by simp [hu]) (fun pa hp => sep x va c pa hc hp u.addr
        (IsaWitness.Cycle.Proof.User.Translation.reads_subset_data _ _ _ _ rd))

theorem codeAtPC_leafUpdate [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    {s : State} {va : BitVec 64} {c : Cfg} {acc : Access} {alt : Alt}
    (hc : cfgAt s va = some c) (halt : alt ∈ (translate c (memOf s) acc va).alts)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s) {pc : BitVec 64}
    {b0 b1 b2 b3 : BitVec 8} (h : CodeAtPC s pc b0 b1 b2 b3) :
    CodeAtPC (upd s c alt) pc b0 b1 b2 b3 := by
  obtain ⟨r0, r1, r2, r3, f0, f1, f2, f3⟩ := h
  simp only [CodeAtPC, (el0Read_leafUpdate hc halt sep _).2]
  exact ⟨r0, r1, r2, r3, fetchPA_leafUpdate hc halt f0, fetchPA_leafUpdate hc halt f1,
    fetchPA_leafUpdate hc halt f2, fetchPA_leafUpdate hc halt f3⟩

omit hMF hAS hPW hSP in
/-- `StepReady` (with its `Debug.Off`) is kept: the registers are unchanged. -/
theorem stepReady_leafUpdate [IsaWitness.ModelIface.Step.StepFacts] (s : State) (c : Cfg)
    (alt : Alt) (h : UserView.StepReady s) :
    UserView.StepReady (upd s c alt) :=
  IsaWitness.Std.UserView.CycleReads.stepReady_same_regs (s := s) (t := upd s c alt) rfl h

end CertiFFI.Card.Rules.Release.TwoRun.LeafUpdateView
