/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.SveV1.V.Prefix
public import IsaWitness.Cycle.Export.SveV1.V
public import IsaWitness.Cycle.Export.UserReadMap
public import IsaWitness.ModelIface.Arch.Export.C3
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import CertiFFI.Card.Rules.Release.Export.ReadReadyView
public import CertiFFI.Card.Rules.Release.Export.SvebLdpRead
/-!
# The fetch prefix frame for cards (B2, F1)

`reach_regs`: under S3's cycle-start hypotheses, the state a cycle's instruction executes in
(`ReachExec s sF s0`) has the cycle start's GPRs, PC and PSTATE. So a card's per-site facts,
stated at `s0`, reduce to facts at the cycle start: an LDP's address `X[n] + offset` at `s0` is
the one at `s`.

`reach_el0ReadByte`: the executing state's EL0 read view is the cycle start's, when no EL0-readable
byte is a descriptor byte the fetch's walk reads (`ReadDescDisjoint`): the fetch can only set
access/dirty flags in the descriptors it walked (`walkUpdatePreservesEl0Read`).
-/
@[expose] public section
open CertiFFI.Card.Rules.Release.Export.ReadReadyView
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

/-- S3 cycle-start hypotheses give the fetch hypotheses: `InstrFrame.fetchHyp_of_s3` restated field
for field, since C7 bars the proof-module import (ledger: dedupe if C7 relaxes). -/
theorem reachFetchHyp {canon inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypFullG canon inv s c acc) : SveV1.FetchHyp s c acc :=
  ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep, H.hnoReset, H.hnoIllegal, H.syncCfg,
    H.nonSecure, H.hdataBacked⟩

section Frame
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]

/-- **F1.** The executing state's GPRs, PC and PSTATE are the cycle start's. -/
theorem reach_regs {canon inv : InventoryWitnesses} {s sF s0 : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32}
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF s0 drawn w) :
    s0.regs.gpr = s.regs.gpr ∧ s0.regs._PC = s.regs._PC ∧ s0.regs.PSTATE = s.regs.PSTATE := by
  obtain ⟨hP, hPC, hg, -⟩ :=
    IsaWitness.Std.SveV1.prefixView hS4
      (reachFetchHyp H) reach
  exact ⟨hg, hPC, hP⟩

open IsaWitness.Std.Translate in
/-- **F2.** The executing state's EL0 byte reads are the cycle start's. -/
theorem reach_el0ReadByte [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    {canon inv : InventoryWitnesses} {s sF s0 : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32}
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF s0 drawn w)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s) (x : BitVec 64) :
    el0ReadByte? s0 x = el0ReadByte? s x := by
  have FH := reachFetchHyp H
  obtain ⟨-, cfg, alt, ha, hm⟩ := IsaWitness.Std.SveV1.fetchTaken hCL hS4 FH reach
  have scope : InScope s s.regs._PC acc c := by cases H.tr <;> assumption
  let s' : State := { s with mem := s0.mem }
  have hc' : ∀ q, cfgAt s' q = cfgAt s q := fun q =>
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only s s' q rfl
  have step : el0ReadByte? s0 x = el0ReadByte? s' x :=
    IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg (fun q => (cfg q).trans (hc' q).symm) rfl x
  rw [step]
  cases hu : alt.update with
  | none =>
    rw [hu] at hm
    exact IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg hc' hm x
  | some u =>
    rw [hu] at hm
    have rd := (IsaWitness.Export.C3.walkUpdateIsFlags c (memOf s) _ _ alt u ha hu).2.1
    exact (IsaWitness.Export.C3.walkUpdatePreservesEl0Read s s' _ x _ c alt u scope.cfg ha hu rfl
      hm (fun pa hp => sep x _ c pa scope.cfg hp u.addr
        (IsaWitness.Cycle.Proof.User.Translation.reads_subset_data _ _ _ _ rd))).2

end Frame

open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store CertiFFI.Card.Rules.Release.Export.ReadReadyView in
/-- **F3.** A planned read of an EL0-readable range reads the EL0 view: byte `i` of the value is
`el0ReadByte? s (va + i)` (whatever `Cfg` the post names: no plan byte is a leaf-update byte,
`viewPlan_outside`, so the plan's endianness choice never reaches a read byte). -/
theorem plannedRead_view [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    {s t : State} {va : BitVec 64} {n : Nat} {v : BitVec (n * 8)}
    (h : PlannedReadPost s va n v t) (hdis : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s)
    (hr : ∀ i < n, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome)
    (hu : isAligned va n = false → ∀ i < n, UnalignedReadOk s (va + BitVec.ofNat 64 i)) :
    ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (v.extractLsb' (8 * i) 8) := by
  obtain ⟨-, c, plan, hp, hby, -, -⟩ := h
  rw [readPlan_of_view hr hu] at hp
  cases hp
  intro i hi
  rw [hby i hi]
  obtain ⟨ck, pa, u, hck, hri, ho, hmm, hpres⟩ :=
    readAt_of_view (al := isAligned va n) (hr i hi) (fun h => hu h i hi)
  have hpa : el0ReadPA? s (va + BitVec.ofNat 64 i) = some pa := by
    simp [el0ReadPA?, hck, ho]
  have out := viewPlan_outside hdis hr hu hpa
  have own : UserView.OutsideLeafWrite u pa :=
    out (pa, u) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, by rw [hri]; rfl⟩)
  have hget : (viewPlan s va n).getD i (0, none) = (pa, u) := by
    unfold viewPlan
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp [hri]
  have hb : el0ReadByte? s (va + BitVec.ofNat 64 i) = (applyUpdate ck.ee s.mem u).get? pa := by
    simp [el0ReadByte?, hck, ho, hmm, need]
  rw [Std.ExtHashMap.get?_eq_getElem?, applyUpdate_get?_keep ck.ee s.mem u pa own] at hpres hb
  rw [hb]
  unfold IsaWitness.Std.ArchExport.Mem.Store.planByte
  rw [hget, Std.ExtHashMap.getD_eq_getD_getElem?, planUpd_get?_outside _ _ _ _ _ out]
  obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp hpres
  rw [hb']
  rfl

end CertiFFI.Card.Rules.Release.Export.SvebM1b
