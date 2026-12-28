/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SvebSiteFrameFacts
public import IsaWitness.Release.Export.SvebCycleTaken
public import CertiFFI.Card.Rules.Release.Export.KitMem
/-!
# `Release.TwoRun.CalleeSummary.Step.StView`: from the cycle start to a store's state (D2309)

The kit store lemmas (`storeU_mem`, `stpPre_mem`, ...) state the write's post at the state `st`
the store call starts from (`st.regs = SEE.set see s0.regs`, `st.mem = s0.mem`, `s0` reached from
the cycle start `s`). `st_view` moves what a trace knows at `s` to `st`: the same configuration at
every VA, the same low EL0 byte reads, `ReadDescDisjoint`, `WriteNoAlias` of any footprint, and
every EL0-fetchable VA stays fetchable. The fetch's descriptor-flag update is the only memory
change (`SveV1.fetchTaken`'s `TakenInv`).
-/
open IsaWitness.Release.Export.KitMem (WriteNoAlias)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate CertiFFI.Card.Rules.Release.Export.KitMem IsaWitness.Release.Export
set_option autoImplicit false

theorem readPA_eq_of {a b : State} (hc : ∀ q, cfgAt a q = cfgAt b q) (hm : a.mem = b.mem)
    (q : BitVec 64) : el0ReadPA? a q = el0ReadPA? b q := by
  unfold el0ReadPA?; rw [hc q, IsaWitness.Cycle.Proof.User.Translation.memOf_eq hm]

theorem fetchPA_eq_of {a b : State} (hc : ∀ q, cfgAt a q = cfgAt b q) (hm : a.mem = b.mem)
    (q : BitVec 64) : el0FetchPA? a q = el0FetchPA? b q := by
  unfold el0FetchPA?; rw [hc q, IsaWitness.Cycle.Proof.User.Translation.memOf_eq hm]

/-- **`WriteNoAlias` along a taken step with the configuration kept.** -/
theorem writeNoAlias_taken [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s e : State} (ti : TakenInv s e) (same : ∀ q, cfgAt e q = cfgAt s q)
    {va : BitVec 64} {n : Nat} (h : WriteNoAlias s va n) : WriteNoAlias e va n := by
  obtain ⟨h1, h2, h3⟩ := h
  have rp := fun q {pa} (hp : el0ReadPA? e q = some pa) =>
    IsaWitness.Cycle.Proof.User.Translation.readPA_before ti (same q) hp
  refine ⟨fun x hx j hj pa ha hb => h1 x hx j hj pa (rp _ ha) (rp _ hb),
    fun j hj pa ha y c ac hc d hd => ?_, fun x pa hx hp j hj c ac hc d hd => ?_⟩
  · rw [same] at hc
    rw [IsaWitness.Release.Export.SvebCycleTaken.reads_of_taken ti hc ac] at hd
    exact h2 j hj pa (rp _ ha) y c ac hc d hd
  · rw [same] at hc
    rw [IsaWitness.Release.Export.SvebCycleTaken.reads_of_taken ti hc ac] at hd
    exact h3 x pa hx (rp _ hp) j hj c ac hc d hd

/-- **From the cycle start to the store call's state.** -/
theorem st_view [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    {canon inv : InventoryWitnesses} {s sF s0 st : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32} {see : Int}
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF s0 drawn w)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s)
    (hr : st.regs = Register.SEE.set see s0.regs) (hm : st.mem = s0.mem) :
    (∀ x, cfgAt st x = cfgAt s x) ∧ (∀ x, el0ReadByte? st x = el0ReadByte? s x) ∧
      IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint st ∧
      (∀ va n, WriteNoAlias s va n → WriteNoAlias st va n) ∧
      (∀ x, (el0FetchPA? s x).isSome → (el0FetchPA? st x).isSome) := by
  obtain ⟨ti, cfg, -⟩ :=
    IsaWitness.Std.SveV1.fetchTaken hCL hS4 (IsaWitness.Release.Export.SvebM1b.reachFetchHyp H) reach
  have cst : ∀ x, cfgAt st x = cfgAt s0 x := fun x =>
    (IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
      { s0 with regs := Register.SEE.set see s0.regs } st x hr).trans
      (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt s0 see x)
  have call : ∀ x, cfgAt st x = cfgAt s x := fun x => (cst x).trans (cfg x)
  obtain ⟨rd, dis, -⟩ := IsaWitness.Release.Export.SvebM1b.site_view hCL hS4 H reach sep hr hm
  refine ⟨call, rd, dis, fun va n h => ?_, fun x hx => ?_⟩
  · have e := writeNoAlias_taken ti cfg h
    obtain ⟨e1, e2, e3⟩ := e
    have rpe := readPA_eq_of cst hm
    have me := IsaWitness.Cycle.Proof.User.Translation.memOf_eq hm
    refine ⟨fun x hx j hj pa ha hb => e1 x hx j hj pa (by rw [← rpe]; exact ha)
      (by rw [← rpe]; exact hb), fun j hj pa ha y c' ac hc d hd => ?_,
      fun x pa hx hp j hj c' ac hc d hd => ?_⟩
    · rw [cst] at hc; rw [me] at hd
      exact e2 j hj pa (by rw [← rpe]; exact ha) y c' ac hc d hd
    · rw [cst] at hc; rw [me] at hd
      exact e3 x pa hx (by rw [← rpe]; exact hp) j hj c' ac hc d hd
  · rw [fetchPA_eq_of cst hm]
    exact IsaWitness.Release.Export.SvebCycleTaken.fetchPA_of_taken ti cfg hx

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
