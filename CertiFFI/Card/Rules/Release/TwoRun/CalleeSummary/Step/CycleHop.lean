/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHopDefs
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.StView
/-!
# `Release.TwoRun.CalleeSummary.Step.CycleHop`: what any in-scope user cycle keeps (D2309)

`Hop s e`: `TakenInv s e` (memory changes only on store-target pages and as descriptor-flag steps)
and the translation configuration kept at every VA. `cycle_hops`: every in-scope user cycle from a
rebuild `Start` (with the word's rebuild-avoid check) is two hops, `seeReset s` to the executing
state and on to `seeReset t` (the argument of `S3RebuildMem.next_dataBacked`). The hop lemmas carry
along a hop: `ReadDescDisjoint`, `WriteNoAlias` of any footprint, EL0 fetchability, and the fetch
walk's reads with their backing. No new hypothesis; no form-specific reasoning.
-/
open IsaWitness.Release.Export.S3Rebuild (next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (cfgAt_of_agree rebuildAvoid rebuildLocs_reach tc_sub)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.KitMem (WriteNoAlias)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open ArmFull ArmFull.Functions IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.ModelIface.Model
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.KitMem IsaWitness.Release.Export
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
set_option autoImplicit false

/-- **Every in-scope user cycle is two hops.** -/
theorem cycle_hops {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State} (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (hcyc : UserCycle real inv s t) :
    ∃ sX, Hop (seeReset s) sX ∧ Hop sX (seeReset t) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  have hAg := next_agree B hav hcyc
  obtain ⟨hrun, hout, hnoexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnoexc cls)
  | instr w' sFetch sX sExec sMid d cs hform _ hexec hmid hend _ =>
    obtain ⟨sF', drawn, hreach⟩ := hexec
    have hFH := fetchHyp_of_s3 B.H
    have hW : ExecW sX sMid := by
      rcases hmid with h | ⟨h, hel⟩
      · exact (instrOk_phases B.H B.hcs B.hWR B.hRS hrun hreach hform h).1
      · exact (instrTaken_phases B.H B.hcs B.hWR B.hRS hrun hreach hform h hel).1
    have aX : Agree ArchFacts.translationControlLocs (seeReset s).regs sX.regs :=
      reachExec_agree (fun l hl => rebuildLocs_reach l (tc_sub l hl))
        IsaWitness.Export.S4.s4_fetchInstr hFH hreach
    have hcfg : ∀ va, cfgAt (seeReset t) va = cfgAt sX va := fun va =>
      (cfgAt_of_agree hAg va).trans
        (IsaWitness.Export.C2.cfgAtControlLocal (seeReset s) sX va aX).symm
    obtain ⟨ti, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken IsaWitness.Export.C2.cfgAtControlLocal
      IsaWitness.Export.S4.s4_fetchInstr (IsaWitness.Release.Export.SvebM1b.reachFetchHyp B.H) hreach
    exact ⟨sX, ⟨ti, cfg⟩,
      takenInv_congr' hend.memPreserved hend.tagsPreserved hW.2.2.2.2.2, hcfg⟩

section Hop
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]

theorem Hop.rdd {s e : State} (h : Hop s e)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s) :
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint e :=
  (IsaWitness.Cycle.Proof.User.Translation.read_map_taken h.1 h.2).1 sep

theorem Hop.wna {s e : State} (h : Hop s e) {va : BitVec 64} {n : Nat}
    (hw : WriteNoAlias s va n) : WriteNoAlias e va n :=
  writeNoAlias_taken h.1 h.2 hw

theorem Hop.fetchable {s e : State} (h : Hop s e) {x : BitVec 64}
    (hx : (el0FetchPA? s x).isSome) : (el0FetchPA? e x).isSome :=
  IsaWitness.Release.Export.SvebCycleTaken.fetchPA_of_taken h.1 h.2 hx

/-- The fetch walk of `x` (configuration at `s`) reads the same descriptors after a hop, and each
backed, non-device byte stays backed. -/
theorem Hop.fetchReads {s e : State} (h : Hop s e) {x : BitVec 64} {c : Translate.Cfg}
    (hc : cfgAt s x = some c)
    (hb : ∀ a ∈ (translate c (memOf s) fetchAccess x).reads, ∀ i < 8,
      (s.mem.get? (a + i)).isSome ∧ isMMIO (a + i) = false) :
    ∀ a ∈ (translate c (memOf e) fetchAccess x).reads, ∀ i < 8,
      (e.mem.get? (a + i)).isSome ∧ isMMIO (a + i) = false := by
  intro a ha i hi
  rw [(takenInv_translate' h.1 hc fetchAccess).1] at ha
  exact ⟨takenInv_dom' h.1 _ (hb a ha i hi).1, (hb a ha i hi).2⟩

end Hop

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
