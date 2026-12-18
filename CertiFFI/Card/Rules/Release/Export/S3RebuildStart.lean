/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Interface.InstructionBytes
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
/-!
# S3Rebuild: the first cycle's `Start` (M1a OPEN (e), Doug D1746)

`start_of_entry` builds `Start` at the card's entry state from the L1 premise groups by supplier
(`ChipPremises`, `OsMaintainedPremises`, the run-state bits `EntryRun`), `CfgScope`,
`ModelEmulatorOff`, `userP` and the first word's `NextWordFacts`. It is the assembly half of
`s3Rebuild`. With it the card's chain is `start_of_entry`, then `s3RebuildFull` per cycle.
-/
@[expose] public noncomputable section
open CertiFFI.Card.Execution.Assumptions
open CertiFFI.Card.Execution.Assumptions.RunPremises
open CertiFFI.Card.Execution.Memory.Translation.Scope357
open CertiFFI.Card.Rules.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.S3Rebuild.NextWordFacts
open CertiFFI.Card.Rules.Release.Export.WordRunOfCode
open CertiFFI.Card.Rules.Release.Instruction.Translation.Scope357
namespace CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open IsaWitness.Std.Release CertiFFI.Card.Rules.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
set_option autoImplicit false

/-- The run-state premises at a cycle start other than the fetch and word fields. -/
structure EntryRun (u : State) : Prop where
  el0 : u.regs.PSTATE.EL = 0#2
  aarch64 : u.regs.PSTATE.nRW = 0#1
  seeClean : Register.SEE.get u.regs < 0
  noTx : featureAt u.regs .FEAT_TME = false ∨ u.regs.TSTATE.depth = 0
  hnoReset : BttNotReset u.regs
  hnoIllegal : u.regs.PSTATE.IL = 0#1

/-- `RunPremises` gives `EntryRun` (a field projection: the entry premises are a subset of L1's). -/
theorem runPremises_entry {u : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (h : RunPremises u c acc) : EntryRun u :=
  ⟨h.el0, h.aarch64, h.seeClean, h.noTx, h.hnoReset, h.hnoIllegal⟩

/-- **M1a OPEN (e).** The first cycle's `Start` from the card's entry premises.

Supply of `Start`'s fields: `H` is `l1CycleStart357S_toS3HypFullG` of the existing L1 groups
(`chip`, `os`, the R4 word premises, `RunPremises` = `run` + R4's `hacc`/`tr`/`noResidual`);
`hK : CycleReadyKept` is `⟨H.ready, hcs, hemu⟩` (so from `chip`/`os` via `H`, plus `CfgScope`
and `ModelEmulatorOff`); `hRS`/`hRT` from `word_of_startG`; `hWR`/`hfetch` from `NextWordFacts`.
For the card: `chip`, `os`, `run`, `hcs`, `hemu`, `hP` are its entry premises (the kernel's ERET
into user code; D1629 supplier ledger) and stay on its OPEN list unless discharged there;
`N`/`hls`/`hcanon` are per-word facts the card proves. -/
theorem start_of_entry {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {b0 b1 b2 b3 : BitVec 8}
    (chip : ChipPremises (seeReset s)) (os : OsMaintainedPremises (seeReset s))
    (run : EntryRun (seeReset s)) (hcs : CfgScope (seeReset s))
    (hemu : ModelEmulatorOff (seeReset s)) (hP : userP (seeReset s))
    (N : NextWordFacts inv (seeReset s) b0 b1 b2 b3)
    (hls : featureAt (seeReset s).regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none)
    (hcanon : ∀ (f : Form) (w : FormWitness f), inv f = some w →
      IsaWitness.Release.Export.FormInventory.fullInventory f = some w) :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      Start real inv s c acc (codeWord b0 b1 b2 b3) sF := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Export.S3Fetch.facts
  obtain ⟨c, acc, hacc, hIn, hoa⟩ := N.hcfg
  have hpa := CertiFFI.Card.Rules.Release.Export.WordRunOfCode.hpa_of_oa (u := seeReset s) hoa
  obtain ⟨hW, -, tr, res⟩ := CertiFFI.Card.Rules.Release.Export.WordRunOfCode.wordRun_of_code
    (canon := IsaWitness.Release.Export.FormInventory.fullInventory) hacc hIn os.memCfg N.hal hpa
    N.hcode N.hcls N.hldxp N.himp N.hesb N.h357 hls hcanon
  obtain ⟨-, -, hrd⟩ := CertiFFI.Card.Rules.Release.Export.WordRunOfCode.fetchRun_of_code hacc hIn
    os.memCfg N.hal hpa N.hcode
  have start : L1CycleStartPremises357S IsaWitness.Release.Export.FormInventory.fullInventory inv
      (seeReset s) c acc :=
    ⟨chip, os, hW, ⟨run.el0, run.aarch64, run.seeClean, run.noTx, hacc, tr, res, run.hnoReset,
      run.hnoIllegal⟩⟩
  have H := CertiFFI.Card.Execution.Proof.l1CycleStart357S_toS3HypFullG start
  have hword := word_of_startG start
  have hWR : WitnessedRetry inv (seeReset s) c acc := by
    intro alt halt pa a g p hok f0 f h0 hab
    rw [hrd alt halt pa a g p hok] at h0 hab
    exact N.hretry f0 f h0 hab
  have scope0 : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset s) :=
    ⟨run.el0, run.aarch64, run.hnoIllegal, N.hal, os.debugOff.mdscr.1, ⟨acc, c, hacc, hIn⟩⟩
  obtain ⟨sF, hrun⟩ := IsaWitness.ModelIface.Arch.S3Fetch.Facts.s4_fetchInstr_mapped
    (seeReset s) scope0 _ (fetchWord_of_code N.hcode)
  exact ⟨c, acc, sF, H, hcs, hWR,
    CertiFFI.Card.Execution.Memory.Translation.Scope357.runScope_of_word357S real inv _ H.invCanon hword,
    CertiFFI.Card.Rules.Release.Instruction.Translation.Scope357.retryScope_of_word357S real inv _ H.invCanon hword,
    hrun, ⟨H.ready, hcs, hemu⟩, hP⟩

end CertiFFI.Card.Rules.Release.Export.S3RebuildStart
