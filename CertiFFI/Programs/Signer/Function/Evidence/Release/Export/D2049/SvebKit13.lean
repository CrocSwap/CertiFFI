/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundles
public import CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart
public import CertiFFI.Card.Tests.State.S3RebuildStartW11
/-!
# `Release.Export.D2049.SvebKit13`: D2049 joint witnesses, S3Rebuild card-interface rows (A)

phasec card-interface exports of `S3Rebuild`, `S3RebuildStart` and `S3RebuildMem` (boss
2026-12-17 12:43Z): the `Start` bundle at `W11.st` (`start_of_entry_W11`, at the WITNESS-ONLY
carrier `D2049.RatCarrier` where the type binds `real` existentially), the rebuild steps at W11
(`S3HypFullGBundles.w11Bundle`: start, rebuild obligation, user cycle), `EntryRun` and
`NextWordFacts` at lessThanBit's CT0 entry (`D2049.LineCertS3.run_s0`, `next0`), W11's run
premises and L1 start premises (`W11.fetch`), `bigEndPre` at `W11.st` (decided). Statements are
the generated joint types.
-/
@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit13
open CertiFFI.Card.Tests.State
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open CertiFFI.Card.Tests.State.W11 CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-- D2049 joint witness of: S3Rebuild.Start.H, S3Rebuild.Start.hcs, S3Rebuild.Start.hWR,
S3Rebuild.Start.hRS, S3Rebuild.Start.hRT, S3Rebuild.Start.hfetch, S3Rebuild.Start.hK,
S3Rebuild.Start.hP. -/
theorem w_start :
    Exists fun {real : Type} => Exists fun [Sail.SailReal real] => Exists fun {inv :
    IsaWitness.Std.Cycle.InventoryWitnesses} => Exists fun {s : IsaWitness.Std.State} =>
    Exists fun {c : IsaWitness.Std.Translate.Cfg} => Exists fun {acc :
    ArmFull.AccessDescriptor} => Exists fun {w : BitVec 32} => Exists fun {sF :
    IsaWitness.Std.State} => CertiFFI.Card.Rules.Release.Export.S3Rebuild.Start real inv s c acc w
    sF := by
  letI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratReal
  haveI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨c, acc, sF, B⟩ := start_of_entry_W11 Rat
  exact ⟨Rat, inferInstance, _, _, c, acc, _, sF, B⟩

/-- D2049 joint witness of: S3Rebuild.Start.mk._flat_ctor. -/
theorem w_start_mk :
    Exists fun {real : Type} => Exists fun [Sail.SailReal real] => Exists fun {inv :
    IsaWitness.Std.Cycle.InventoryWitnesses} => Exists fun {s : IsaWitness.Std.State} =>
    Exists fun {c : IsaWitness.Std.Translate.Cfg} => Exists fun {acc :
    ArmFull.AccessDescriptor} => Exists fun {w : BitVec 32} => Exists fun {sF :
    IsaWitness.Std.State} => And (IsaWitness.Std.Cycle.Proof.S3HypFullG
    IsaWitness.Release.Export.FormInventory.fullInventory inv (IsaWitness.Std.Cycle.seeReset s)
    c acc) (And (IsaWitness.Std.Cycle.Proof.CfgScope (IsaWitness.Std.Cycle.seeReset s))
    (And (IsaWitness.Std.Cycle.Proof.WitnessedRetry inv (IsaWitness.Std.Cycle.seeReset s)
    c acc) (And (IsaWitness.Std.Cycle.Proof.S3RunScope real
    (@IsaWitness.Std.Cycle.Proof.LandScopeQ357S) inv (IsaWitness.Std.Cycle.seeReset s))
    (And (IsaWitness.Std.Cycle.S3RetryScope real
    (@IsaWitness.Std.Cycle.Proof.LandScopeQ357S) inv (IsaWitness.Std.Cycle.seeReset s))
    (And (Eq (ArmFull.Functions.__FetchInstr (IsaWitness.Std.Cycle.seeReset s).regs._PC
    (IsaWitness.Std.Cycle.seeReset s)) (EStateM.Result.ok (ArmFull.__InstrEnc.__A64, w)
    sF)) (And (IsaWitness.Std.Cycle.CycleReadyKept (IsaWitness.Std.Cycle.seeReset s))
    (CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk.userP (IsaWitness.Std.Cycle.seeReset
    s)))))))) := by
  letI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratReal
  haveI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨c, acc, sF, B⟩ := start_of_entry_W11 Rat
  exact ⟨Rat, inferInstance, _, _, c, acc, _, sF, B.H, B.hcs, B.hWR, B.hRS, B.hRT, B.hfetch,
    B.hK, B.hP⟩

/-- D2049 joint witness of: S3Rebuild.next_agree, S3Rebuild.next_cfgCarry, S3Rebuild.next_kept,
S3Rebuild.next_noStep, S3Rebuild.next_noIllegal, S3Rebuild.next_mem,
S3RebuildMem.next_dataBacked. -/
theorem w_next :
    ∀ {real : Type} [Sail.SailReal real] [Sail.SailReal.Laws real], Exists fun {inv :
    IsaWitness.Std.Cycle.InventoryWitnesses} => Exists fun {s : IsaWitness.Std.State} =>
    Exists fun {t : IsaWitness.Std.State} => Exists fun {c : IsaWitness.Std.Translate.Cfg}
    => Exists fun {acc : ArmFull.AccessDescriptor} => Exists fun {w : BitVec 32} => Exists
    fun {sF : IsaWitness.Std.State} => And (CertiFFI.Card.Rules.Release.Export.S3Rebuild.Start real
    inv s c acc w sF) (And (IsaWitness.Std.Cycle.FormAvoidsOkPL
    (@CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT.scallPT)
    CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL.userPcall inv
    CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid w) (IsaWitness.Std.Cycle.UserCycle
    real inv s t)) := by
  intro real _ _
  obtain ⟨c, acc, sF, t, sF', sX, drawn, B, hav, hcyc, -, -⟩ :=
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundles.w11Bundle real
  exact ⟨_, _, t, c, acc, _, sF, B, hav, hcyc⟩

/-- D2049 joint witness of: S3Rebuild.next_noReset. -/
theorem w_next_noReset :
    ∀ {real : Type} [Sail.SailReal real] [Sail.SailReal.Laws real], Exists fun {inv :
    IsaWitness.Std.Cycle.InventoryWitnesses} => Exists fun {s : IsaWitness.Std.State} =>
    Exists fun {t : IsaWitness.Std.State} => Exists fun {c : IsaWitness.Std.Translate.Cfg}
    => Exists fun {acc : ArmFull.AccessDescriptor} => Exists fun {w : BitVec 32} => Exists
    fun {sF : IsaWitness.Std.State} => And (CertiFFI.Card.Rules.Release.Export.S3Rebuild.Start real
    inv s c acc w sF) (IsaWitness.Std.Cycle.UserCycle real inv s t) := by
  intro real _ _
  obtain ⟨c, acc, sF, t, sF', sX, drawn, B, hav, hcyc, -, -⟩ :=
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundles.w11Bundle real
  exact ⟨_, _, t, c, acc, _, sF, B, hcyc⟩

/-- D2049 joint witness of: S3RebuildStart.EntryRun.aarch64, S3RebuildStart.EntryRun.hnoReset,
S3RebuildStart.EntryRun.noTx, S3RebuildStart.EntryRun.el0, S3RebuildStart.EntryRun.seeClean,
S3RebuildStart.EntryRun.hnoIllegal. -/
theorem w_entryRun :
    Exists fun {u : IsaWitness.Std.State} =>
    CertiFFI.Card.Rules.Release.Export.S3RebuildStart.EntryRun u := by
  exact ⟨_, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3.run_s0⟩

/-- D2049 joint witness of: S3RebuildStart.EntryRun.mk._flat_ctor. -/
theorem w_entryRun_mk :
    Exists fun {u : IsaWitness.Std.State} => And (Eq u.regs.PSTATE.EL (BitVec.ofNat 2 0))
    (And (Eq u.regs.PSTATE.nRW (BitVec.ofNat 1 0)) (And (Int.instLTInt.lt
    (ArmFull.Register.SEE.get u.regs) 0) (And (Or (Eq (IsaWitness.Std.featureAt u.regs
    ArmFull.Feature.FEAT_TME) Bool.false) (Eq u.regs.TSTATE.depth 0)) (And
    (IsaWitness.Std.UserView.BttNotReset u.regs) (Eq u.regs.PSTATE.IL (BitVec.ofNat 1
    0)))))) := by
  have R := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3.run_s0
  exact ⟨_, R.el0, R.aarch64, R.seeClean, R.noTx, R.hnoReset, R.hnoIllegal⟩

/-- D2049 joint witness of: S3Rebuild.NextWordFacts.h357, S3Rebuild.NextWordFacts.hcfg,
S3Rebuild.NextWordFacts.himp, S3Rebuild.NextWordFacts.hcode, S3Rebuild.NextWordFacts.hldxp,
S3Rebuild.NextWordFacts.hesb, S3Rebuild.NextWordFacts.hal, S3Rebuild.NextWordFacts.hcls. -/
theorem w_nextWordFacts :
    Exists fun {inv : IsaWitness.Std.Cycle.InventoryWitnesses} => Exists fun {u :
    IsaWitness.Std.State} => Exists fun {b0 : BitVec 8} => Exists fun {b1 : BitVec 8} =>
    Exists fun {b2 : BitVec 8} => Exists fun {b3 : BitVec 8} =>
    CertiFFI.Card.Rules.Release.Export.S3Rebuild.NextWordFacts inv u b0 b1 b2 b3 := by
  exact ⟨_, _, _, _, _, _, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3.next0⟩

/-- D2049 joint witness of: S3Rebuild.NextWordFacts.mk._flat_ctor. -/
theorem w_nextWordFacts_mk :
    Exists fun {inv : IsaWitness.Std.Cycle.InventoryWitnesses} => Exists fun {u :
    IsaWitness.Std.State} => Exists fun {b0 : BitVec 8} => Exists fun {b1 : BitVec 8} =>
    Exists fun {b2 : BitVec 8} => Exists fun {b3 : BitVec 8} => And (Exists fun (c :
    IsaWitness.Std.Translate.Cfg) => Exists fun (acc : ArmFull.AccessDescriptor) => And
    (Eq (IsaWitness.Std.UserView.ifetchAcc u) (Option.some acc)) (And
    (IsaWitness.Std.Translate.InScope u u.regs._PC acc c) (instLTNat.lt c.oaBits 56)))
    (And (Eq (instHMod.hMod u.regs._PC.toNat 4) 0) (And
    (IsaWitness.Release.Export.CodeFetchView.CodeAtPC u u.regs._PC b0 b1 b2 b3) (And
    (Exists fun (k : IsaWitness.Std.Form) => And (Eq (IsaWitness.Std.Cycle.classifyForm
    (IsaWitness.Release.Export.CodeFetchView.codeWord b0 b1 b2 b3)) (Option.some k)) (Eq
    (inv k).isSome Bool.true)) (And (Eq (IsaWitness.Std.Cycle.Proof.LdxpOverlap128Word
    (IsaWitness.Release.Export.CodeFetchView.codeWord b0 b1 b2 b3)) Bool.false) (And (Eq
    (IsaWitness.Std.Cycle.Proof.ImpDefSysWord
    (IsaWitness.Release.Export.CodeFetchView.codeWord b0 b1 b2 b3)) Bool.false) (And (Eq
    (IsaWitness.Std.Cycle.Proof.EsbWord (IsaWitness.Release.Export.CodeFetchView.codeWord
    b0 b1 b2 b3)) Bool.false) (And (IsaWitness.Std.Release.WordOK357S
    (IsaWitness.Release.Export.CodeFetchView.codeWord b0 b1 b2 b3)) (∀ (f0 f :
    IsaWitness.Std.Form), Eq (IsaWitness.Std.Cycle.classifyForm
    (IsaWitness.Release.Export.CodeFetchView.codeWord b0 b1 b2 b3)) (Option.some f0) → Eq
    (IsaWitness.Std.Cycle.classifyFormAbove f0.seeIndex
    (IsaWitness.Release.Export.CodeFetchView.codeWord b0 b1 b2 b3)) (Option.some f) → Eq
    (inv f).isSome Bool.true)))))))) := by
  have N := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3.next0
  exact ⟨_, _, _, _, _, _, N.hcfg, N.hal, N.hcode, N.hcls, N.hldxp, N.himp, N.hesb, N.h357,
    N.hretry⟩

/-- D2049 joint witness of: S3RebuildMem.runVal_bigEndian_nv2, S3RebuildMem.bigEndian_nv2_run.
-/
theorem w_bigEndPre :
    Exists fun (s : IsaWitness.Std.State) => IsaWitness.Std.LdstKit.BigEnd.bigEndPre
    s.regs := by
  letI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratReal
  haveI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨c, acc, sF, B⟩ := start_of_entry_W11 Rat
  have R := B.H.ready
  rw [CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness.seeReset_st] at R
  exact ⟨st, R.el0, R.aarch64, R.noAArch32Above, R.aa64el0⟩

/-- D2049 joint witness of: S3RebuildStart.runPremises_entry. -/
theorem w_runPremises :
    Exists fun {u : IsaWitness.Std.State} => Exists fun {c : IsaWitness.Std.Translate.Cfg}
    => Exists fun {acc : ArmFull.AccessDescriptor} => CertiFFI.Card.Execution.Assumptions.RunPremises u
    c acc := by
  obtain ⟨c, acc, run, -, -⟩ := fetch
  exact ⟨_, c, acc, run⟩

/-- D2049 joint witness of: S3Rebuild.see_rebuildLocs. -/
theorem w_see_rebuildLocs :
    Exists fun (l : IsaWitness.Std.Loc) => List.instMembership.mem
    CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildLocs l := by
  exact ⟨_, tc_sub _ el_mem_tc⟩

/-- D2049 joint witness of: S3Rebuild.word_of_startG. -/
theorem w_word_of_startG :
    Exists fun {inv : IsaWitness.Std.Cycle.InventoryWitnesses} => Exists fun {u :
    IsaWitness.Std.State} => Exists fun {c : IsaWitness.Std.Translate.Cfg} => Exists fun
    {acc : ArmFull.AccessDescriptor} => And
    (CertiFFI.Card.Execution.Assumptions.L1CycleStartPremises357S
    IsaWitness.Release.Export.FormInventory.fullInventory inv u c acc) (Exists fun (sF :
    IsaWitness.Std.State) => Exists fun (sX : IsaWitness.Std.State) => Exists fun (drawn :
    Prod ArmFull.__InstrEnc (BitVec 32)) => Exists fun (w : BitVec 32) =>
    IsaWitness.Std.Cycle.ReachExec u sF sX drawn w) := by
  letI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratReal
  haveI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨c, acc, run, good, ls⟩ := fetch
  obtain ⟨-, -, -, -, sF', sX, drawn, -, -, -, -, r⟩ :=
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundles.w11Bundle Rat
  rw [CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness.seeReset_st] at r
  exact ⟨_, st, c, acc, ⟨chip, maintained, code good ls, run⟩, sF', sX, drawn, _, r⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit13
