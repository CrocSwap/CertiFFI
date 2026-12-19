/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart
public import CertiFFI.Card.Tests.State.S3RebuildStartW11
public import CertiFFI.Card.Rules.Release.Export.CardJoinKit
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundles
import CertiFFI.Card.Bridge.ModelIface.Step.Export.S3Straddle
/-!
# `Release.Export.D2049.SvebKit14`: D2049 joint witnesses, S3Rebuild card-interface rows (B)

`s3Rebuild` and `s3RebuildFull` at lessThanBit's two-word CT0 line (`D2049.LineCertS3`
`w_rebuild_of_next`: `Ready` at word 0, a real LDP user cycle, word 1's `NextWordFacts`; the
`Start` by `LineCert.start_of_ready`, the backing by `S3RebuildMem.next_dataBacked`);
`start_of_entry` at the CT0 entry `s0`; `dataBacked_of_taken` and `littleEndian_of_agree` across
W11's real ADD user cycle (`S3HypFullGBundles.w11Bundle`: the post-fetch state `sX` to
`seeReset t`, and `seeReset W11.st` to `seeReset t` under `next_agree`; reviewer-2 12:55Z).
 Statements are
the generated joint types.
-/
@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit14
open CertiFFI.Card.Tests.State
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open ArmFull ArmFull.Functions IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Tests.State.W11 CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle.InstrFrame

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-- D2049 joint witness of: S3Rebuild.s3Rebuild. -/
theorem w_s3Rebuild :
    ∀ {real : Type} [Sail.SailReal real] [Sail.SailReal.Laws real], Exists fun {inv :
    IsaWitness.Std.Cycle.InventoryWitnesses} => Exists fun {s : IsaWitness.Std.State} =>
    Exists fun {t : IsaWitness.Std.State} => Exists fun {c : IsaWitness.Std.Translate.Cfg}
    => Exists fun {acc : ArmFull.AccessDescriptor} => Exists fun {w : BitVec 32} => Exists
    fun {sF : IsaWitness.Std.State} => Exists fun {b0 : BitVec 8} => Exists fun {b1 :
    BitVec 8} => Exists fun {b2 : BitVec 8} => Exists fun {b3 : BitVec 8} => And
    (CertiFFI.Card.Rules.Release.Export.S3Rebuild.Start real inv s c acc w sF) (And
    (IsaWitness.Std.Cycle.FormAvoidsOkPL
    (@CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT.scallPT)
    CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL.userPcall inv
    CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid w) (And
    (IsaWitness.Std.Cycle.UserCycle real inv s t) (And
    (IsaWitness.Std.Cycle.DataMemoryBacked (IsaWitness.Std.Cycle.seeReset t))
    (CertiFFI.Card.Rules.Release.Export.S3Rebuild.NextWordFacts inv (IsaWitness.Std.Cycle.seeReset
    t) b0 b1 b2 b3)))) := by
  intro real _ _
  obtain ⟨Q, V, I, hI, m, fa, hW⟩ :=
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3.w_rebuild_of_next (real := real)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19,
    f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30,
    inv, words, Site, n, Pre, hready, hav, -, hnext, -, k, s, t, hk, hpre, hcyc⟩ := hW
  obtain ⟨c, acc, sF, B⟩ :=
    CertiFFI.Card.Rules.Release.Export.LineCert.start_of_ready I hI _ _ _ k s (hready k s hpre)
  have havR := CertiFFI.Card.Rules.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop (hav k hk)
  obtain ⟨e0, e1, e2, e3, -, N⟩ := hnext k s t hk hpre hcyc
  exact ⟨inv, s, t, c, acc, _, sF, e0, e1, e2, e3, B, havR, hcyc,
    CertiFFI.Card.Rules.Release.Export.S3RebuildMem.next_dataBacked B havR hcyc, N⟩

/-- D2049 joint witness of: S3RebuildMem.s3RebuildFull. -/
theorem w_s3RebuildFull :
    ∀ {real : Type} [Sail.SailReal real] [Sail.SailReal.Laws real], Exists fun {inv :
    IsaWitness.Std.Cycle.InventoryWitnesses} => Exists fun {s : IsaWitness.Std.State} =>
    Exists fun {t : IsaWitness.Std.State} => Exists fun {c : IsaWitness.Std.Translate.Cfg}
    => Exists fun {acc : ArmFull.AccessDescriptor} => Exists fun {w : BitVec 32} => Exists
    fun {sF : IsaWitness.Std.State} => Exists fun {b0 : BitVec 8} => Exists fun {b1 :
    BitVec 8} => Exists fun {b2 : BitVec 8} => Exists fun {b3 : BitVec 8} => And
    (CertiFFI.Card.Rules.Release.Export.S3Rebuild.Start real inv s c acc w sF) (And
    (IsaWitness.Std.Cycle.FormAvoidsOkPL
    (@CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT.scallPT)
    CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL.userPcall inv
    CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid w) (And
    (IsaWitness.Std.Cycle.UserCycle real inv s t)
    (CertiFFI.Card.Rules.Release.Export.S3Rebuild.NextWordFacts inv (IsaWitness.Std.Cycle.seeReset
    t) b0 b1 b2 b3))) := by
  intro real _ _
  obtain ⟨Q, V, I, hI, m, fa, hW⟩ :=
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3.w_rebuild_of_next (real := real)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19,
    f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30,
    inv, words, Site, n, Pre, hready, hav, -, hnext, -, k, s, t, hk, hpre, hcyc⟩ := hW
  obtain ⟨c, acc, sF, B⟩ :=
    CertiFFI.Card.Rules.Release.Export.LineCert.start_of_ready I hI _ _ _ k s (hready k s hpre)
  have havR := CertiFFI.Card.Rules.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop (hav k hk)
  obtain ⟨e0, e1, e2, e3, -, N⟩ := hnext k s t hk hpre hcyc
  exact ⟨inv, s, t, c, acc, _, sF, e0, e1, e2, e3, B, havR, hcyc, N⟩

/-- D2049 joint witness of: S3RebuildStart.start_of_entry. -/
theorem w_start_of_entry :
    ∀ {real : Type} [Sail.SailReal real] [Sail.SailReal.Laws real], Exists fun {inv :
    IsaWitness.Std.Cycle.InventoryWitnesses} => Exists fun {s : IsaWitness.Std.State} =>
    Exists fun {b0 : BitVec 8} => Exists fun {b1 : BitVec 8} => Exists fun {b2 : BitVec 8}
    => Exists fun {b3 : BitVec 8} => And (CertiFFI.Card.Execution.Assumptions.ChipPremises
    (IsaWitness.Std.Cycle.seeReset s)) (And (IsaWitness.Std.Release.OsMaintainedPremises
    (IsaWitness.Std.Cycle.seeReset s)) (And
    (CertiFFI.Card.Rules.Release.Export.S3RebuildStart.EntryRun (IsaWitness.Std.Cycle.seeReset s))
    (And (IsaWitness.Std.Cycle.Proof.CfgScope (IsaWitness.Std.Cycle.seeReset s)) (And
    (IsaWitness.Std.Cycle.ModelEmulatorOff (IsaWitness.Std.Cycle.seeReset s)) (And
    (CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk.userP (IsaWitness.Std.Cycle.seeReset s))
    (And (CertiFFI.Card.Rules.Release.Export.S3Rebuild.NextWordFacts inv
    (IsaWitness.Std.Cycle.seeReset s) b0 b1 b2 b3) (And (Eq (IsaWitness.Std.featureAt
    (IsaWitness.Std.Cycle.seeReset s).regs ArmFull.Feature.FEAT_LS64) Bool.true → ∀ (f :
    IsaWitness.Std.Form), List.instMembership.mem IsaWitness.Std.Cycle.Proof.ls64Forms f →
    Eq (inv f) Option.none) (∀ (f : IsaWitness.Std.Form) (w : IsaWitness.Std.FormWitness
    f), Eq (inv f) (Option.some w) → Eq (IsaWitness.Release.Export.FormInventory.fullInventory
    f) (Option.some w))))))))) := by
  intro real _ _
  open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3 in
  exact ⟨_, s0, _, _, _, _, chip_s0, os_s0, run_s0, cfgScope_s0, emu_s0, userP_s0, next0,
    fun h => absurd h (by rw [ls64_s0]; decide), fun _ _ h => h⟩

/-- D2049 joint witness of: S3RebuildMem.dataBacked_of_taken. -/
theorem w_dataBacked_of_taken :
    Exists fun [IsaWitness.ModelIface.ModelFacts.ForArch] => And
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts (Exists fun {s
    : IsaWitness.Std.State} => Exists fun {t : IsaWitness.Std.State} => And
    (IsaWitness.Std.Cycle.DataMemoryBacked s) (And (∀ (va : BitVec 64), Eq
    (IsaWitness.Std.Translate.cfgAt t va) (IsaWitness.Std.Translate.cfgAt s va)) (And
    (IsaWitness.Std.Cycle.TakenInv s t) (∀ (k : ArmFull.AccessType), Eq
    (IsaWitness.Std.Translate.runVal (ArmFull.Functions.BigEndian k) t) (Option.some
    Bool.false))))) := by
  letI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratReal
  haveI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratLaws
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  obtain ⟨c, acc, sF, t, -, -, -, B, hav, hcyc, -, -⟩ :=
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundles.w11Bundle Rat
  have hAg := next_agree B hav hcyc
  obtain ⟨hK, -⟩ := next_kept B hav hcyc
  have hpa : LdstKit.BigEnd.bigEndPre (seeReset st).regs :=
    ⟨B.H.ready.el0, B.H.ready.aarch64, B.H.ready.noAArch32Above, B.H.ready.aa64el0⟩
  have hpb : LdstKit.BigEnd.bigEndPre (seeReset t).regs :=
    ⟨hK.ready.el0, hK.ready.aarch64, hK.ready.noAArch32Above, hK.ready.aa64el0⟩
  have hle : ∀ k : AccessType, runVal (BigEndian k) (seeReset t) = some false :=
    CertiFFI.Card.Rules.Release.Export.S3RebuildMem.littleEndian_of_agree hAg hpa hpb
      B.H.hdataBacked.littleEndian
  obtain ⟨hrun, hout, hnoexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnoexc cls)
  | instr w' sFetch sX sExec sMid d cs hform _ hexec hmid hend _ =>
    obtain ⟨sF', drawn, hreach⟩ := hexec
    have hFH := fetchHyp_of_s3 B.H
    have hBX : DataMemoryBacked sX :=
      (IsaWitness.Std.SveV1.sveFetchFrame hFH hreach B.H.memCfg).2.1
    have hW : ExecW sX sMid := by
      rcases hmid with h | ⟨h, hel⟩
      · exact (instrOk_phases B.H B.hcs B.hWR B.hRS hrun hreach hform h).1
      · exact (instrTaken_phases B.H B.hcs B.hWR B.hRS hrun hreach hform h hel).1
    have aX : Agree ArchFacts.translationControlLocs (seeReset st).regs sX.regs :=
      reachExec_agree (fun l hl => rebuildLocs_reach l (tc_sub l hl))
        IsaWitness.Export.S4.s4_fetchInstr hFH hreach
    have hcfg : ∀ va, cfgAt (seeReset t) va = cfgAt sX va := fun va =>
      (cfgAt_of_agree hAg va).trans
        (IsaWitness.Export.C2.cfgAtControlLocal (seeReset st) sX va aX).symm
    have hTI : TakenInv sX (seeReset t) :=
      takenInv_congr' hend.memPreserved hend.tagsPreserved hW.2.2.2.2.2
    exact ⟨CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch, inferInstance, sX,
      seeReset t, hBX, hcfg, hTI, hle⟩

/-- D2049 joint witness of: S3RebuildMem.littleEndian_of_agree. -/
theorem w_littleEndian_of_agree :
    And IsaWitness.ModelIface.Step.S3Straddle.Facts (Exists fun {a : IsaWitness.Std.State}
    => Exists fun {b : IsaWitness.Std.State} => And (IsaWitness.Std.Agree
    CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildLocs a.regs b.regs) (And
    (IsaWitness.Std.LdstKit.BigEnd.bigEndPre a.regs) (And
    (IsaWitness.Std.LdstKit.BigEnd.bigEndPre b.regs) (∀ (k : ArmFull.AccessType), Eq
    (IsaWitness.Std.Translate.runVal (ArmFull.Functions.BigEndian k) a) (Option.some
    Bool.false))))) := by
  letI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratReal
  haveI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratLaws
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  obtain ⟨c, acc, sF, t, -, -, -, B, hav, hcyc, -, -⟩ :=
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundles.w11Bundle Rat
  have hAg := next_agree B hav hcyc
  obtain ⟨hK, -⟩ := next_kept B hav hcyc
  have hpa : LdstKit.BigEnd.bigEndPre (seeReset st).regs :=
    ⟨B.H.ready.el0, B.H.ready.aarch64, B.H.ready.noAArch32Above, B.H.ready.aa64el0⟩
  have hpb : LdstKit.BigEnd.bigEndPre (seeReset t).regs :=
    ⟨hK.ready.el0, hK.ready.aarch64, hK.ready.noAArch32Above, hK.ready.aa64el0⟩
  exact ⟨inferInstance, _, _, hAg, hpa, hpb, B.H.hdataBacked.littleEndian⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit14
