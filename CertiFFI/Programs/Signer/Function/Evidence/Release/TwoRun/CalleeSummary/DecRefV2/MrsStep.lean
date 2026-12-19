/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.StepKit
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FrameQuiet

/-!
# `DecRefV2.MrsStep`: step 28 (`mrs x9, tpidr_el0`) invariant, frame & quietness carry (D2617 K2)

Handles step 28 (`mrs x9, tpidr_el0`, `idx 28 = 110`) directly via `Step.mrsTpidr_gpr`,
`Step.mrsTpidr_frame`, `Step.hops_of_frame`, and `Step.quiet_of_frame`, avoiding the generic
`FormAvoidsOkPL` path (since `mrs` reads a system register).
-/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Std.Translate IsaWitness.Forms.Impl
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
open Push (invF)
set_option linter.unusedSectionVars false
set_option autoImplicit false

section MrsStep
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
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
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

/-- `UserKeptV1` across `mrs x9, tpidr_el0` (step 28): `SP_EL0`, low-128 `_Z`, `FPCR`, `DIT`,
`SSBS`, `TPIDR_EL0`, and `TPIDRRO_EL0` are untouched. -/
private theorem mrsTpidr_userV1 {s t : State}
    (hR : Ready I hI (real := real) invF words Site 28 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    UserKeptV1 (seeReset s).regs t.regs := by
  have hR0 := hR
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR0
  have hend := kit_hend_of (w := words 28) H hcs hWR hRS hcyc.1
  obtain ⟨_, hout, hnexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid _ _ =>
    have hw := hf w' sFetch hfetch
    subst w'
    obtain ⟨sF, drawn, reach⟩ := hexec
    obtain ⟨u, ok, -, eq⟩ := Step.mrsTpidr_exec I hI hS4 H (words 28) (by decide +kernel) 9#5
      (by decide +kernel) (fun s0 hr s' hs' => hsite.1 _ s0 hr s' hs') hsite.2 reach hform
    have e : (cs.prog real d.fields).run sExec = .ok () sMid := by
      rcases hmid with h | ⟨h, _⟩
      · exact h
      · rw [ok] at h; cases h
    have last := hend sX sExec sMid d cs hform ⟨sF, drawn, reach⟩ e
    rw [ok] at e; cases e
    have hrr := SvebM1b.reach_regs hS4 H reach
    have hproj : projRegs sX = projRegs (seeReset s) :=
      IsaWitness.Cycle.Proof.User.projRegs_of_reachExec hCL hS4 H reach
    have hmidV1 : UserKeptV1 sX.regs sMid.regs := by
      rw [eq]
      exact ⟨userKept_trans (userKept_see _ _) (userKept_writeX64 9#5 _ _),
             extraKept_trans (extraKept_see _ _) (extraKept_writeX64 9#5 _ _)⟩
    exact KitBranch.userKeptV1_cycle hproj hrr.2.2 hel hmidV1 last

/-- `Agree rebuildLocs (seeReset s).regs t.regs` across step 28 (`mrs x9, tpidr_el0`). -/
theorem mrs_frame_28 {s t : State}
    (hR : Ready I hI (real := real) invF words Site 28 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    Agree rebuildLocs (seeReset s).regs t.regs := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, _, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words 28) H hcs hWR hRS hcyc.1
  exact (Step.mrsTpidr_frame I hI hS4 H (words 28) (by decide +kernel) 9#5 (by decide +kernel)
    (fun s0 hr s' hs' => hsite.1 _ s0 hr s' hs') hsite.2 hcyc hf (by decide) (by decide +kernel)
    hend).1

/-- Quietness carry across step 28 (`mrs x9, tpidr_el0`). -/
theorem hq_28 {s t : State}
    (hR : Ready I hI (real := real) invF words Site 28 (seeReset s))
    (hcyc : UserCycle real invF s t)
    (hq : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs) :
    IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend t.regs := by
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI invF words Site 28 s hR
  exact Step.quiet_of_frame B (mrs_frame_28 I hI hCL hS4 hP hClean hDraws hR hcyc) hcyc hq

/-- **Step 28 (`mrs x9, tpidr_el0`)**: `PC + 4` and `Inv e s0 29 t`. -/
theorem hM_28 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 28 s)
    (hR : Ready I hI (real := real) invF words Site 28 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 29 t := by
  have hR0 := hR
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR0
  have hend := kit_hend_of (w := words 28) H hcs hWR hRS hcyc.1
  obtain ⟨hpc, hgt, sExec, ⟨sF, drawn, reach⟩, hm⟩ :=
    Step.mrsTpidr_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel (words 28) hf (by decide +kernel)
      9#5 (by decide +kernel) (fun s0 hr s' hs' => hsite.1 _ s0 hr s' hs') hsite.2 hend
  have hraw := mrs_frame_28 I hI hCL hS4 hP hClean hDraws hR hcyc
  have hkV := mrsTpidr_userV1 I hI hCL hS4 hP hClean hDraws hR hcyc
  obtain ⟨c, acc', sF', B⟩ := start_of_ready I hI invF words Site 28 s hR
  obtain ⟨_, sX, h1, h2⟩ := Step.hops_of_frame B hraw hcyc
  have hcfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := fun q => by
    have h := (h2.2 q).trans (h1.2 q)
    simpa [IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset] using h
  have hAg : Agree rebuildLocs (seeReset s).regs (seeReset t).regs :=
    CycleKeepsUser.agree_comp hraw (CycleKeepsUser.agree_seeReset see_rebuildLocs t)
  have hfgt := fgt_of_agree hAg hInv.fgt
  have htls : ArmFull.Register.TPIDR_EL0.get (seeReset t).regs = e.tls := by
    have ht1 : (seeReset t).regs.bank_BitVec_64 .TPIDR_EL0 =
        (seeReset s).regs.bank_BitVec_64 .TPIDR_EL0 := hkV.2.2.2.2.1
    exact ht1.trans hInv.tls
  have hsys : Agree sysLocs (seeReset s0).regs (seeReset t).regs :=
    CycleKeepsUser.agree_comp hInv.sys (Push.agree_sys hAg hkV.2.2.2.2.1 hkV.2.2.2.2.2)
  have hv' : ∀ q : BitVec 64, KitMem.Untagged q →
      el0ReadByte? (seeReset t) q = e.viewAt 29 q := fun q hq => by
    rw [Step.el0ReadByte_seeReset, Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q,
      hInv.view q hq]
    rfl
  have hfr : ∀ q : BitVec 64, q.getLsbD 55 = false → (∀ r ∈ e.stores, ¬ KitMem.InFoot r.1 r.2 q) →
      el0ReadByte? (seeReset t) q = el0ReadByte? (seeReset s0) q := fun q hq hn => by
    rw [Step.el0ReadByte_seeReset, Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q]
    exact hInv.fr q hq hn
  obtain ⟨hcD, hcM, hr, hn, hw, hl, hf'⟩ := Inv.memNext hok hInv h1 h2 hv'
  have hg29 : t.regs.gpr = e.gAt 29 := by
    rw [hgt, show (seeReset s).regs.gpr = s.regs.gpr from rfl, hInv.gpr, hInv.tls]
    rw [Ent.gAt.eq_2]; rfl
  have hsp29 : t.regs.SP_EL0 = e.spAt 29 := by
    rw [hkV.1.1, show (seeReset s).regs.SP_EL0 = s.regs.SP_EL0 from rfl, hInv.sp]; rfl
  exact ⟨hpc, ⟨hg29, hsp29, fun i => (hkV.1.2.2.2.2.2.2 i).trans (hInv.vlow i),
    extraKept_trans hInv.extra hkV.2, hsys, hv', hcD, hcM, hr, hn, hw, hl, hf', hfgt, htls,
    Conds.off (by decide) (by decide) (by decide) (by decide) (by decide), hfr⟩⟩

end MrsStep
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
