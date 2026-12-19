/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HM0
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Flags
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.GAt
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Avoid1
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Avoid2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Avoid3
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Site
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.TraceNext
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Avoid0
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Bytes
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.TraceRun
/-!
# `Release.TwoRun.CalleeSummary.Push.HM1`: the trace invariant's branch steps (D2309 C1)

`hM` of `TraceRun.trace_user_run` at the two conditional branches: step 7 (`b.ls`,
    taken by `Inv.ls`)
and step 10 (`b.eq`, taken by `Inv.eq`). Each lands on the next fast-path word, keeping GPRs, frame
and view.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
set_option linter.unusedSectionVars false
set_option autoImplicit false


section HM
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

/-- **A taken conditional branch of the trace invariant.** -/
theorem hM_bcond (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat) (hInv : Inv e s0 k s)
    (x : IsaWitness.Forms.Impl.Forms.Branch.BCond.Fields)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.Branch.BCond.form)
    (hx : IsaWitness.Forms.Impl.Forms.Branch.BCond.encode x = words k)
    (hsb : ∀ u, Site k u → Step.siteBcond (words k) u)
    (hlow : (IsaWitness.Forms.Impl.Forms.Branch.Cond.target x.imm19 s.regs).toNat < 2 ^ 55)
    (hholds : IsaWitness.Forms.Impl.Forms.Conditional.holds x.cond s.regs.PSTATE = true)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF
      (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (words k))
    (hcyc : UserCycle real invF s t)
    (hg : e.gAt (k + 1) = e.gAt k) (hsp : e.spAt (k + 1) = e.spAt k)
    (hview : ∀ q, e.viewAt (k + 1) q = e.viewAt k q)
    (hls : k + 1 = 7 →
      IsaWitness.Forms.Impl.Forms.Conditional.holds 9#4 t.regs.PSTATE = true)
    (heq : k + 1 = 10 →
      IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 t.regs.PSTATE = true) :
    t.regs._PC = IsaWitness.Forms.Impl.Forms.Branch.Cond.target x.imm19 s.regs ∧
      Inv e s0 (k + 1) t := by
  obtain ⟨hpc, hgt, hkV, sExec, ⟨sF, drawn, reach⟩, hm⟩ :=
    Step.bcondStepF I hI invF words Site hCL hS4 hP hClean hDraws k x s t hcf hx hsb hlow hR hcyc
  obtain ⟨_, _, H, -⟩ := id hR
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B hav' hcyc
  refine ⟨by rw [hpc, hholds]; rfl, Inv.next hok hInv B hav' hcyc (by rw [hgt, hInv.gpr, hg])
    (by rw [hkV.1.1, hInv.sp, hsp]) hkV.1.2.2.2.2.2.2 hkV.2 (fun q hq => ?_)
    (fun q _ _ => by
      rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, Step.el0ReadByte_seeReset])
    hls heq⟩
  rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, hInv.view q hq, hview]

/-- **Trace step 7** (`b.ls`, taken): to word 13. -/
theorem hM7 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hpc : s.regs._PC = e.pc0 + 28#64)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 7 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = e.pc0 + 52#64 ∧ Inv e s0 8 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have htg : IsaWitness.Forms.Impl.Forms.Branch.Cond.target xBls.imm19 s.regs = e.pc0 + 52#64 := by
    show s.regs._PC + _ = _
    rw [hpc, BitVec.add_assoc]
    exact congrArg (e.pc0 + ·) (by decide +kernel)
  have h := hM_bcond I hI hCL hS4 hP hClean hDraws e hok s0 s t 7 hInv xBls
    (by decide +kernel) enc_7 (fun u h => h)
    (by
      rw [htg, e.pc0_add_toNat hok (by decide)]
      have := e.pc0_bound hok; have : codeLen = 124 := rfl; omega)
    (hInv.ls rfl) hR hav_7
    hcyc rfl rfl (fun _ => rfl) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  exact ⟨h.1.trans htg, h.2⟩

/-- **Trace step 10** (`b.eq`, taken): to word 18. -/
theorem hM10 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hpc : s.regs._PC = e.pc0 + 60#64)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 10 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = e.pc0 + 72#64 ∧ Inv e s0 11 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have htg : IsaWitness.Forms.Impl.Forms.Branch.Cond.target xBeq.imm19 s.regs = e.pc0 + 72#64 := by
    show s.regs._PC + _ = _
    rw [hpc, BitVec.add_assoc]
    exact congrArg (e.pc0 + ·) (by decide +kernel)
  have h := hM_bcond I hI hCL hS4 hP hClean hDraws e hok s0 s t 10 hInv xBeq
    (by decide +kernel) enc_15 (fun u h => h)
    (by
      rw [htg, e.pc0_add_toNat hok (by decide)]
      have := e.pc0_bound hok; have : codeLen = 124 := rfl; omega)
    (hInv.eq rfl) hR hav_15
    hcyc rfl rfl (fun _ => rfl) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  exact ⟨h.1.trans htg, h.2⟩

end HM
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
