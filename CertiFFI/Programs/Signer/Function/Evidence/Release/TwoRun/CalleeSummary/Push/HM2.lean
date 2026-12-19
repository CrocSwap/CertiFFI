/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HM1
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.View
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Cases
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
# `Release.TwoRun.CalleeSummary.Push.HM2`: the trace invariant's load steps (D2309 C1)

`hM` of `TraceRun.trace_user_run` at the single loads: step 8 (`ldr w8, [x0]`, `m_rc`),
step 11 (`ldr x8, [x0, #8]`, the size) and step 16 (`ldr x19, [sp, #16]`, the saved `X19`).
Each comes from `Step.loadStepRB`, the value read (`Push.View`) and `Inv.next`.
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

/-- **A single load of the trace invariant.** -/
theorem hM_ld (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat) (hInv : Inv e s0 k s)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF
      (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (words k))
    (hcyc : UserCycle real invF s t)
    {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm (words k) = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks) (x : D.Fields)
    (hx : D.encode x = words k)
    (dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.loadUProg dsz regsz sg Rn Rt off)
    (hRt : Rt.toNat ≠ 31) (val : State → BitVec 64)
    (hsl : ∀ u, Site k u → siteLoadUB (words k) see dsz Rn off u)
    (hbind : ∀ u, Site k u → loadBindsB (words k) see dsz regsz sg Rn off (val u) u)
    (hg : (e.gAt k).setIfInBounds Rt.toNat (val (seeReset s)) = e.gAt (k + 1))
    (hsp : e.spAt (k + 1) = e.spAt k) (hview : ∀ q, e.viewAt (k + 1) q = e.viewAt k q)
    (hls : k + 1 = 7 →
      IsaWitness.Forms.Impl.Forms.Conditional.holds 9#4 t.regs.PSTATE = true)
    (heq : k + 1 = 10 →
      IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 t.regs.PSTATE = true) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (k + 1) t := by
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B hav' hcyc
  obtain ⟨hpc, hgt, hkV, hrd⟩ := Step.loadStepRB I hI invF words Site hCL hS4 hP hClean hDraws k D
    hdata hcf E see ks hc x hx dsz regsz sg Rn Rt off hE hRt val hsl hbind s t hR hcyc hInv.rdd hcfg
  refine ⟨hpc, Inv.next hok hInv B hav' hcyc (by rw [hgt, hInv.gpr, hg])
    (by rw [hkV.1.1, hInv.sp, hsp]) hkV.1.2.2.2.2.2.2 hkV.2 (fun q hq => ?_)
    (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset]) hls heq⟩
  rw [hrd q hq.low, hInv.view q hq, hview]

/-- **Trace step 8** (`ldr w8, [x0]`): `W8 := m_rc`. -/
theorem hM8 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 8 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 9 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ks, hc⟩ := cases_ldr
  exact hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 8 hInv hR hav_13 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc xLdrW8
    enc_13 32 32 false 0#5 8#5 0#64 prog_13 (by decide) (ldVal 4 0#5 0#64)
    (fun u h => h.1) (fun u h => h.2) (by rw [ldVal8 hok hInv]; rfl) rfl (fun _ => rfl)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))

/-- **Trace step 11** (`ldr x8, [x0, #8]`): `X8 := size`. -/
theorem hM11 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 11 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 12 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ks, hc⟩ := cases_ldr
  exact hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 11 hInv hR hav_18 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc xLdrX8
    enc_18 64 64 false 0#5 8#5 8#64 prog_18 (by decide) (ldVal 8 0#5 8#64)
    (fun u h => h.1) (fun u h => h.2) (by rw [ldVal11 hok hInv]; rfl) rfl (fun _ => rfl)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))

/-- **Trace step 16** (`ldr x19, [sp, #16]`): `X19` restored. -/
theorem hM16 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 16 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 17 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ks, hc⟩ := cases_ldr
  exact hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 16 hInv hR hav_23 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc xLdrX19
    enc_23 64 64 false 31#5 19#5 16#64 prog_23 (by decide) (ldVal 8 31#5 16#64)
    (fun u h => h.1) (fun u h => h.2) (by rw [ldVal16 hok hInv]; rfl) rfl (fun _ => rfl)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))

end HM
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
