/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Arm
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HM5
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Static0
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Static1
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Static2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Static3
/-!
# `Release.TwoRun.CalleeSummary.Push.Main`: push's fast path runs to `RET` (D2309 C1)

`pushRun`: `TraceRun.trace_user_run` at push's 19-word fast path, `pcs = e.pcAt`, `M = MP`
(`Inv` with the PC). From a ready entry state, some 19-cycle user run exists and every one ends at
`e.g0[30]` with `Inv e s0 19`. The obligations: `harmAll` (every word runs), `hMall`/`hM18` (the
per-step invariant), `hqAll`, `havL`, the `site_j` lemmas (`hSall`), `hN_at` with the closed
per-word facts (`staticN`, `nextFacts`), and closed `decide +kernel`s for `NonRaiserWord` and the
`ERET` top. `hret` (the return address is a low VA) is `RET`'s site fact.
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
open IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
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
open CertiFFI.Card.Rules.Release.Export.CardNoRetry CertiFFI.Card.Rules.Release.Export.CardNoRetryG

omit hCL hS4 hP hClean hDraws in
/-- `TInv` at `MP` gives `TInv` at `Inv` and the PC. -/
theorem tinv_mp {e : Ent} {s0 : State} {k : Nat} {s : State}
    (h : TInv I hI (real := real) invF words Site (MP e s0) k s) :
    s.regs._PC = e.pcAt k ∧ TInv I hI (real := real) invF words Site (Inv e s0) k s :=
  ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

omit I hI hCL hS4 hP hClean hDraws in
/-- `WordStatic` of every next word. -/
theorem staticN (k : Nat) (hk : k + 1 < fastLen) : LineCert.WordStatic (words (k + 1)) := by
  match k, hk with
  | 0, _ => exact static_1
  | 1, _ => exact static_2
  | 2, _ => exact static_3
  | 3, _ => exact static_4
  | 4, _ => exact static_5
  | 5, _ => exact static_6
  | 6, _ => exact static_7
  | 7, _ => exact static_13
  | 8, _ => exact static_14
  | 9, _ => exact static_15
  | 10, _ => exact static_18
  | 11, _ => exact static_19
  | 12, _ => exact static_20
  | 13, _ => exact static_21
  | 14, _ => exact static_22
  | 15, _ => exact static_23
  | 16, _ => exact static_24
  | 17, _ => exact static_25
  | k + 18, hk => simp only [fastLen] at hk; omega

omit I hI hCL hS4 hP hClean hDraws in
/-- The next word's bytes, bounds and link alignment (closed; the VA facts at the load base are
`Ent.pc0_al` and `code_low`). -/
theorem nextFacts (k : Nat) (hk : k + 1 < fastLen) :
    CodeFetchView.codeWord (img (4 * idx (k + 1))) (img (4 * idx (k + 1) + 1))
      (img (4 * idx (k + 1) + 2)) (img (4 * idx (k + 1) + 3)) = words (k + 1) ∧
    4 * idx (k + 1) + 3 < codeLen ∧ 4 * idx k + 3 < codeLen ∧ (4 * idx (k + 1)) % 4 = 0 :=
  match k, hk with
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | 8, _ => by decide +kernel
  | 9, _ => by decide +kernel
  | 10, _ => by decide +kernel
  | 11, _ => by decide +kernel
  | 12, _ => by decide +kernel
  | 13, _ => by decide +kernel
  | 14, _ => by decide +kernel
  | 15, _ => by decide +kernel
  | 16, _ => by decide +kernel
  | 17, _ => by decide +kernel
  | k + 18, hk => by simp only [fastLen] at hk; omega

omit I hI hCL hS4 hP hClean hDraws in
theorem nonRaiser (k : Nat) (hk : k < fastLen) : NonRaiserWord (words k) = true :=
  match k, hk with
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | 8, _ => by decide +kernel
  | 9, _ => by decide +kernel
  | 10, _ => by decide +kernel
  | 11, _ => by decide +kernel
  | 12, _ => by decide +kernel
  | 13, _ => by decide +kernel
  | 14, _ => by decide +kernel
  | 15, _ => by decide +kernel
  | 16, _ => by decide +kernel
  | 17, _ => by decide +kernel
  | 18, _ => by decide +kernel
  | k + 19, hk => by simp only [fastLen] at hk; omega

omit I hI hCL hS4 hP hClean hDraws in
theorem notEret (k : Nat) (hk : k + 1 < fastLen) : (words k).extractLsb' 12 20 ≠ eretTop :=
  match k, hk with
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | 8, _ => by decide +kernel
  | 9, _ => by decide +kernel
  | 10, _ => by decide +kernel
  | 11, _ => by decide +kernel
  | 12, _ => by decide +kernel
  | 13, _ => by decide +kernel
  | 14, _ => by decide +kernel
  | 15, _ => by decide +kernel
  | 16, _ => by decide +kernel
  | 17, _ => by decide +kernel
  | k + 18, hk => by simp only [fastLen] at hk; omega

/-- **The next site** (`hS`): `Site (k+1)` after each step. -/
theorem hSall (e : Ent) (hok : e.Ok) (hret : e.g0[30].toNat < 2 ^ 55) (s0 : State) (k : Nat)
    (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State)
    (hk : k + 1 < fastLen) (hT : TInv I hI (real := real) invF words Site (MP e s0) k s)
    (hc : UserCycle real invF s t) (B : Start real invF t c acc (words (k + 1)) sF)
    (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) : Site (k + 1) (seeReset t) := by
  obtain ⟨hpc, hT'⟩ := tinv_mp I hI hT
  have hI1 := (hMall I hI hCL hS4 hP hClean hDraws e hok s0 k s t hk hpc hT' hc).2
  match k, hk with
  | 0, _ => exact site_1 hCL hS4 e hok s0 t hI1 B hbt
  | 1, _ => exact site_2 hCL hS4 t B hbt
  | 2, _ => exact site_3 hCL hS4 e hok s0 t hI1 B hbt
  | 3, _ => exact site_4 hCL hS4 t B hbt
  | 4, _ => exact site_5 hCL hS4 t B hbt
  | 5, _ => exact site_6 hCL hS4 t B hbt
  | 6, _ => exact site_7 hCL hS4 t B hbt
  | 7, _ => exact site_8 hCL hS4 e hok s0 t hI1 B hbt
  | 8, _ => exact site_9 hCL hS4 t B hbt
  | 9, _ => exact site_10 hCL hS4 t B hbt
  | 10, _ => exact site_11 hCL hS4 e hok s0 t hI1 B hbt
  | 11, _ => exact site_12 hCL hS4 t B hbt
  | 12, _ => exact site_13 hCL hS4 t B hbt
  | 13, _ => exact site_14 hCL hS4 e hok s0 t hI1 B hbt
  | 14, _ => exact site_15 hCL hS4 e hok s0 t hI1 B hbt
  | 15, _ => exact site_16 hCL hS4 e hok s0 t hI1 B hbt
  | 16, _ => exact site_17 hCL hS4 e hok s0 t hI1 B hbt
  | 17, _ => exact site_18 hCL hS4 e s0 t hI1 hret B hbt
  | k + 18, hk => simp only [fastLen] at hk; omega

/-- **Push's fast path runs** (`TraceRun.trace_user_run` at 19 words). -/
theorem pushRun
    (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (e : Ent) (hok : e.Ok) (hret : e.g0[30].toNat < 2 ^ 55) (s0 s : State)
    (hpc : s.regs._PC = e.pcAt 0) (h0 : TInv I hI (real := real) invF words Site (MP e s0) 0 s) :
    (∃ t, RunG (UserCycle real invF) fastLen s t ∧ (t.regs._PC = e.g0[30] ∧ Inv e s0 19 t)) ∧
      ∀ t, RunG (UserCycle real invF) fastLen s t → t.regs._PC = e.g0[30] ∧ Inv e s0 19 t :=
  trace_user_run I hI invF words Site e.pcAt fastLen (by decide) (MP e s0)
    (fun t => t.regs._PC = e.g0[30] ∧ Inv e s0 19 t)
    (fun k hk => harmAll I hI hS4 hcanon k hk)
    nonRaiser
    (fun k hk => havL I hI hCL hS4 hP hClean hDraws k hk)
    notEret
    (fun k s t hk hT hc => by
      obtain ⟨hw, hcl, hcl0, h4⟩ := nextFacts k hk
      exact hN_at I hI hCL hS4 hP hClean hDraws e hok s0 k s t hk hT hc
        (staticN k hk) hw hcl (e.pc0_al hok (by omega) h4) (code_low e hok _ (by omega))
        (code_low e hok _ (by omega)))
    (fun k s t c acc sF hk hT hc B hbt =>
      hSall I hI hCL hS4 hP hClean hDraws e hok hret s0 k s t c acc sF hk hT hc B hbt)
    (fun k s t hk hpc hT hc =>
      have h := hMall I hI hCL hS4 hP hClean hDraws e hok s0 k s t hk hpc (tinv_mp I hI hT).2 hc
      ⟨h.1, h.1, h.2⟩)
    (fun k s t hk _ hT hc =>
      hqAll I hI hCL hS4 hP hClean hDraws e s0 k s t hk (tinv_mp I hI hT).2 hc)
    (fun s t _ hT hc =>
      hM18 I hI hCL hS4 hP hClean hDraws e hok s0 s t (tinv_mp I hI hT).2 hc)
    s hpc h0

end HM
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
