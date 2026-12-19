/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Run
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.View
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
/-!
# `Release.TwoRun.CalleeSummary.Push.HS`: the push trace's sites, stores and branches (D2309 C1)

`Site j (seeReset t)` at trace step `j` from the rebuild `Start` at `t`, `BTYPE = 0` and the trace
invariant `Inv e s0 j t`: the register forms (`siteReg_of`), the two `B.cond`s, the `RET` (with the
caller's return address low), and the three stores (steps 1, 14, 15: their bytes are EL0-writable
by `Inv.wr`, aligned and low by `Ent.Ok`).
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

omit hCL hS4 hP hClean hDraws in
theorem spA_of (x : BitVec 64) (h : x.toNat % 16 = 0) :
    (x != ArmFull.Functions.Align_bits x 16) = false := by
  have e : ArmFull.Functions.Align_bits x 16 = x := BitVec.eq_of_toNat_eq (by
    rw [IsaWitness.Std.Mem.Store.alignBits16_toNat]; omega)
  simp [e]

omit hCL hS4 hP hClean hDraws in
theorem sp_mid {e : Ent} {s0 s : State} {k : Nat} (hI : Inv e s0 k s) (hk1 : 1 ≤ k)
    (hk2 : k ≤ 17) : (seeReset s).regs.SP_EL0 = e.sp - 32#64 := by
  show s.regs.SP_EL0 = _
  rw [hI.sp]
  unfold Ent.spAt
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hk1, hk2⟩)]

omit hCL hS4 hP hClean hDraws in
theorem spA_mid {e : Ent} (hok : e.Ok) {s0 s : State} {k : Nat} (hI : Inv e s0 k s)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 17) :
    ((seeReset s).regs.SP_EL0 != ArmFull.Functions.Align_bits (seeReset s).regs.SP_EL0 16) =
      false := by
  rw [sp_mid hI hk1 hk2]
  have := hok.spAl
  have := hok.spLo
  exact spA_of _ (by bv_omega)

omit hP hClean hDraws in
theorem site_2 (t : State) {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 2) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 2 (seeReset t) :=
  LineCert.siteReg_of (inv := invF) hS4 (words 2) B.H hbt

omit hP hClean hDraws in
theorem site_4 (t : State) {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 4) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 4 (seeReset t) :=
  LineCert.siteReg_of (inv := invF) hS4 (words 4) B.H hbt

omit hP hClean hDraws in
theorem site_5 (t : State) {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 5) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 5 (seeReset t) :=
  LineCert.siteReg_of (inv := invF) hS4 (words 5) B.H hbt

omit hP hClean hDraws in
theorem site_6 (t : State) {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 6) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 6 (seeReset t) :=
  LineCert.siteReg_of (inv := invF) hS4 (words 6) B.H hbt

omit hP hClean hDraws in
theorem site_9 (t : State) {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 9) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 9 (seeReset t) :=
  LineCert.siteReg_of (inv := invF) hS4 (words 9) B.H hbt

omit hP hClean hDraws in
theorem site_12 (t : State) {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 12) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 12 (seeReset t) :=
  LineCert.siteReg_of (inv := invF) hS4 (words 12) B.H hbt

omit hP hClean hDraws in
theorem site_13 (t : State) {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 13) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 13 (seeReset t) :=
  LineCert.siteReg_of (inv := invF) hS4 (words 13) B.H hbt

omit hP hClean hDraws in
theorem site_7 (t : State) {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 7) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 7 (seeReset t) :=
  Step.siteBcond_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words 7) B.H hbt

omit hP hClean hDraws in
theorem site_10 (t : State) {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 10) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 10 (seeReset t) :=
  Step.siteBcond_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words 10) B.H hbt

omit hP hClean hDraws in
theorem site_18 (e : Ent) (s0 t : State) (hI : Inv e s0 18 t) (hret : e.g0[30].toNat < 2 ^ 55)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 18) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 18 (seeReset t) := by
  refine Step.siteRet_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words 18) B.H hbt ?_
  show (t.regs.gpr[30]).toNat < 2 ^ 55
  rw [hI.gpr, show (e.gAt 18)[30] = (e.gAt 19)[30] from rfl, e.g19_hi 30 (by omega) (by omega)]
  exact hret

omit hP hClean hDraws in
theorem site_1 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 1 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 1) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 1 (seeReset t) := by
  have := hok.spAl
  have := hok.spLo
  have hva : KitStore.storeVAB 31#5 16#64 (seeReset t).regs = e.sp - 16#64 := by
    unfold KitStore.storeVAB
    rw [base31 hI (by decide) (by decide)]
    bv_omega
  refine Step.siteStoreUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words 1) _ 64 31#5
    16#64 B.H hbt hI.rdd (fun _ => spA_mid hok hI (by decide) (by decide)) (fun i hi => ?_)
    ?_ (by rw [dbytes64]; decide) ?_
  · rw [hva]
    exact hI.wr (e.sp - 16#64, 8) (by simp only [Ent.stores, List.mem_cons, true_or, or_true]) i
      (by rw [dbytes64] at hi; exact hi)
  · rw [hva, dbytes64]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    bv_omega
  · rw [hva, dbytes64]
    bv_omega

omit hP hClean hDraws in
theorem site_14 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 14 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 14) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 14 (seeReset t) := by
  have := hok.room
  have := hok.aLo
  have hva : KitStore.storeVAB 9#5 24#64 (seeReset t).regs = e.a + e.n + 24#64 := by
    unfold KitStore.storeVAB
    rw [Step.baseVal_rd64 (by decide)]
    show (seeReset t).regs.gpr[9] + 24#64 = _
    rw [show (seeReset t).regs.gpr = t.regs.gpr from rfl, hI.gpr, e.g14_9]
  refine Step.siteStoreUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words 14) _ 8 9#5
    24#64 B.H hbt hI.rdd (fun h => absurd h (by decide)) (fun i hi => ?_)
    ?_ (by rw [dbytes8]; decide) ?_
  · rw [hva]
    exact hI.wr (e.a + e.n + 24#64, 1) (by simp only [Ent.stores, List.mem_cons, true_or, or_true])
      i (by rw [dbytes8] at hi; exact hi)
  · rw [hva, dbytes8]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp [Nat.mod_one]
  · rw [hva, dbytes8]
    bv_omega

omit hP hClean hDraws in
theorem site_15 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 15 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 15) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 15 (seeReset t) := by
  have := hok.aAl
  have := hok.aLo
  have hva : KitStore.storeVAB 0#5 8#64 (seeReset t).regs = e.a + 8#64 := by
    unfold KitStore.storeVAB
    rw [base0 hI (by decide)]
  refine Step.siteStoreUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words 15) _ 64 0#5
    8#64 B.H hbt hI.rdd (fun h => absurd h (by decide)) (fun i hi => ?_)
    ?_ (by rw [dbytes64]; decide) ?_
  · rw [hva]
    exact hI.wr (e.a + 8#64, 8) (by simp only [Ent.stores, List.mem_cons, true_or, or_true]) i
      (by rw [dbytes64] at hi; exact hi)
  · rw [hva, dbytes64]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    bv_omega
  · rw [hva, dbytes64]
    bv_omega

end HM
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
