/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HS2
/-!
# `Release.TwoRun.CalleeSummary.Push.HS3`: the push trace's `LDP` sites (D2309 C1)

`Site 3` (`ldp x8, x9, [x0, #8]`: the size and capacity) and `Site 17`
(`ldp x29, x30, [sp], #32`: the saved frame pair) at `seeReset t`, by `siteLdpB_of_view` and
`siteLdpPost_of_view` from the trace's view (`rdN`/`rdC`, `rdFP`).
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

omit hP hClean hDraws in
theorem site_3 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 3 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 3) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 3 (seeReset t) := by
  have := hok.aAl
  have := hok.aLo
  show siteLdpB (words 3) xLdp
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 0#5 (seeReset t).regs + 8#64))
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 0#5 (seeReset t).regs + 16#64)) (seeReset t)
  rw [rdv_n hok hI (by decide), rdv_c hok hI (by decide)]
  have hoff : KitLdpPost.baseVal xLdp.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset xLdp = e.a + 8#64 := by
    rw [show xLdp.Rn = 0#5 from rfl, base0 hI (by decide),
      show IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset xLdp = 8#64 by decide]
  refine CertiFFI.Card.Rules.Release.Export.LineCert.siteLdpB_of_view (inv := invF) (hCL := hCL)
    (hS4 := hS4) xLdp e.n e.c (words 3) B.H hbt (fun h => absurd h (by decide))
    ⟨hI.rdd, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [hoff, pair16_le]
    rcases Nat.lt_or_ge i 8 with h | h
    · rw [rdN hok hI (by decide) i h, le_app_lo _ _ i h]
    · obtain ⟨j, rfl⟩ : ∃ j, i = 8 + j := ⟨i - 8, by omega⟩
      have ha : e.a + 8#64 + BitVec.ofNat 64 (8 + j) = e.a + 16#64 + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [ha, rdC hok hI (by decide) j (by omega), le_app_hi _ _ j (by omega)]
  · rw [hoff]
    exact hI.nl (e.a + 8#64, 16) (by simp only [Ent.loads, List.mem_cons, true_or]) i hi
  · rw [hoff]
    bv_omega

omit hP hClean hDraws in
theorem site_17 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 17 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 17) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 17 (seeReset t) := by
  have := hok.spAl
  have := hok.spLo
  show siteLdpPost (words 17) xLdpPost
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs))
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs + 8#64)) (seeReset t)
  rw [rdv_fp hok hI, rdv_lr hok hI]
  have hb : KitLdpPost.baseVal xLdpPost.Rn (seeReset t).regs = e.sp - 32#64 :=
    base31 hI (by decide) (by decide)
  refine CertiFFI.Card.Rules.Release.Export.LineCert.siteLdpPost_of_view (inv := invF) (hCL := hCL)
    (hS4 := hS4) xLdpPost e.g0[29] e.g0[30] (words 17) B.H hbt
    (fun _ => spA_mid hok hI (by decide) (by decide)) ⟨hI.rdd, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [hb, pair16_le]
    exact rdFP hok hI (by decide) i hi
  · rw [hb]
    exact hI.nl (e.sp - 32#64, 16) (by simp only [Ent.loads, List.mem_cons, true_or, or_true]) i hi
  · rw [hb]
    bv_omega

end HM
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
