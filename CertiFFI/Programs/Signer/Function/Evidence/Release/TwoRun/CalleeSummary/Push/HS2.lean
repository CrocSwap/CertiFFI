/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HS
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HM4
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdstUView
/-!
# `Release.TwoRun.CalleeSummary.Push.HS2`: the push trace's load sites (D2309 C1)

`Site j (seeReset t)` at the load steps `3` (`ldp x8, x9, [x0, #8]`), `8` (`ldr w8, [x0]`),
`11` (`ldr x8, [x0, #8]`), `16` (`ldr x19, [sp, #16]`) and `17` (`ldp x29, x30, [sp], #32`): the
bytes are read from the trace's EL0 view (`Inv.view`, `Ent.Ok`'s header bytes, the saved frame),
the sources are Normal leaves (`Inv.nl`), and the values are the site's (`ldVal`, `rdv`).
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

omit hCL hS4 hP hClean hDraws in
theorem rdRc {e : Ent} {s0 s : State} {k : Nat} (hok : e.Ok) (hI : Inv e s0 k s) (hk : k ≤ 15)
    (j : Nat) (hj : j < 4) :
    el0ReadByte? (seeReset s) (e.a + BitVec.ofNat 64 j) = some (Ent.le e.rc j) := by
  rw [hI.rdHdr hok hk j (by omega)]
  exact hok.vRc j hj

omit hCL hS4 hP hClean hDraws in
theorem rdN {e : Ent} {s0 s : State} {k : Nat} (hok : e.Ok) (hI : Inv e s0 k s) (hk : k ≤ 15)
    (j : Nat) (hj : j < 8) :
    el0ReadByte? (seeReset s) (e.a + 8#64 + BitVec.ofNat 64 j) = some (Ent.le e.n j) := by
  have h8 : (8#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (8 + j) := by
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  rw [BitVec.add_assoc, h8, hI.rdHdr hok hk (8 + j) (by omega), ← h8, ← BitVec.add_assoc]
  exact hok.vN j hj

omit hCL hS4 hP hClean hDraws in
theorem rdC {e : Ent} {s0 s : State} {k : Nat} (hok : e.Ok) (hI : Inv e s0 k s) (hk : k ≤ 15)
    (j : Nat) (hj : j < 8) :
    el0ReadByte? (seeReset s) (e.a + 16#64 + BitVec.ofNat 64 j) = some (Ent.le e.c j) := by
  have h16 : (16#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (16 + j) := by
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  rw [BitVec.add_assoc, h16, hI.rdHdr hok hk (16 + j) (by omega), ← h16, ← BitVec.add_assoc]
  exact hok.vC j hj

omit hCL hS4 hP hClean hDraws in
theorem rdX19 {e : Ent} {s0 s : State} {k : Nat} (hok : e.Ok) (hI : Inv e s0 k s) (hk : 2 ≤ k)
    (j : Nat) (hj : j < 8) :
    el0ReadByte? (seeReset s) (e.sp - 16#64 + BitVec.ofNat 64 j) = some (Ent.le e.g0[19] j) := by
  have := hok.spLo
  rw [hI.view _ (KitMem.Untagged.of_lt ?_), e.viewAt_x19 hok k j hk hj]
  rw [BitVec.toNat_add, BitVec.toNat_sub]
  simp
  omega

omit hCL hS4 hP hClean hDraws in
theorem rdFP {e : Ent} {s0 s : State} {k : Nat} (hok : e.Ok) (hI : Inv e s0 k s) (hk : 1 ≤ k)
    (j : Nat) (hj : j < 16) :
    el0ReadByte? (seeReset s) (e.sp - 32#64 + BitVec.ofNat 64 j) =
      some (Ent.le (e.g0[30] ++ e.g0[29]) j) := by
  have := hok.spLo
  rw [hI.view _ (KitMem.Untagged.of_lt ?_), e.viewAt_fp hok k j hk hj]
  rw [BitVec.toNat_add, BitVec.toNat_sub]
  simp
  omega

omit hCL hS4 hP hClean hDraws in
theorem pair16_le (lo hi : BitVec 64) (i : Nat) :
    (SvebM1b.pair16 lo hi).extractLsb' (8 * i) 8 = Ent.le (hi ++ lo) i := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [SvebM1b.pair16, Ent.le, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, hb,
    decide_true, Bool.true_and]

omit hP hClean hDraws in
theorem site_8 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 8 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 8) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 8 (seeReset t) := by
  have := hok.aAl
  have := hok.aLo
  have hb0 := base0 hI (by decide)
  have h4 : IsaWitness.Forms.Impl.LdstKit.dbytes 32 = 4 := by decide
  refine ⟨Step.siteLoadUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words 8) _ 32 0#5 0#64
    B.H hbt hI.rdd (fun h => absurd h (by decide)) (by rw [h4]; decide) (fun i hi => ?_)
    (fun i hi => ?_) ?_, ?_⟩
  · rw [hb0, BitVec.add_zero, rdRc hok hI (by decide) i (by rw [h4] at hi; exact hi)]
    rfl
  · rw [hb0, BitVec.add_zero]
    exact hI.nl (e.a, 4) (by simp only [Ent.loads, List.mem_cons, true_or, or_true]) i
      (by rw [h4] at hi; exact hi)
  · rw [hb0, h4]
    bv_omega
  · show loadBindsB (words 8) _ 32 32 false 0#5 0#64 (ldVal 4 0#5 0#64 (seeReset t)) (seeReset t)
    rw [ldVal8 hok hI]
    have hal : IsaWitness.Std.Mem.Store.isAligned
        (KitLdpPost.baseVal 0#5 (seeReset t).regs + 0#64) 4 = true := by
      rw [hb0, BitVec.add_zero]
      unfold IsaWitness.Std.Mem.Store.isAligned
      simp only [beq_iff_eq]
      omega
    exact CertiFFI.Card.Rules.Release.Export.LineCert.loadBindsB_of_view_w (inv := invF) hCL hS4 B.H
      hI.rdd (words 8) _ 0#5 0#64 e.rc hal
      (fun i hi => by rw [hb0, BitVec.add_zero]; exact rdRc hok hI (by decide) i hi)

omit hP hClean hDraws in
theorem site_11 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 11 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 11) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 11 (seeReset t) := by
  have := hok.aAl
  have := hok.aLo
  have hb0 := base0 hI (by decide)
  refine ⟨Step.siteLoadUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words 11) _ 64 0#5
    8#64 B.H hbt hI.rdd (fun h => absurd h (by decide)) (by rw [dbytes64]; decide)
    (fun i hi => ?_) (fun i hi => ?_) ?_, ?_⟩
  · rw [hb0, rdN hok hI (by decide) i (by rw [dbytes64] at hi; exact hi)]
    rfl
  · rw [hb0]
    exact hI.nl (e.a + 8#64, 8) (by simp only [Ent.loads, List.mem_cons, true_or, or_true]) i
      (by rw [dbytes64] at hi; exact hi)
  · rw [hb0, dbytes64]
    bv_omega
  · show loadBindsB (words 11) _ 64 64 false 0#5 8#64 (ldVal 8 0#5 8#64 (seeReset t))
      (seeReset t)
    rw [ldVal11 hok hI]
    have hal : IsaWitness.Std.Mem.Store.isAligned
        (KitLdpPost.baseVal 0#5 (seeReset t).regs + 8#64) 8 = true := by
      rw [hb0]
      unfold IsaWitness.Std.Mem.Store.isAligned
      simp only [beq_iff_eq]
      bv_omega
    exact CertiFFI.Card.Rules.Release.Export.LineCert.loadBindsB_of_view (inv := invF) hCL hS4 B.H
      hI.rdd (words 11) _ 0#5 8#64 e.n hal
      (fun i hi => by rw [hb0]; exact rdN hok hI (by decide) i hi)

omit hP hClean hDraws in
theorem site_16 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 16 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 16) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 16 (seeReset t) := by
  have := hok.spAl
  have := hok.spLo
  have hb : KitLdpPost.baseVal 31#5 (seeReset t).regs + 16#64 = e.sp - 16#64 := by
    rw [base31 hI (by decide) (by decide)]
    bv_omega
  refine ⟨Step.siteLoadUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words 16) _ 64 31#5
    16#64 B.H hbt hI.rdd (fun _ => spA_mid hok hI (by decide) (by decide))
    (by rw [dbytes64]; decide) (fun i hi => ?_) (fun i hi => ?_) ?_, ?_⟩
  · rw [hb, rdX19 hok hI (by decide) i (by rw [dbytes64] at hi; exact hi)]
    rfl
  · rw [hb]
    exact hI.nl (e.sp - 16#64, 8) (by simp only [Ent.loads, List.mem_cons, true_or, or_true]) i
      (by rw [dbytes64] at hi; exact hi)
  · rw [hb, dbytes64]
    bv_omega
  · show loadBindsB (words 16) _ 64 64 false 31#5 16#64 (ldVal 8 31#5 16#64 (seeReset t))
      (seeReset t)
    rw [ldVal16 hok hI]
    have hal : IsaWitness.Std.Mem.Store.isAligned
        (KitLdpPost.baseVal 31#5 (seeReset t).regs + 16#64) 8 = true := by
      rw [hb]
      unfold IsaWitness.Std.Mem.Store.isAligned
      simp only [beq_iff_eq]
      bv_omega
    exact CertiFFI.Card.Rules.Release.Export.LineCert.loadBindsB_of_view (inv := invF) hCL hS4 B.H
      hI.rdd (words 16) _ 31#5 16#64 e.g0[19] hal
      (fun i hi => by rw [hb]; exact rdX19 hok hI (by decide) i hi)

end HM
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
