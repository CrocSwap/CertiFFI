/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmRun
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmSee
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmFrame
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmLabels
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmPub

/-! # CT0Assembly (T6, O15): CT0LessThanBitC from CT0T6.ct0V_of_words at the card labels

`card_mid_step` / `card_mid_start` with `SecKept` discharged by `CT0SecKept.secKept` (launch-1). -/

@[expose] public section
set_option autoImplicit false

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Std.Release IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Step
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Assembly
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CT0Run CT0Scope CT0CenLocs
open CT0SecKept

section Mid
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
  [hSF : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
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
  [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real]

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws
set_option linter.unusedSectionVars false

/-! ## x30 at a related pair -/

omit hCL hS4 hP hClean hDraws in
theorem gpr_of_agree {ls : List Loc} {r r' : Regs} (h : Agree ls r r') {i : Fin 31}
    (hi : Loc.gpr i ∈ ls) : r'.gpr[i] = r.gpr[i] := by
  have e := congrArg (fun q : Regs => q.gpr[i]) (h _ hi)
  -- `Loc.copy (.gpr i)` by definitional reduction, not its equation lemma (whose statement
  -- carries `Loc.copy._proof_4`: C-card, boss D2450)
  have e' : (r'.gpr.set i r.gpr[i])[i] = r'.gpr[i] := e
  simp only [Fin.getElem_fin, Vector.getElem_set_self] at e'
  exact e'.symm

omit hCL hS4 hP hClean hDraws in
theorem ltbL_m {base pa pb : BitVec 64} {sec : Nat → Prop} {r0 : Regs} {g : BitVec 64} {k : Nat}
    (hk : k < 35) {s : State}
    (h : (CT0AsmRun.ltbL I hI (real := real) base pa pb sec r0 g k).sinv s) :
    (ltbM I hI (real := real) base pa pb sec r0 k).sinv s ∧ s.regs.gpr[30] = g := by
  simpa only [CT0AsmRun.ltbL, if_pos hk] using h

omit hCL hS4 hP hClean hDraws in
theorem ltbL_of {base pa pb : BitVec 64} {sec : Nat → Prop} {r0 : Regs} {g : BitVec 64} {k : Nat}
    (hk : k < 35) {s : State}
    (h : (ltbM I hI (real := real) base pa pb sec r0 k).sinv s ∧ s.regs.gpr[30] = g) :
    (CT0AsmRun.ltbL I hI (real := real) base pa pb sec r0 g k).sinv s := by
  simp only [CT0AsmRun.ltbL, if_pos hk]; exact h

omit hCL hS4 hP hClean hDraws in
theorem ltbM0_of {base pa pb : BitVec 64} {sec : Nat → Prop} {r0 : Regs} {s : State}
    (h : LtbScope base pa pb sec r0 0 s) (hE : CardEntryC I hI (real := real) base pa pb sec s) :
    (ltbM I hI (real := real) base pa pb sec r0 0).sinv s := by
  simp only [ltbM, ↓reduceIte]; exact ⟨h, hE⟩

variable [IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]

set_option maxRecDepth 100000 in
/-- **CT0 for the card's runs** (`CT0LessThanBitC`) from `CT0T6.ct0V_of_words` at the card's
labels: chain `ltbL (s.x30)`, decode `ltbD`, decode end `ltbESN`, words `words`, 35 cycles. -/
theorem ct0C (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs) :
    CT0LessThanBitC I hI (real := real) base pa pb sec r0 := by
  intro s s' t hs hE hE' _ hrun
  have hpa : pa.toNat % 8 = 0 := hE.2.2.2.1
  have hpb : pb.toNat % 8 = 0 := hE.2.2.2.2
  have h30 : s'.regs.gpr[30] = s.regs.gpr[30] :=
    gpr_of_agree (i := 30) hs.1.regs (show Loc.gpr 30 ∈ ltbPub 0 by decide +kernel)
  have hL0 : SLow (CT0AsmRun.ltbL I hI (real := real) base pa pb sec r0 s.regs.gpr[30] 0) s s' :=
    ⟨hs.1, ltbL_of I hI (by decide) ⟨ltbM0_of I hI hs.2.1 hE, rfl⟩,
      ltbL_of I hI (by decide) ⟨ltbM0_of I hI hs.2.2 hE', h30⟩⟩
  have hw := CT0AsmWords.words_dec base pa pb sec r0 real
  obtain ⟨-, hV⟩ := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6.ct0V_of_words (real := real)
    (inv := Words.invNoLs64) (L := CT0AsmRun.ltbL I hI (real := real) base pa pb sec r0
      s.regs.gpr[30]) (D := CT0AsmWords.ltbD base pa pb sec r0)
    (E := CT0WAluX.ltbESN base pa pb sec r0) (w := words) (N := 35)
    (fun k hk => (hw k hk).1) (fun k hk => (hw k hk).2)
    (fun k hk s s' h => CT0AsmSee.ltbD_see I hI (real := real) base pa pb sec r0 hpa hpb k hk s s'
      ⟨h.1, (ltbL_m I hI hk h.2.1).1, (ltbL_m I hI hk h.2.2).1⟩)
    (CT0AsmRun.ltbL_up I hI hCL hS4 hP hClean hDraws base pa pb sec r0 _)
    (CT0AsmRun.ltbL_prog I hI hCL hS4 hP hClean hDraws base pa pb sec r0 _)
    (fun _ _ => rfl)
    (fun k _ s s' h => CT0AsmLabels.ltbD_low I hI base pa pb sec r0 _ k s s' h)
    (fun _ _ _ => trivial)
    (fun k _ r hb => CT0AsmLabels.ltbD_inv base pa pb sec r0 k r hb)
    (CT0AsmCore.ltbD_core base pa pb sec r0)
    (CT0AsmCore.ltbESN_end base pa pb sec r0)
    (CT0AsmFrame.ltbD_frR)
    (CT0AsmFrame.ltbD_frF)
    (fun k _ s s' h => CT0AsmLabels.ltbD_walk base pa pb sec r0 k s s' h)
    (fun k _ => CT0AsmPub.ltbPub_pc k)
    (fun k _ => CT0AsmPub.ltbPub_ok k)
    (fun k _ => CT0AsmPub.ltbPub_ok (k + 1))
    (fun k _ => CT0AsmPub.ltbPub_ctl k)
    (fun k _ => CT0AsmPub.ltbPub_bound k)
    (fun k _ => CT0AsmPub.ltbPub_bound k)

  obtain ⟨t', hrun', hobs, hL⟩ := hV s s' t hL0 hrun
  have e1 : t.regs._PC = s.regs.gpr[30] := by
    have h := hL.2.1
    simpa only [CT0AsmRun.ltbL, Nat.lt_irrefl, ↓reduceIte] using h
  have e2 : t'.regs._PC = s.regs.gpr[30] := by
    have h := hL.2.2
    simpa only [CT0AsmRun.ltbL, Nat.lt_irrefl, ↓reduceIte] using h
  exact ⟨t', hrun', hobs, e1, e2.trans e1.symm, hL.1.regs, hL.1.choice, hL.1.occ, hL.1.mem,
    trivial, trivial⟩

end Mid

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Assembly
