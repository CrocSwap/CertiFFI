/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CodeFetchView
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
public import IsaWitness.Release.Export.SvebSiteFrameFacts
public import CertiFFI.Card.Rules.Release.Export.LineCert.Defs
public import IsaWitness.Release.Export.TwoRunCardNoRetryG
public import IsaWitness.Release.Export.CardBlArm
public import IsaWitness.Release.Export.SvebRetArm
public import IsaWitness.Release.Export.DrawsPure
/-!
# `Release.Export.LineCert.Progress`: progress at every PC of any straight-line line

the example’s `Progress.progress` with the per-index arm as a hypothesis (`harm`: the site at `k`
gives the word's `FormRunOkAt`) and the per-word `NonRaiserWord` facts (`hnr`, decided per word at
instance time). Per-kind arms from the generic sites: `armRet` (`siteRet` → `ret_arm`), `armBl`
(`siteBl` → `CardBlArm.blArm`). Register forms use `CardRegArm.regArm` with the form's shape data;
LDPs use `SvebD2Arms.ldp_arm` with the card's LDP site (both generated per instance).
-/
open IsaWitness.Release.Export.CardCycle (FormRunOkAt)
open IsaWitness.Release.Export.CardNoRetry (NonRaiserWord)
open IsaWitness.Release.Export.CardNoRetryG (progress_of_codeG)
@[expose] public section
open IsaWitness.Release.Export.CardCycle
open IsaWitness.Release.Export.CardNoRetry
open IsaWitness.Release.Export.CardNoRetryG
open IsaWitness.Release.Export.KitBranch
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.Release.Export.CardCycle
open IsaWitness.Release.Export.CardNoRetry IsaWitness.Release.Export.CardNoRetryG
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CertiFFI.Card.Rules.Release.Export.LineCert

section Arms
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts]
  [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}

/-- **RET arm** from the generic RET site (`ret_arm`; the X30 bound is not needed here). -/
theorem armRet {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (w : BitVec 32) (hcf : classifyForm w = some IsaWitness.Forms.Impl.Forms.Branch.RET.form)
    (x : IsaWitness.Forms.Impl.Forms.Branch.RET.Fields)
    (hx : IsaWitness.Forms.Impl.Forms.Branch.RET.encode x = w) (hs : siteRet w u) :
    FormRunOkAt real inv u w :=
  IsaWitness.Release.Export.SvebM1b.ret_arm I hI H w hcf x hx hs.1

/-- **BL arm** from the generic BL site (`CardBlArm.blArm` at the canonical inventory). -/
theorem armBl [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (w : BitVec 32) (hcf : classifyForm w = some IsaWitness.Forms.Impl.Forms.Branch.BL.form)
    (x : BitVec 26) (hx : IsaWitness.Forms.Impl.Forms.Branch.BL.encode x = w)
    (hs : siteBl w u) : FormRunOkAt real inv u w :=
  IsaWitness.Release.Export.KitBranch.blArm I hI H.invCanon hS4 H w hcf x hx
    (fun sF sX drawn reach s' hs' => hs sX ⟨sF, drawn, reach⟩ s' hs')

end Arms

section Prog
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
variable
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
variable [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
variable [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]

/-- **Progress at every line PC** under `QuietPend`, any line `words 0 … words (n-1)` at `base`
whose exit `ret` is outside the line: per index, the site gives the word's arm (`harm`) and the
word is a non-raiser (`hnr`). -/
theorem progress (words : Nat → BitVec 32) (n : Nat) (Site : Nat → State → Prop)
    (Regs : Nat → Vector (BitVec 64) 31 → Prop) (base ret : BitVec 64)
    (Fin : State → Prop) (hout : ¬ InLine base n ret)
    (harm : ∀ k, k < n → ∀ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc → Site k u →
      FormRunOkAt real inv u (words k))
    (hnr : ∀ k, k < n → NonRaiserWord (words k) = true) :
    StepProgG (UserCycle real inv)
      (LineI base n ret (Inv I hI (real := real) inv words Site Regs) Fin)
      (InLine base n) (fun s => QuietPend s.regs) := by
  intro pc s hin _ hR hq
  refine hR.elim (fun h => ?_) (fun h => absurd (h.1 ▸ hin) hout)
  obtain ⟨k, hk, -, -, hready⟩ := h
  obtain ⟨c0, acc, H, hcs, hWR, hRS, -, -, hsite, -, -, -, -, hw, hal, -⟩ := hready
  have hIn : IsaWitness.Std.Translate.InScope (seeReset s) (seeReset s).regs._PC acc c0 := by
    cases H.tr <;> assumption
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset s) :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, hal, H.ready.cfg.debugOff.mdscr.1,
      ⟨acc, c0, H.hacc, hIn⟩⟩
  exact progress_of_codeG I hI H hcs hWR hRS hq (words k) hw sc
    (harm k hk _ c0 acc H hsite) (hnr k hk)

end Prog
end CertiFFI.Card.Rules.Release.Export.LineCert
