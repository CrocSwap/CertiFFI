/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Branch
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdstUB
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.WriteReadyViewAF
public import IsaWitness.Release.Export.SvebSiteFrameFacts
/-!
# `Walk.Site.Sites`: a trace's sites from view facts (D2309 C1)

The `Site k` of a fixed-trace callee at the cycle start `u` (`seeReset t` of the previous step),
from `BTYPE = 0` and what the trace invariant knows at `u`:
* `siteBcond_of`, `siteRet_of`: no BTI fault (`site_bti`); for `RET`, `X30 < 2^55`;
* `siteStoreUB_of_view`: a single store's site from EL0-writability of its bytes at `u`
  (`store_writeReady_af`), alignment, and the SP alignment for `Rn = 31`.
-/
open IsaWitness.Release.Export.SvebM1b (site_bti)
open IsaWitness.Release.Export.Walk (BranchOk)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp site_view)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
open IsaWitness.Std.Mem.Store CertiFFI.Card.Rules.Release.Export.WriteReadyViewAF IsaWitness.Std.Translate

namespace CertiFFI.Card.Walk.Site
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open IsaWitness.Release.Export
open CertiFFI.Card.Rules.Release.Export.LineCert
set_option linter.unusedSectionVars false
set_option autoImplicit false

section Sites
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
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
  (words : Nat → BitVec 32) (Site : Nat → State → Prop)

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

omit hP hClean hDraws in
/-- **A `B.cond` site from `BTYPE = 0`.** -/
theorem siteBcond_of {canon : InventoryWitnesses} {u : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (w : BitVec 32) (H : S3HypFullG canon inv u c acc)
    (hbt : BranchOk u) : siteBcond w u := by
  rintro s0 ⟨sF, drawn, reach⟩ s' hs'
  have h := site_bti hS4 IsaWitness.Forms.Impl.Forms.Branch.BCond.form.seeIndex H reach hbt
  have e : btiFault s' = btiFault { s0 with regs := (Register.SEE.set
      IsaWitness.Forms.Impl.Forms.Branch.BCond.form.seeIndex s0.regs) } := by
    simp only [btiFault, hs']
  rw [e]
  exact h

omit hP hClean hDraws in
/-- **A `RET` site from `BTYPE = 0`** and a low return address. -/
theorem siteRet_of {canon : InventoryWitnesses} {u : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (w : BitVec 32) (H : S3HypFullG canon inv u c acc)
    (hbt : BranchOk u) (hlow : (u.regs.gpr[30]).toNat < 2 ^ 55) :
    siteRet w u := by
  refine ⟨?_, hlow⟩
  rintro s0 ⟨sF, drawn, reach⟩ s' hs'
  have h := site_bti hS4 IsaWitness.Forms.Impl.Forms.Branch.RET.form.seeIndex H reach hbt
  have e : btiFault s' = btiFault { s0 with regs := (Register.SEE.set
      IsaWitness.Forms.Impl.Forms.Branch.RET.form.seeIndex s0.regs) } := by
    simp only [btiFault, hs']
  rw [e]
  exact h

omit hP hClean hDraws in
/-- **A single-store site from its view facts**, any base. -/
theorem siteStoreUB_of_view {canon : InventoryWitnesses} {u : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (w : BitVec 32) (see : Int) (dsz : Nat) (Rn : BitVec 5)
    (off : BitVec 64) (H : S3HypFullG canon inv u c acc) (hbt : BranchOk u)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u)
    (hspA : Rn.toNat = 31 →
      (u.regs.SP_EL0 != ArmFull.Functions.Align_bits u.regs.SP_EL0 16) = false)
    (hw : ∀ i < IsaWitness.Forms.Impl.LdstKit.dbytes dsz,
      (el0Write? u (IsaWitness.Release.Export.KitStore.storeVAB Rn off u.regs + BitVec.ofNat 64 i)).isSome)
    (hal : isAligned (IsaWitness.Release.Export.KitStore.storeVAB Rn off u.regs)
      (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) = true)
    (size : IsaWitness.Forms.Impl.LdstKit.dbytes dsz = 1 ∨
      IsaWitness.Forms.Impl.LdstKit.dbytes dsz = 2 ∨ IsaWitness.Forms.Impl.LdstKit.dbytes dsz = 4 ∨
      IsaWitness.Forms.Impl.LdstKit.dbytes dsz = 8 ∨ IsaWitness.Forms.Impl.LdstKit.dbytes dsz = 16)
    (hlow : (IsaWitness.Release.Export.KitStore.storeVAB Rn off u.regs).toNat + IsaWitness.Forms.Impl.LdstKit.dbytes dsz ≤
      2 ^ 55) :
    siteStoreUB w see dsz Rn off u := by
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  rintro s0 ⟨sF, drawn, reach⟩
  have hsp : s0.regs.SP_EL0 = u.regs.SP_EL0 :=
    (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
  refine ⟨site_bti hS4 _ H reach hbt, fun h31 => ?_, fun st D hr hm => ?_⟩
  · unfold IsaWitness.Forms.Impl.LdstKit.spBad
    rw [show (Register.SEE.set see s0.regs).SP_EL0 = s0.regs.SP_EL0 from rfl, hsp, hspA h31,
      Bool.and_false]
  · obtain ⟨-, -, hg⟩ := site_view hCL hS4 H reach sep hr hm
    have hspt : st.regs.SP_EL0 = u.regs.SP_EL0 := by rw [hr]; exact hsp
    have hva : IsaWitness.Release.Export.KitStore.storeVAB Rn off st.regs = IsaWitness.Release.Export.KitStore.storeVAB Rn off u.regs := by
      unfold IsaWitness.Release.Export.KitStore.storeVAB
      rw [IsaWitness.Release.Export.KitLdpPost.baseVal_congr Rn hg hspt]
    rw [hva]
    exact ⟨store_writeReady_af hCL hS4 H reach hr hm hw hal size (pair := false)
      (fun h => absurd h (by decide)) hlow _ D,
      hal⟩

end Sites
end CertiFFI.Card.Walk.Site
