/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Site.Sites
public import CertiFFI.Card.Walk.Site.Sites2
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.LdrRegLine
public import CertiFFI.Card.Walk.Site.Load
/-!
# `Walk.Site.SitesC3`: branch, pair-store and indexed-load guards (D2309)

`siteCbz_of`, `siteBl_of` (as `siteBcond_of`); `siteStpOff_of_view` (as `siteStpPre_of_view`);
`siteLoadR_of_view` (as `siteLoadUB_of_view`, at `X[Rn] + regOff Rm ext sh`).
-/
open IsaWitness.Release.Export.SvebM1b (site_bti)
open IsaWitness.Release.Export.Walk (BranchOk)
open IsaWitness.Release.Export.Walk.Site (baseVal_rd64 ldr_readReadyN)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp site_mem site_view)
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
open KitLoadReg (regOff)
set_option linter.unusedSectionVars false
set_option autoImplicit false

section SitesC3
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
theorem siteCbz_of {canon : InventoryWitnesses} {u : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (w : BitVec 32) (H : S3HypFullG canon inv u c acc)
    (hbt : BranchOk u) : siteCbz w u := by
  rintro s0 ⟨sF, drawn, reach⟩ s' hs'
  have h := site_bti hS4 IsaWitness.Forms.Impl.Forms.Branch.CBZ.form.seeIndex H reach hbt
  have e : btiFault s' = btiFault { s0 with regs := (Register.SEE.set
      IsaWitness.Forms.Impl.Forms.Branch.CBZ.form.seeIndex s0.regs) } := by
    simp only [btiFault, hs']
  rw [e]
  exact h

omit hP hClean hDraws in
/-- **A `B.cond` site from `BTYPE = 0`.** -/
theorem siteBl_of {canon : InventoryWitnesses} {u : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (w : BitVec 32) (H : S3HypFullG canon inv u c acc)
    (hbt : BranchOk u) : LineCert.siteBl w u := by
  rintro s0 ⟨sF, drawn, reach⟩ s' hs'
  have h := site_bti hS4 IsaWitness.Forms.Impl.Forms.Branch.BL.form.seeIndex H reach hbt
  have e : btiFault s' = btiFault { s0 with regs := (Register.SEE.set
      IsaWitness.Forms.Impl.Forms.Branch.BL.form.seeIndex s0.regs) } := by
    simp only [btiFault, hs']
  rw [e]
  exact h

omit hP hClean hDraws in
/-- **An `STP` signed-offset site from its view facts**, any base. -/
theorem siteStpOff_of_view {canon : InventoryWitnesses} {u : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (w : BitVec 32)
    (x : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.Fields)
    (H : S3HypFullG canon inv u c acc) (hbt : BranchOk u)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u)
    (hspA : x.Rn.toNat = 31 →
      (u.regs.SP_EL0 != ArmFull.Functions.Align_bits u.regs.SP_EL0 16) = false)
    (hw : ∀ i < 16, (el0Write? u (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn u.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x + BitVec.ofNat 64 i)).isSome)
    (hal : isAligned (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn u.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x) 16 = true)
    (hlow : (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn u.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x).toNat + 16 ≤ 2 ^ 55) :
    siteStpOff w x u := by
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  rintro s0 ⟨sF, drawn, reach⟩
  have hsp : s0.regs.SP_EL0 = u.regs.SP_EL0 :=
    (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
  obtain ⟨-, -, -, hbe, hlse⟩ :=
    site_mem IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.form.seeIndex H reach
  refine ⟨site_bti hS4 _ H reach hbt, fun h31 => ?_, hlse, hbe, fun st D hr hm => ?_⟩
  · unfold IsaWitness.Forms.Impl.LdstKit.spBad
    rw [show (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.form.seeIndex
      s0.regs).SP_EL0 = s0.regs.SP_EL0 from rfl, hsp, hspA h31, Bool.and_false]
  · obtain ⟨-, -, hg⟩ := site_view hCL hS4 H reach sep hr hm
    have hspt : st.regs.SP_EL0 = u.regs.SP_EL0 := by rw [hr]; exact hsp
    have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn st.regs = IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn u.regs :=
      IsaWitness.Release.Export.KitLdpPost.baseVal_congr x.Rn hg hspt
    have h16 : IsaWitness.Forms.Impl.LdstKit.pbytes2 64 = 16 := by decide
    rw [hbase, h16]
    refine ⟨store_writeReady_af hCL hS4 H reach hr hm hw hal (by decide) (pair := true)
      (fun _ => Or.inr rfl) hlow _ D, ?_,
      IsaWitness.Std.Mem.Store.inQuantity16_of_aligned (by decide) hal⟩
    unfold isAligned at hal ⊢
    simp only [beq_iff_eq] at hal ⊢
    omega

omit hP hClean hDraws in
/-- **A register-offset load site from its view facts** (`Rn`, `Rm` not `SP`/`ZR`). -/
theorem siteLoadR_of_view {canon : InventoryWitnesses} {u : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (w : BitVec 32) (see : Int) (dsz : Nat) (Rn Rm : BitVec 5)
    (ext : ExtendType) (sh : Nat) (hRn : Rn.toNat ≠ 31) (hRm : Rm.toNat ≠ 31)
    (H : S3HypFullG canon inv u c acc) (hbt : BranchOk u)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u)
    (size : IsaWitness.Forms.Impl.LdstKit.dbytes dsz = 1 ∨
      IsaWitness.Forms.Impl.LdstKit.dbytes dsz = 2 ∨ IsaWitness.Forms.Impl.LdstKit.dbytes dsz = 4 ∨
      IsaWitness.Forms.Impl.LdstKit.dbytes dsz = 8 ∨ IsaWitness.Forms.Impl.LdstKit.dbytes dsz = 16)
    (hb : ∀ i < IsaWitness.Forms.Impl.LdstKit.dbytes dsz,
      (el0ReadByte? u ((IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn u.regs + regOff Rm ext sh
          u.regs) + BitVec.ofNat 64 i)).isSome)
    (hn : ∀ i < IsaWitness.Forms.Impl.LdstKit.dbytes dsz,
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf u
          ((IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn u.regs + regOff Rm ext sh u.regs) +
              BitVec.ofNat 64 i))
    (hlow : (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn u.regs + regOff Rm ext sh
        u.regs).toNat + IsaWitness.Forms.Impl.LdstKit.dbytes dsz ≤ 2 ^ 55) :
    siteLoadR w see dsz Rn Rm ext sh u := by
  rintro s0 ⟨sF, drawn, reach⟩
  have hsp : s0.regs.SP_EL0 = u.regs.SP_EL0 :=
    (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
  obtain ⟨-, -, hg⟩ := site_view hCL hS4 H reach sep
    (st := { s0 with regs := (Register.SEE.set see s0.regs) }) rfl rfl
  have hrd : ∀ R : BitVec 5, R.toNat ≠ 31 →
      IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 R s0.regs =
        IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 R u.regs := fun R hR => by
    rw [← baseVal_rd64 hR, ← baseVal_rd64 hR]
    exact IsaWitness.Release.Export.KitLdpPost.baseVal_congr R hg hsp
  have hbase : IsaWitness.Std.Forms.AddSubShift.rd64 Rn s0.regs + regOff Rm ext sh s0.regs =
      (IsaWitness.Std.Forms.AddSubShift.rd64 Rn u.regs + regOff Rm ext sh u.regs) := by
    unfold regOff
    have hrdStd : ∀ R : BitVec 5, R.toNat ≠ 31 →
        IsaWitness.Std.Forms.AddSubShift.rd64 R s0.regs =
          IsaWitness.Std.Forms.AddSubShift.rd64 R u.regs := hrd
    rw [hrdStd Rn hRn, hrdStd Rm hRm]
  refine ⟨site_bti hS4 _ H reach hbt, fun st D hr hm => ?_⟩
  rw [hbase]
  exact ldr_readReadyN hCL hS4 H reach sep hr hm size hb
    (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site hCL hS4 H reach hr hm
      (hn i hi)) hlow _ D

end SitesC3
end CertiFFI.Card.Walk.Site
