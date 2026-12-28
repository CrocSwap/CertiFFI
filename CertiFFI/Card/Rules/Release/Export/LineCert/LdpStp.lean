/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStpDefs
public import CertiFFI.Card.Rules.Release.Export.LineCert.Defs
public import IsaWitness.Release.Export.SvebD2Arms
public import IsaWitness.Release.Export.DrawsPure
public import IsaWitness.Release.Export.CardMemArm
public import IsaWitness.Release.Export.KitLdpPostGpr
public import IsaWitness.Release.Export.KitLdpSp
public import CertiFFI.Card.Rules.Release.Export.KitStpGpr
public import CertiFFI.Card.Rules.Release.Export.LineCert.Ldp
public import CertiFFI.Card.Rules.Release.Export.ReadReadyViewTc
/-!
# `Release.Export.LineCert.LdpStp`: the 64-bit pair words with writeback or an SP base

D2286 Ph1.4. Lines of `ldp Xt, Xt2, [Xn|SP], #imm` (post-index), `ldp Xt, Xt2, [Xn|SP, #imm]`
(offset, any base: `LineCert.Ldp` is the `Rn ≠ 31` case), `stp Xt, Xt2, [Xn|SP, #imm]!`
(pre-index) and `stp Xt, Xt2, [Xn|SP, #imm]` (offset), 64-bit, no overlap. The base is
`KitLdpPost.baseVal Rn` (`SP_EL0` for `Rn = 31`); the site adds the SP alignment check.

* `siteLdpPost`, `siteLdpB`, `siteStpPre`, `siteStpOff`: the site facts (the kit hypotheses at
  every reach state: no BTI / SP-alignment fault, LSE2, little-endian, the pair read value or the
  ready, aligned, single-copy-atomic pair write);
* `ldpPostStep`, `ldpStepB`, `stpPreStep`, `stpOffStep`: one user cycle from `Ready k`
  (`KitLdpPost.ldpPost_gpr`, `KitLdpSp.ldp_gprB`, `KitStp.stpPre_gpr`, `stpOff_gpr`): PC + 4, the
  GPRs and `SP_EL0` (writeback), and for the stores the planned 16-byte write and `t.mem`;
* `armLdpPost`, `armLdpB`, `armStpPre`, `armStpOff`: the progress arms (`CardMemArm`);
* `siteLdpPost_of_view`, `siteLdpB_of_view`: the load sites from the view facts of the
  16 bytes read (`LineCert.LdpView`), as `siteLdp_of_view`.
-/
open IsaWitness.Release.Export.SvebM1b (kit_hend_of ldp_readReady ldp_value_of_view site_bti)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp site_mem site_view)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std.Mem.Store
open IsaWitness.Forms.Impl

namespace CertiFFI.Card.Rules.Release.Export.LineCert
open IsaWitness.Release IsaWitness.Release.Export
set_option linter.unusedSectionVars false
set_option autoImplicit false

section LdpStp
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

/-- **The LDP post-index step** at index `k`: PC + 4, `Rt := lo`, `Rt2 := hi`, then the base
written back (`Xn := base + imm`, resp. `SP_EL0` for `Rn = 31`). -/
theorem ldpPostStep (k : Nat) (x : Forms.LoadStore.LdpPost.Fields) (lo hi : BitVec 64)
    (s t : State)
    (hcf : classifyForm (words k) = some Forms.LoadStore.LdpPost.form)
    (hx : Forms.LoadStore.LdpPost.encode x = words k)
    (hsf : x.sf = 1#1) (hwb : Forms.LoadStore.LdpPost.ovWB x = false)
    (hne : Forms.LoadStore.LdpPost.ovLDP x = false)
    (hRt : x.Rt.toNat ≠ 31) (hRt2 : x.Rt2.toNat ≠ 31)
    (hsl : ∀ u, Site k u → siteLdpPost (words k) x lo hi u)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = (if x.Rn.toNat = 31 then
          (s.regs.gpr.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi
        else ((s.regs.gpr.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi).setIfInBounds
          x.Rn.toNat (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + Forms.LoadStore.LdpPost.offset x)) ∧
      t.regs.SP_EL0 = (if x.Rn.toNat = 31 then
          IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + Forms.LoadStore.LdpPost.offset x
        else s.regs.SP_EL0) := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hpc, hg, hsp⟩ :=
    IsaWitness.Release.Export.KitLdpPost.ldpPost_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf hcf x hx hsf hwb hne
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hRt hRt2 lo hi (hsl _ hsite) hend
  exact ⟨hpc, hg, hsp⟩

/-- **The LDP offset step** at index `k`, any base: PC + 4, `Rt := lo`, `Rt2 := hi`. -/
theorem ldpStepB (k : Nat) (x : Forms.LoadStore.LdpOffset.Fields) (lo hi : BitVec 64)
    (s t : State)
    (hcf : classifyForm (words k) = some Forms.LoadStore.LdpOffset.form)
    (hx : Forms.LoadStore.LdpOffset.encode x = words k)
    (hsf : x.sf = 1#1) (hne : Forms.LoadStore.LdpOffset.ovLDP x = false)
    (hRt : x.Rt.toNat ≠ 31) (hRt2 : x.Rt2.toNat ≠ 31)
    (hsl : ∀ u, Site k u → siteLdpB (words k) x lo hi u)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = (s.regs.gpr.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hpc, hg⟩ :=
    IsaWitness.Release.Export.KitLdpSp.ldp_gprB I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf hcf x hx hsf hne
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hRt hRt2 lo hi (hsl _ hsite) hend
  exact ⟨hpc, hg⟩

/-- **The STP pre-index step** at index `k`: the planned 16-byte write of `Xt`, `Xt2` at
`base + imm` is `t`'s memory; PC + 4, the base written back. -/
theorem stpPreStep
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    (k : Nat) (x : Forms.LoadStore.StpPre.Fields) (s t : State)
    (hcf : classifyForm (words k) = some Forms.LoadStore.StpPre.form)
    (hx : Forms.LoadStore.StpPre.encode x = words k)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpPre.ovST x = false)
    (hsl : ∀ u, Site k u → siteStpPre (words k) x u)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    (∃ (st t1 : State),
      IsaWitness.Release.Export.KitMem.PlannedWritePost st (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + Forms.LoadStore.StpPre.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt s.regs)
          (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt2 s.regs)) t1 ∧ t.mem = t1.mem) ∧
      t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = (if x.Rn.toNat ≠ 31 then s.regs.gpr.setIfInBounds x.Rn.toNat
          (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + Forms.LoadStore.StpPre.offset x) else s.regs.gpr) ∧
      t.regs.SP_EL0 = (if x.Rn.toNat = 31 then
          IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + Forms.LoadStore.StpPre.offset x
        else s.regs.SP_EL0) := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨st, t1, hw, hm, hpc, hg, hsp⟩ :=
    IsaWitness.Release.Export.KitStp.stpPre_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf hcf x hx hsf hov
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (hsl _ hsite) hend
  exact ⟨⟨st, t1, hw, hm⟩, hpc, hg, hsp⟩

/-- **The STP offset step** at index `k`, any base: the planned 16-byte write of `Xt`, `Xt2` at
`base + imm` is `t`'s memory; PC + 4, every GPR and `SP_EL0` kept. -/
theorem stpOffStep
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    (k : Nat) (x : Forms.LoadStore.StpOffset.Fields) (s t : State)
    (hcf : classifyForm (words k) = some Forms.LoadStore.StpOffset.form)
    (hx : Forms.LoadStore.StpOffset.encode x = words k)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpOffset.ovST x = false)
    (hsl : ∀ u, Site k u → siteStpOff (words k) x u)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    (∃ (st t1 : State),
      IsaWitness.Release.Export.KitMem.PlannedWritePost st (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs +
          Forms.LoadStore.StpOffset.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt s.regs)
          (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt2 s.regs)) t1 ∧ t.mem = t1.mem) ∧
      t.regs._PC = s.regs._PC + 4#64 ∧ t.regs.gpr = s.regs.gpr ∧
      t.regs.SP_EL0 = s.regs.SP_EL0 := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨st, t1, hw, hm, hpc, hg, hsp⟩ :=
    IsaWitness.Release.Export.KitStp.stpOff_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf hcf x hx hsf hov
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (hsl _ hsite) hend
  exact ⟨⟨st, t1, hw, hm⟩, hpc, hg, hsp⟩

omit hCL hP hClean hDraws in
/-- **The LDP post-index progress arm** (`CardMemArm.ldpPostArm`) from the site. -/
theorem armLdpPost
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (w : BitVec 32)
    (hcf : classifyForm w = some Forms.LoadStore.LdpPost.form)
    (x : Forms.LoadStore.LdpPost.Fields) (hx : Forms.LoadStore.LdpPost.encode x = w)
    (hsf : x.sf = 1#1) (hwb : Forms.LoadStore.LdpPost.ovWB x = false)
    (hne : Forms.LoadStore.LdpPost.ovLDP x = false) (lo hi : BitVec 64)
    (hs : siteLdpPost w x lo hi u) :
    IsaWitness.Release.Export.CardCycle.FormRunOkAt real inv u w :=
  IsaWitness.Release.Export.CardMemArm.ldpPostArm I hI hcanon hS4 H w hcf x hx hsf hwb hne
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (fun s0 h => ⟨(hs s0 h).1, (hs s0 h).2.1, (hs s0 h).2.2.1, fun st D e m => by
      rw [IsaWitness.Release.Export.KitLdpPost.baseVal_see]; exact (hs s0 h).2.2.2.2.2 st D e m⟩)

omit hCL hP hClean hDraws in
/-- **The LDP offset progress arm**, any base (`CardMemArm.ldpArmB`) from the site. -/
theorem armLdpB
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (w : BitVec 32)
    (hcf : classifyForm w = some Forms.LoadStore.LdpOffset.form)
    (x : Forms.LoadStore.LdpOffset.Fields) (hx : Forms.LoadStore.LdpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hne : Forms.LoadStore.LdpOffset.ovLDP x = false) (lo hi : BitVec 64)
    (hs : siteLdpB w x lo hi u) :
    IsaWitness.Release.Export.CardCycle.FormRunOkAt real inv u w :=
  IsaWitness.Release.Export.CardMemArm.ldpArmB I hI hcanon hS4 H w hcf x hx hsf hne
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (fun s0 h => ⟨(hs s0 h).1, (hs s0 h).2.1, (hs s0 h).2.2.1, (hs s0 h).2.2.2.2.2⟩)

omit hCL hP hClean hDraws in
/-- **The STP pre-index progress arm** (`CardMemArm.stpPreArm`) from the site. -/
theorem armStpPre
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (w : BitVec 32)
    (hcf : classifyForm w = some Forms.LoadStore.StpPre.form)
    (x : Forms.LoadStore.StpPre.Fields) (hx : Forms.LoadStore.StpPre.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpPre.ovST x = false)
    (hs : siteStpPre w x u) :
    IsaWitness.Release.Export.CardCycle.FormRunOkAt real inv u w :=
  IsaWitness.Release.Export.CardMemArm.stpPreArm I hI hcanon hS4 H w hcf x hx hsf hov
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (fun s0 h => ⟨(hs s0 h).1, (hs s0 h).2.1, (hs s0 h).2.2.1, (hs s0 h).2.2.2.2⟩)

omit hCL hP hClean hDraws in
/-- **The STP offset progress arm**, any base (`CardMemArm.stpOffArm`) from the site. -/
theorem armStpOff
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (w : BitVec 32)
    (hcf : classifyForm w = some Forms.LoadStore.StpOffset.form)
    (x : Forms.LoadStore.StpOffset.Fields) (hx : Forms.LoadStore.StpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpOffset.ovST x = false)
    (hs : siteStpOff w x u) :
    IsaWitness.Release.Export.CardCycle.FormRunOkAt real inv u w :=
  IsaWitness.Release.Export.CardMemArm.stpOffArm I hI hcanon hS4 H w hcf x hx hsf hov
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (fun s0 h => ⟨(hs s0 h).1, (hs s0 h).2.1, (hs s0 h).2.2.1, (hs s0 h).2.2.2.2⟩)

omit hP hClean hDraws in
/-- **An LDP post-index site from its view facts** (as `siteLdp_of_view`): the 16 bytes at
`baseVal Rn` (`SP_EL0` for `Rn = 31`, then 16-aligned) hold `lo`, `hi`. -/
theorem siteLdpPost_of_view {canon : InventoryWitnesses} {u : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (x : Forms.LoadStore.LdpPost.Fields) (lo hi : BitVec 64)
    (w : BitVec 32)
    (H : S3HypFullG canon inv u c acc) (hbt : IsaWitness.Release.Export.Walk.BranchOk u)
    (hspA : x.Rn.toNat = 31 →
      (u.regs.SP_EL0 != ArmFull.Functions.Align_bits u.regs.SP_EL0 16) = false)
    (hv : LdpView (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn u.regs) lo hi u) :
    siteLdpPost w x lo hi u := by
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  rintro s0 ⟨sF, drawn, reach⟩
  obtain ⟨sep, hb, hn, hlow⟩ := hv
  obtain ⟨-, -, hg⟩ := site_view hCL hS4 H reach sep
    (st := { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex
      s0.regs) }) rfl rfl
  have hsp : s0.regs.SP_EL0 = u.regs.SP_EL0 :=
    (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
  have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s0.regs = IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn u.regs :=
    IsaWitness.Release.Export.KitLdpPost.baseVal_congr x.Rn hg hsp
  obtain ⟨-, -, -, hbe, hlse⟩ := site_mem Forms.LoadStore.LdpPost.form.seeIndex H reach
  refine ⟨site_bti hS4 _ H reach hbt, fun h31 => ?_, hlse, hbe, ?_, ?_⟩
  · unfold IsaWitness.Forms.Impl.LdstKit.spBad
    rw [show (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex s0.regs).SP_EL0 =
      s0.regs.SP_EL0 from rfl, hsp, hspA h31, Bool.and_false]
  · intro st t1 v hr hm hp
    rw [hbase] at hp
    exact ldp_value_of_view hCL hS4 H reach sep hb hr hm
      (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site hCL hS4 H reach hr hm
        (hn i hi)) hp
  · intro st D hr hm
    rw [hbase]
    exact ldp_readReady hCL hS4 H reach sep hr hm (fun i hi => by rw [hb i hi]; rfl)
      (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site hCL hS4 H reach hr hm
        (hn i hi)) hlow D

omit hP hClean hDraws in
/-- **An LDP offset site from its view facts**, any base (as `siteLdp_of_view`, with the
tag-check flag `tc x` and the SP alignment check). -/
theorem siteLdpB_of_view {canon : InventoryWitnesses} {u : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (x : Forms.LoadStore.LdpOffset.Fields) (lo hi : BitVec 64)
    (w : BitVec 32)
    (H : S3HypFullG canon inv u c acc) (hbt : IsaWitness.Release.Export.Walk.BranchOk u)
    (hspA : x.Rn.toNat = 31 →
      (u.regs.SP_EL0 != ArmFull.Functions.Align_bits u.regs.SP_EL0 16) = false)
    (hv : LdpView (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn u.regs + Forms.LoadStore.LdpOffset.offset x) lo hi
      u) :
    siteLdpB w x lo hi u := by
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  rintro s0 ⟨sF, drawn, reach⟩
  obtain ⟨sep, hb, hn, hlow⟩ := hv
  obtain ⟨-, -, hg⟩ := site_view hCL hS4 H reach sep
    (st := { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex
      s0.regs) }) rfl rfl
  have hsp : s0.regs.SP_EL0 = u.regs.SP_EL0 :=
    (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
  have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s0.regs = IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn u.regs :=
    IsaWitness.Release.Export.KitLdpPost.baseVal_congr x.Rn hg hsp
  obtain ⟨-, -, -, hbe, hlse⟩ := site_mem Forms.LoadStore.LdpOffset.form.seeIndex H reach
  refine ⟨site_bti hS4 _ H reach hbt, fun h31 => ?_, hlse, hbe, ?_, ?_⟩
  · unfold IsaWitness.Forms.Impl.LdstKit.spBad
    rw [show (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs).SP_EL0 =
      s0.regs.SP_EL0 from rfl, hsp, hspA h31, Bool.and_false]
  · intro st t1 v hr hm hp
    rw [hbase] at hp
    exact ldp_value_of_view hCL hS4 H reach sep hb hr hm
      (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site hCL hS4 H reach hr hm
        (hn i hi)) hp
  · intro st D hr hm
    rw [hbase]
    exact IsaWitness.Release.Export.ReadReadyViewTc.ldp_readReadyT hCL hS4 H reach sep hr hm
      (fun i hi => by rw [hb i hi]; rfl)
      (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site hCL hS4 H reach hr hm
        (hn i hi)) hlow _ D

end LdpStp
end CertiFFI.Card.Rules.Release.Export.LineCert
