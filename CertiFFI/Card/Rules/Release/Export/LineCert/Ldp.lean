/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.Defs
public import CertiFFI.Card.Rules.Release.Export.SvebD2Arms
public import IsaWitness.Release.Export.DrawsPure
public import CertiFFI.Card.Rules.Release.Export.SvebSiteMem
public import CertiFFI.Card.Rules.Release.Export.SvebLeafFlags
/-!
# `Release.Export.LineCert.Ldp`: the 64-bit LDP (offset) words of any line

`siteLdp w x lo hi u`: the LDP site facts at `u` for word `w = encode x` reading `lo`, `hi` (the
hypothesis of `SvebM1b.ldp_gpr`): no BTI fault, LSE2, little-endian, the pair read gives `lo`,
`hi`, and every read is ready. `ldpStep`: one user cycle from `Ready k` at an LDP index, PC + 4
and `Rt := lo`, `Rt2 := hi` (`ldp_gpr`). `armLdp`: the progress arm (`SvebM1b.ldp_arm`).
`LdpView`, `siteLdp_of_view`: the site from the view facts of the 16 bytes read (the example’s
`ldp_site`).
-/
@[expose] public section
open CertiFFI.Card.Rules.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.SvebLeafFlags
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Forms.Impl

namespace CertiFFI.Card.Rules.Release.Export.LineCert
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- The LDP site facts at `u` for `w = encode x` reading `lo`, `hi`. -/
def siteLdp (w : BitVec 32) (x : Forms.LoadStore.LdpOffset.Fields) (lo hi : BitVec 64)
    (u : State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex
      s0.regs) } = false ∧
    featureAt s0.regs .FEAT_LSE2 = true ∧
    IsaWitness.Forms.Impl.LdstKit.bigEnd
      (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) = false ∧
    (∀ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
      st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs →
      st.mem = s0.mem →
      PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s0.regs
          + Forms.LoadStore.LdpOffset.offset x) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 →
      v.extractLsb' 0 64 = lo ∧ v.extractLsb' 64 64 = hi) ∧
    ∀ (st : State) (D : AccessDescriptor),
      st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs →
      st.mem = s0.mem →
      IsaWitness.Std.Leak.ReadReady st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s0.regs
          + Forms.LoadStore.LdpOffset.offset x)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
          (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs))
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true

/-- **The view facts of an LDP site** at the cycle start `u`, for the 16 bytes at `va` holding
`lo`, `hi` (little-endian): read/descriptor separation, the bytes EL0-readable with those values,
a Normal leaf per byte, and no wrap below bit 55 (the example’s `LdpView`). -/
def LdpView (va lo hi : BitVec 64) (u : State) : Prop :=
  IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u ∧
  (∀ i < 16, Translate.el0ReadByte? u (va + BitVec.ofNat 64 i) =
    some ((pair16 lo hi).extractLsb' (8 * i) 8)) ∧
  (∀ i < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf u (va + BitVec.ofNat 64 i)) ∧
  va.toNat + 16 ≤ 2 ^ 55

section Ldp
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

/-- **The LDP step** at index `k`: PC + 4, `Rt := lo`, `Rt2 := hi`, the others kept. -/
theorem ldpStep (k : Nat) (x : Forms.LoadStore.LdpOffset.Fields) (lo hi : BitVec 64) (s t : State)
    (hcf : classifyForm (words k) = some Forms.LoadStore.LdpOffset.form)
    (hx : Forms.LoadStore.LdpOffset.encode x = words k)
    (hsf : x.sf = 1#1) (hne : Forms.LoadStore.LdpOffset.ovLDP x = false) (hRn : x.Rn.toNat ≠ 31)
    (hRt : x.Rt.toNat ≠ 31) (hRt2 : x.Rt2.toNat ≠ 31)
    (hsl : ∀ u, Site k u → siteLdp (words k) x lo hi u)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = (s.regs.gpr.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, hpc, hg⟩ :=
    ldp_gpr I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf hcf x hx
    hsf hne hRn IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hRt hRt2 lo hi
    (hsl _ hsite) hend
  exact ⟨hpc, hg⟩

omit hCL hP hClean hDraws in
/-- **The LDP progress arm** from the generic LDP site (`SvebM1b.ldp_arm`). -/
theorem armLdp {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (w : BitVec 32) (hcf : classifyForm w = some Forms.LoadStore.LdpOffset.form)
    (x : Forms.LoadStore.LdpOffset.Fields) (hx : Forms.LoadStore.LdpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hne : Forms.LoadStore.LdpOffset.ovLDP x = false)
    (hRn : x.Rn.toNat ≠ 31) (lo hi : BitVec 64) (hs : siteLdp w x lo hi u) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv u w :=
  ldp_arm I hI hS4 H w hcf x hx hsf hne hRn
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (fun s0 h => ⟨(hs s0 h).1, (hs s0 h).2.1, (hs s0 h).2.2.2.2⟩)


omit hP hClean hDraws in
/-- **An LDP site from its view facts** (the example’s `ldp_site`): at every reach state of `w`,
no BTI fault (`site_bti`), FEAT_LSE2 and little-endian data (`site_mem`), the 16-byte read returns
`lo`, `hi` (`ldp_value_of_view`) and is ready (`ldp_readReady`). -/
theorem siteLdp_of_view {canon : InventoryWitnesses} {u : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (x : Forms.LoadStore.LdpOffset.Fields) (lo hi : BitVec 64)
    (w : BitVec 32)
    (H : S3HypFullG canon inv u c acc) (hbt : u.regs.PSTATE.BTYPE = 0#2)
    (hv : LdpView (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs +
      Forms.LoadStore.LdpOffset.offset x) lo hi u) :
    siteLdp w x lo hi u := by
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  rintro s0 ⟨sF, drawn, reach⟩
  obtain ⟨sep, hb, hn, hlow⟩ := hv
  obtain ⟨-, -, hg⟩ := site_view hCL hS4 H reach sep
    (st := { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex
      s0.regs) }) rfl rfl
  have hrd : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s0.regs =
      IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs := by
    unfold IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
    rw [show s0.regs.gpr = u.regs.gpr from hg]
  obtain ⟨-, -, -, hbe, hlse⟩ := site_mem Forms.LoadStore.LdpOffset.form.seeIndex H reach
  refine ⟨site_bti hS4 _ H reach hbt, hlse, hbe, ?_, ?_⟩
  · intro st t1 v hr hm hp
    rw [hrd] at hp
    exact ldp_value_of_view hCL hS4 H reach sep hb hr hm
      (fun i hi => CertiFFI.Card.Rules.Release.Export.SvebLeafFlags.normalLeaf_site hCL hS4 H reach hr hm
        (hn i hi)) hp
  · intro st D hr hm
    rw [hrd]
    exact ldp_readReady hCL hS4 H reach sep hr hm (fun i hi => by rw [hb i hi]; rfl)
      (fun i hi => CertiFFI.Card.Rules.Release.Export.SvebLeafFlags.normalLeaf_site hCL hS4 H reach hr hm
        (hn i hi)) hlow D

end Ldp
end CertiFFI.Card.Rules.Release.Export.LineCert
