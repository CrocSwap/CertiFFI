/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitLoadUSp
public import CertiFFI.Card.Rules.Release.Export.KitStoreUSp
public import CertiFFI.Card.Rules.Release.Export.KitLdpSp
public import CertiFFI.Card.Rules.Release.Export.KitStpW
public import CertiFFI.Card.Rules.Release.Export.KitLoadFrame
public import CertiFFI.Card.Rules.Release.Export.KitLoadUGpr
public import CertiFFI.Card.Rules.Release.Export.CardCycle

/-!
# `Release.Export.CardMemArm`: progress arms for the memory forms (Cards 2, Doug D2034)

`FormRunOkAt` arms, as `SvebM1b.ldp_arm` and `KitBranch.bArm` (generic `canon` with `hcanon`):
from any reachable executing state of the word, the classified form's case runs normally and the
end state is at EL0; the SEE-retry route cannot happen, since the first classified case never
raises. Each arm takes the card's per-state Site premises (no BTI fault, the SP alignment check
for `Rn = 31`, `FEAT_LSE2` for pairs, and the access `ReadReady` / `WriteReady` (+ alignment)
at every SEE-set state) and runs the kit's case lemma with the planned call's post:
* `loadUArm`: any single unsigned-offset load (`loadUProg`: LDR X/W, LDRH, ...), any base.
* `storeUArm`: any single unsigned-offset store (`storeUProg`: STR X/W, ...), any base.
* `ldpArmB`: `ldp Xt, Xt2, [Xn|SP, #imm]`; `ldpPostArm`: `ldp Xt, Xt2, [Xn|SP], #imm`.
* `stpOffArm`, `stpPreArm` (64-bit), `stpOffWArm` (32-bit): `stp`, offset / pre-index.
-/

open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.SvebM1b (reach_regs)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.KitLdpSp
open CertiFFI.Card.Rules.Release.Export.KitLoad
open CertiFFI.Card.Rules.Release.Export.KitStore
open CertiFFI.Card.Rules.Release.Export.KitStp
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.CardMemArm
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms IsaWitness.Forms.Impl
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.KitMem
set_option autoImplicit false

/-- A single load's register update keeps the EL. -/
theorem loadRegs_el (Rt : BitVec 5) (v : BitVec 64) (r : Regs) :
    (KitLoad.loadRegs Rt v r).PSTATE.EL = r.PSTATE.EL :=
  (KitLoad.userKept_loadRegs Rt v r).2.1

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
  {real : Type} [SailReal real] {inv : InventoryWitnesses} {u : State}
  {canon : InventoryWitnesses} {c0 : Translate.Cfg} {acc : AccessDescriptor}

/-- The executing state of a reachable execution is at EL0. -/
theorem reach_el0 (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv u c0 acc) {w : BitVec 32} {sF sX : State}
    {drawn : __InstrEnc × BitVec 32} (hre : ReachExec u sF sX drawn w) :
    sX.regs.PSTATE.EL = 0#2 := by
  rw [(reach_regs hS4 H hre).2.2]; exact H.ready.el0

/-- **Single unsigned-offset load arm** (any base, `SP_EL0` for `Rn = 31`): `loadUProg` forms
(LDR X/W, LDRH, ...); the read is planned (`ReadReady`, non-pair) at every SEE-set state. -/
theorem loadUArm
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
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv u c0 acc) (w : BitVec 32)
    {f : Form} (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks)
    (x : D.Fields) (hx : D.encode x = w)
    (dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.loadUProg dsz regsz sg Rn Rt off)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      (Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s0.regs) =
        false) ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st (baseVal Rn s0.regs + off)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false (Rn.toNat != 31) Dc
            (Register.SEE.set see s0.regs)) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) false) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv u w := by
  intro sF sX sExec drawn d cs hre hform
  have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) hcanon f D hdata w hcf x hx
      (KitLoad.BtiCaseProg E see ks x)
      (hc ▸ KitLoad.btiCaseProg_cases E see ks real x) d' hd' c' hc'
  obtain ⟨hb0, hsp0, hr0⟩ := hreach sX ⟨sF, drawn, hre⟩
  have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
      ∃ t, (c'.prog real d'.fields).run sX = .ok () t ∧ t.regs.PSTATE.EL = 0#2 := by
    intro d' hd' c' hc'
    obtain ⟨st, v, t1, t, est, -, hPv, hok, -, hr⟩ :=
      KitLoad.loadU_case_runB E see ks x dsz regsz sg Rn Rt off hE _
        (hshape d' hd' c' hc') sX hb0 hsp0 hpure
        (fun _ st t => t.regs = st.regs)
        (fun st D h1 h2 => by
          obtain ⟨v, t, hrun, hpost⟩ := IsaWitness.Release.Export.KitLoad.plannedReadU_run (hr0 st D h1 h2)
          exact ⟨v, t, hrun, (hpost.1 : t.regs = st.regs)⟩)
    refine ⟨t, hok, ?_⟩
    rw [hr, loadRegs_el, hPv, est]
    exact reach_el0 hS4 H hre
  obtain ⟨hcs, _, harm⟩ := hform
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
  · exact runK d hd cs hcs
  · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
    rw [hok] at herr
    cases herr

/-- **Single unsigned-offset store arm** (any base): `storeUProg` forms (STR X/W, ...); the
write is planned (`WriteReady`, aligned) at every SEE-set state. -/
theorem storeUArm
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv u c0 acc) (w : BitVec 32)
    {f : Form} (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks)
    (x : D.Fields) (hx : D.encode x = w)
    (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      (Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s0.regs) =
        false) ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st (KitStore.storeVAB Rn off st.regs)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false (Rn.toNat != 31) Dc st.regs)
          (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) false false ∧
        isAligned (KitStore.storeVAB Rn off st.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) =
          true) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv u w := by
  intro sF sX sExec drawn d cs hre hform
  have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) hcanon f D hdata w hcf x hx
      (KitLoad.BtiCaseProg E see ks x)
      (hc ▸ KitLoad.btiCaseProg_cases E see ks real x) d' hd' c' hc'
  obtain ⟨hb0, hsp0, hr0⟩ := hready sX ⟨sF, drawn, hre⟩
  have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
      ∃ t, (c'.prog real d'.fields).run sX = .ok () t ∧ t.regs.PSTATE.EL = 0#2 := by
    intro d' hd' c' hc'
    obtain ⟨st, t1, t, est, -, hPv, hok, -, hr⟩ :=
      KitStore.storeU_case_runB E see ks x dsz Rn Rt off hE _
        (hshape d' hd' c' hc') sX hb0 hsp0 hpure
        (fun st t => t.regs = st.regs)
        (fun st D h1 h2 => by
          obtain ⟨hW, hal⟩ := hr0 st D h1 h2
          obtain ⟨t', hrun, hpost⟩ := KitStore.writeCall_post hW rfl rfl hal
            (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt st.regs))
          refine ⟨t', ?_, (hpost.1 : t'.regs = st.regs)⟩
          rw [← h1]
          exact hrun)
    refine ⟨t, hok, ?_⟩
    rw [hr, (KitStore.storeRegs_frame _).2.2, hPv, est]
    exact reach_el0 hS4 H hre
  obtain ⟨hcs, _, harm⟩ := hform
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
  · exact runK d hd cs hcs
  · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
    rw [hok] at herr
    cases herr

/-- **`ldp Xt, Xt2, [Xn|SP, #imm]` arm** (64-bit, no overlap, any base): `SvebM1b.ldp_arm`
without `Rn ≠ 31`, through `KitLdpSp.ldp_case_runB`. -/
theorem ldpArmB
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
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv u c0 acc) (w : BitVec 32)
    (hcf : classifyForm w = some Forms.LoadStore.LdpOffset.form)
    (x : Forms.LoadStore.LdpOffset.Fields) (hx : Forms.LoadStore.LdpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hne : Forms.LoadStore.LdpOffset.ovLDP x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex
          s0.regs) } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
          Forms.LoadStore.LdpOffset.form.seeIndex s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st (baseVal x.Rn s0.regs + Forms.LoadStore.LdpOffset.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false (Forms.LoadStore.LdpOffset.tc
              x) D (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs))
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv u w := by
  intro sF sX sExec drawn d cs hre hform
  have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) hcanon _ Forms.LoadStore.LdpOffset.data rfl w hcf x hx
      (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.LdpOffset.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b (ldpProg x)))
      (ldp_shape x hsf hne real) d' hd' c' hc'
  obtain ⟨hb0, hsp0, hl0, hr0⟩ := hreach sX ⟨sF, drawn, hre⟩
  have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
      ∃ t, (c'.prog real d'.fields).run sX = .ok () t ∧ t.regs.PSTATE.EL = 0#2 := by
    intro d' hd' c' hc'
    obtain ⟨st, v, t1, t, est, -, hPv, hok, -, hr⟩ :=
      KitLdpSp.ldp_case_runB real x _ (hshape d' hd' c' hc') sX hb0 hsp0 hl0 hpure
        (fun _ st t => t.regs = st.regs)
        (fun st D h1 h2 => by
          obtain ⟨v, t, hrun, hpost⟩ := plannedRead_run (hr0 st D h1 h2)
          exact ⟨v, t, hrun, (hpost.1 : t.regs = st.regs)⟩)
    refine ⟨t, hok, ?_⟩
    rw [hr, (pairRegs_frame _ _ _ _).2.2, hPv, est]
    exact reach_el0 hS4 H hre
  obtain ⟨hcs, _, harm⟩ := hform
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
  · exact runK d hd cs hcs
  · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
    rw [hok] at herr
    cases herr

/-- **`ldp Xt, Xt2, [Xn|SP], #imm` arm** (64-bit, post-index, no overlap): through
`KitLdpPost.ldpPost_case_run`; `postRegs` keeps `PSTATE`. -/
theorem ldpPostArm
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
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv u c0 acc) (w : BitVec 32)
    (hcf : classifyForm w = some Forms.LoadStore.LdpPost.form)
    (x : Forms.LoadStore.LdpPost.Fields) (hx : Forms.LoadStore.LdpPost.encode x = w)
    (hsf : x.sf = 1#1) (hwb : Forms.LoadStore.LdpPost.ovWB x = false)
    (hne : Forms.LoadStore.LdpPost.ovLDP x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex s0.regs)
          } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.LdpPost.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
          Forms.LoadStore.LdpPost.form.seeIndex s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st (baseVal x.Rn (Register.SEE.set
            Forms.LoadStore.LdpPost.form.seeIndex s0.regs))
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D (Register.SEE.set
              Forms.LoadStore.LdpPost.form.seeIndex s0.regs))
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv u w := by
  intro sF sX sExec drawn d cs hre hform
  have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) hcanon _ Forms.LoadStore.LdpPost.data rfl w hcf x hx
      (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.LdpPost.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b (ldpPostProg x)))
      (ldpPost_shape x hsf hwb hne real) d' hd' c' hc'
  obtain ⟨hb0, hsp0, hl0, hr0⟩ := hreach sX ⟨sF, drawn, hre⟩
  have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
      ∃ t, (c'.prog real d'.fields).run sX = .ok () t ∧ t.regs.PSTATE.EL = 0#2 := by
    intro d' hd' c' hc'
    obtain ⟨st, v, t1, t, est, -, hPv, hok, -, hr⟩ :=
      ldpPost_case_run x _ (hshape d' hd' c' hc') sX hb0 hsp0 hl0 hpure
        (fun _ st t => t.regs = st.regs)
        (fun st D h1 h2 => by
          obtain ⟨v, t, hrun, hpost⟩ := plannedRead_run (hr0 st D h1 h2)
          exact ⟨v, t, hrun, (hpost.1 : t.regs = st.regs)⟩)
    refine ⟨t, hok, ?_⟩
    rw [hr, postRegs_pstate, hPv, est]
    exact reach_el0 hS4 H hre
  obtain ⟨hcs, _, harm⟩ := hform
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
  · exact runK d hd cs hcs
  · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
    rw [hok] at herr
    cases herr

/-- **`stp Xt, Xt2, [Xn|SP, #imm]` arm** (64-bit, no overlap): `KitStp.stpOff_case_run`. -/
theorem stpOffArm
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv u c0 acc) (w : BitVec 32)
    (hcf : classifyForm w = some Forms.LoadStore.StpOffset.form)
    (x : Forms.LoadStore.StpOffset.Fields) (hx : Forms.LoadStore.StpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpOffset.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex
          s0.regs) } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.StpOffset.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
          Forms.LoadStore.StpOffset.form.seeIndex s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset
            x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpOffset.tc x) D st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true false ∧
        isAligned (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 / 2) = true ∧
        inQuantity16 (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv u w := by
  intro sF sX sExec drawn d cs hre hform
  have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) hcanon _ Forms.LoadStore.StpOffset.data rfl w hcf x hx
      (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.StpOffset.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b (KitStp.stpOffProg x)))
      (KitStp.stpOff_shape x hsf hov real) d' hd' c' hc'
  obtain ⟨hb0, hsp0, hl0, hr0⟩ := hready sX ⟨sF, drawn, hre⟩
  have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
      ∃ t, (c'.prog real d'.fields).run sX = .ok () t ∧ t.regs.PSTATE.EL = 0#2 := by
    intro d' hd' c' hc'
    obtain ⟨st, t1, t, est, -, hPv, hok, -, hr⟩ :=
      KitStp.stpOff_case_run x _ (hshape d' hd' c' hc') sX hb0 hsp0 hl0 hpure
        (fun st t => t.regs = st.regs)
        (fun st D h1 h2 => by
          obtain ⟨hW, hal2, hq⟩ := hr0 st D h1 h2
          obtain ⟨t', hrun, hpost⟩ := KitStore.writePCall_post hW rfl rfl hal2 hq
            (KitStp.stpData x.Rt x.Rt2 st.regs)
          refine ⟨t', ?_, (hpost.1 : t'.regs = st.regs)⟩
          rw [← h1]
          exact hrun)
    refine ⟨t, hok, ?_⟩
    rw [hr, (KitStp.stpRegs_frame _ _ _ _).2.2, hPv, est]
    exact reach_el0 hS4 H hre
  obtain ⟨hcs, _, harm⟩ := hform
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
  · exact runK d hd cs hcs
  · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
    rw [hok] at herr
    cases herr

/-- **`stp Xt, Xt2, [Xn|SP, #imm]!` arm** (64-bit, pre-index, no overlap):
`KitStp.stpPre_case_run`; `stpRegs` keeps the EL through the writeback. -/
theorem stpPreArm
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv u c0 acc) (w : BitVec 32)
    (hcf : classifyForm w = some Forms.LoadStore.StpPre.form)
    (x : Forms.LoadStore.StpPre.Fields) (hx : Forms.LoadStore.StpPre.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpPre.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs) }
          = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.StpPre.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
          Forms.LoadStore.StpPre.form.seeIndex s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpPre.tc x) D st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true false ∧
        isAligned (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 / 2) = true ∧
        inQuantity16 (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv u w := by
  intro sF sX sExec drawn d cs hre hform
  have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) hcanon _ Forms.LoadStore.StpPre.data rfl w hcf x hx
      (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.StpPre.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b (KitStp.stpPreProg x)))
      (KitStp.stpPre_shape x hsf hov real) d' hd' c' hc'
  obtain ⟨hb0, hsp0, hl0, hr0⟩ := hready sX ⟨sF, drawn, hre⟩
  have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
      ∃ t, (c'.prog real d'.fields).run sX = .ok () t ∧ t.regs.PSTATE.EL = 0#2 := by
    intro d' hd' c' hc'
    obtain ⟨st, t1, t, est, -, hPv, hok, -, hr⟩ :=
      KitStp.stpPre_case_run x _ (hshape d' hd' c' hc') sX hb0 hsp0 hl0 hpure
        (fun st t => t.regs = st.regs)
        (fun st D h1 h2 => by
          obtain ⟨hW, hal2, hq⟩ := hr0 st D h1 h2
          obtain ⟨t', hrun, hpost⟩ := KitStore.writePCall_post hW rfl rfl hal2 hq
            (KitStp.stpData x.Rt x.Rt2 st.regs)
          refine ⟨t', ?_, (hpost.1 : t'.regs = st.regs)⟩
          rw [← h1]
          exact hrun)
    refine ⟨t, hok, ?_⟩
    rw [hr, (KitStp.stpRegs_frame _ _ _ _).2.2, hPv, est]
    exact reach_el0 hS4 H hre
  obtain ⟨hcs, _, harm⟩ := hform
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
  · exact runK d hd cs hcs
  · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
    rw [hok] at herr
    cases herr

/-- **`stp Wt, Wt2, [Xn|SP, #imm]` arm** (32-bit, no overlap): `KitStp.stpOffW_case_run`. -/
theorem stpOffWArm
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv u c0 acc) (w : BitVec 32)
    (hcf : classifyForm w = some Forms.LoadStore.StpOffset.form)
    (x : Forms.LoadStore.StpOffset.Fields) (hx : Forms.LoadStore.StpOffset.encode x = w)
    (hsf : x.sf = 0#1) (hov : Forms.LoadStore.StpOffset.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex
          s0.regs) } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.StpOffset.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
          Forms.LoadStore.StpOffset.form.seeIndex s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset
            x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpOffset.tc x) D st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 32) true false ∧
        isAligned (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 32 / 2) = true ∧
        inQuantity16 (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 32)) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv u w := by
  intro sF sX sExec drawn d cs hre hform
  have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) hcanon _ Forms.LoadStore.StpOffset.data rfl w hcf x hx
      (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.StpOffset.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b (KitStp.stpOffWProg x)))
      (KitStp.stpOffW_shape x hsf hov real) d' hd' c' hc'
  obtain ⟨hb0, hsp0, hl0, hr0⟩ := hready sX ⟨sF, drawn, hre⟩
  have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
      ∃ t, (c'.prog real d'.fields).run sX = .ok () t ∧ t.regs.PSTATE.EL = 0#2 := by
    intro d' hd' c' hc'
    obtain ⟨st, t1, t, est, -, hPv, hok, -, hr⟩ :=
      KitStp.stpOffW_case_run x _ (hshape d' hd' c' hc') sX hb0 hsp0 hl0 hpure
        (fun st t => t.regs = st.regs)
        (fun st D h1 h2 => by
          obtain ⟨hW, hal2, hq⟩ := hr0 st D h1 h2
          obtain ⟨t', hrun, hpost⟩ := KitStore.writePCall_post hW rfl rfl hal2 hq
            (KitStp.stpDataW x.Rt x.Rt2 st.regs)
          refine ⟨t', ?_, (hpost.1 : t'.regs = st.regs)⟩
          rw [← h1]
          exact hrun)
    refine ⟨t, hok, ?_⟩
    rw [hr, (KitStp.stpRegs_frame _ _ _ _).2.2, hPv, est]
    exact reach_el0 hS4 H hre
  obtain ⟨hcs, _, harm⟩ := hform
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
  · exact runK d hd cs hcs
  · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
    rw [hok] at herr
    cases herr

end CertiFFI.Card.Rules.Release.Export.CardMemArm
