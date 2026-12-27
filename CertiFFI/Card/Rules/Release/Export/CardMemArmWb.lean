/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CardMemArm
public import CertiFFI.Card.Rules.Release.Export.KitLoadPostGpr
public import CertiFFI.Card.Rules.Release.Export.KitStorePostGpr

/-!
# `Release.Export.CardMemArmWb`: progress arms for single loads/stores with base writeback

`FormRunOkAt` arms, as `CardMemArm.loadUArm` and `storeUArm`, for every form
whose cases are `KitLoadPost.loadWbProg` / `KitStorePost.storeWbProg` (LDR,
LDRB, LDRH, STR, STRB, STRH post-index and pre-index with no writeback
overlap): from any reachable executing state of the word, the classified
case runs normally and ends at EL0. Site premises per reachable state: no
BTI fault, the SP alignment check for `Rn = 31`, and the planned access
(`ReadReady`, resp. `WriteReady` and natural alignment) at the access address
(`accessAt post base off`).
-/

open IsaWitness.Release.Export.KitLdpPost (baseVal)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.KitLoad
open CertiFFI.Card.Rules.Release.Export.KitStore
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.CardMemArm
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms IsaWitness.Forms.Impl
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Card.Rules.Release.Export.KitLoadPost (accessAt loadWbProg wbRegs)
open CertiFFI.Card.Rules.Release.Export.KitStorePost (storeWbProg baseRegs)
set_option autoImplicit false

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

/-- **Single load with base writeback, progress arm** (any base). -/
theorem loadWbArm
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
    (x : D.Fields) (hx : D.encode x = w)
    (see : Int) (ks : List Nat) (l1 l2 dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5)
    (off : BitVec 64) (post tc : Bool)
    (hshape : ∀ c ∈ D.cases, ∃ b : Bool, c.prog real x =
      IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks
        (IsaWitness.Forms.Impl.EodCases.eodW b (loadWbProg l1 l2 dsz regsz sg Rn Rt off post tc)))
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      (Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s0.regs) =
        false) ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st (accessAt post (baseVal Rn s0.regs) off)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc Dc
            (Register.SEE.set see s0.regs)) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) false) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv u w := by
  intro sF sX sExec drawn d cs hre hform
  have hsh := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) hcanon f D hdata w hcf x hx
      (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks
        (IsaWitness.Forms.Impl.EodCases.eodW b
          (loadWbProg l1 l2 dsz regsz sg Rn Rt off post tc)))
      hshape d' hd' c' hc'
  obtain ⟨hb0, hsp0, hr0⟩ := hreach sX ⟨sF, drawn, hre⟩
  have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
      ∃ t, (c'.prog real d'.fields).run sX = .ok () t ∧ t.regs.PSTATE.EL = 0#2 := by
    intro d' hd' c' hc'
    obtain ⟨st, v, t1, t, est, -, hPv, hok, -, hr⟩ :=
      KitLoadPost.loadWb_case_run see ks l1 l2 dsz regsz sg Rn Rt off post tc _
        (hsh d' hd' c' hc') sX hb0 hsp0 hpure
        (fun _ st t => t.regs = st.regs)
        (fun st D h1 h2 => by
          rw [baseVal_see]
          obtain ⟨v, t, hrun, hpost⟩ := IsaWitness.Release.Export.KitLoad.plannedReadU_run (hr0 st D h1 h2)
          exact ⟨v, t, hrun, (hpost.1 : t.regs = st.regs)⟩)
    refine ⟨t, hok, ?_⟩
    rw [hr, (KitLoadPost.wbRegs_frame _ _ _ _ _).2.2, hPv, est]
    exact reach_el0 hS4 H hre
  obtain ⟨hcs, _, harm⟩ := hform
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
  · exact runK d hd cs hcs
  · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
    rw [hok] at herr
    cases herr

/-- **Single store with base writeback, progress arm** (any base). -/
theorem storeWbArm
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv u c0 acc) (w : BitVec 32)
    {f : Form} (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (x : D.Fields) (hx : D.encode x = w)
    (see : Int) (ks : List Nat) (l1 l2 dsz : Nat) (Rn Rt : BitVec 5)
    (off : BitVec 64) (post tc : Bool)
    (hshape : ∀ c ∈ D.cases, ∃ b : Bool, c.prog real x =
      IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks
        (IsaWitness.Forms.Impl.EodCases.eodW b (storeWbProg l1 l2 dsz Rn Rt off post tc)))
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      (Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s0.regs) =
        false) ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st (accessAt post (baseVal Rn st.regs) off)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false tc Dc st.regs)
          (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) false false ∧
        isAligned (accessAt post (baseVal Rn st.regs) off)
          (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) = true) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv u w := by
  intro sF sX sExec drawn d cs hre hform
  have hsh := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) hcanon f D hdata w hcf x hx
      (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks
        (IsaWitness.Forms.Impl.EodCases.eodW b (storeWbProg l1 l2 dsz Rn Rt off post tc)))
      hshape d' hd' c' hc'
  obtain ⟨hb0, hsp0, hr0⟩ := hready sX ⟨sF, drawn, hre⟩
  have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
      ∃ t, (c'.prog real d'.fields).run sX = .ok () t ∧ t.regs.PSTATE.EL = 0#2 := by
    intro d' hd' c' hc'
    obtain ⟨st, t1, t, est, -, hPv, hok, -, hr⟩ :=
      KitStorePost.storeWb_case_run see ks l1 l2 dsz Rn Rt off post tc _
        (hsh d' hd' c' hc') sX hb0 hsp0 hpure
        (fun st t => t.regs = st.regs)
        (fun st D h1 h2 => by
          obtain ⟨hW, hal⟩ := hr0 st D h1 h2
          obtain ⟨t', hrun, hpost⟩ := KitStore.writeCall_post hW rfl rfl hal
            (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt st.regs))
          refine ⟨t', ?_, (hpost.1 : t'.regs = st.regs)⟩
          rw [← h1]
          exact hrun)
    refine ⟨t, hok, ?_⟩
    rw [hr, (KitStorePost.baseRegs_frame _ _ _).2.2, hPv, est]
    exact reach_el0 hS4 H hre
  obtain ⟨hcs, _, harm⟩ := hform
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
  · exact runK d hd cs hcs
  · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
    rw [hok] at herr
    cases herr

end CertiFFI.Card.Rules.Release.Export.CardMemArm
end
