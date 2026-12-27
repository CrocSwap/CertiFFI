module
public import CertiFFI.Card.Rules.Release.Export.SvebLdpStep
public import IsaWitness.Release.Export.SvebReachFrame
public import CertiFFI.Card.Rules.Release.Export.SvebLdpRead
public import CertiFFI.Card.Rules.Release.Export.CardCycle
open IsaWitness.Release.Export.SvebM1b (reach_regs)
@[expose] public section
open CertiFFI.Card.Rules.Release.Export.CardCycle
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms.Impl

namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]

/-- **D2 LDP arm.** At a cycle start `u` whose word is an `ldp` (64-bit, no overlap, base not SP),
every decoded case program runs to an ok state at EL0, from the card's LDP Site premises (no BTI
fault, FEAT_LSE2, the pair read `ReadReady` at every SEE-set state). -/
theorem ldp_arm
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
    {real : Type} [SailReal real] {inv : InventoryWitnesses} {u : State}
    {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (w : BitVec 32) (hcf : classifyForm w = some Forms.LoadStore.LdpOffset.form)
    (x : Forms.LoadStore.LdpOffset.Fields) (hx : Forms.LoadStore.LdpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hne : Forms.LoadStore.LdpOffset.ovLDP x = false)
    (hRn : x.Rn.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex
        s0.regs) } = false ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs →
        st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st
          (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s0.regs +
            Forms.LoadStore.LdpOffset.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
            (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs))
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true) :
    CertiFFI.Card.Rules.Release.Export.CardCycle.FormRunOkAt real inv u w := by
  intro sF sX sExec drawn d cs hre hform
  have hel : sX.regs.PSTATE.EL = 0#2 := by
    rw [(reach_regs hS4 H hre).2.2]; exact H.ready.el0
  have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) H.invCanon _ Forms.LoadStore.LdpOffset.data rfl w hcf x hx
      (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.LdpOffset.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b (ldpProg x)))
      (ldp_shape x hsf hne real) d' hd' c' hc'
  obtain ⟨hb0, hl0, hr0⟩ := hreach sX ⟨sF, drawn, hre⟩
  let P : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8) → State → State → Prop :=
    fun _ st t => t.regs = st.regs
  have hc0 : ∀ (st : State) (D : AccessDescriptor),
      st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex sX.regs →
      st.mem = sX.mem →
      ∃ v t, (Call.mem (IsaWitness.Std.Mem.Call.readP
        (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn sX.regs +
        Forms.LoadStore.LdpOffset.offset x) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
          (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex sX.regs)) true)).run st =
        .ok v t ∧ P v st t := fun st D h1 h2 => by
    obtain ⟨v, t, hrun, hpost⟩ := plannedRead_run (hr0 st D h1 h2)
    exact ⟨v, t, hrun, hpost.1⟩
  obtain ⟨hcs, _, harm⟩ := hform
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
  · obtain ⟨st, v, t1, t, est, -, hPv, hok, -, hr⟩ :=
      ldp_case_run real x hRn _ (hshape d hd cs hcs) sExec hb0 hl0 hpure P hc0
    refine ⟨t, hok, ?_⟩
    rw [hr, (pairRegs_frame _ _ _ _).2.2, hPv, est]
    exact hel
  · obtain ⟨_, _, _, _, _, _, _, hok, _, _⟩ :=
      ldp_case_run real x hRn _ (hshape d0 hd0 c0' hc0') sX hb0 hl0 hpure P hc0
    rw [hok] at herr
    cases herr

end CertiFFI.Card.Rules.Release.Export.SvebM1b
