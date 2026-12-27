/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SvebLdpReadDefs
public import CertiFFI.Card.Rules.Release.Export.SvebLdpStep
public import IsaWitness.ModelIface.Arch.Export.SvebReadPlan
public import IsaWitness.ModelIface.Arch.Export.UserReadRegs
public import CertiFFI.Card.Rules.Release.Export.ReadReadyView
public import IsaWitness.ModelIface.Arch.Export.UserReadFrame

/-!
# `Release.Export.SvebLdpRead`: `ldp` with a planned read (Doug D1746; M1b B1b)

Under `Leak.ReadReady s va acc n pair` (the `ReadCallPlan` premises plus no-wrap and bit 55 clear;
produced from the view by `ReadReadyView.ReadReadyOfView`, surge B1b-2) the read runs
(`SvebM1b.readCallPlan`, the exported `readCallPlan_holds`) and `PlannedReadPost` holds: the
registers are unchanged (`readCallPlan_regs`), the bytes are the plan's bytes and memory is the
plan's update. `ldp_step_planned` is `ldp_step` with that read: the read hypothesis is
`ReadReady` at every reachable post-prefix state, and the register frame `hframe` is discharged.
-/

open IsaWitness.Release.Export.SvebM1b (PlannedReadPost)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Forms.Impl
set_option autoImplicit false

theorem plannedRead_run
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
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
    {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat} {pair : Bool}
    (h : IsaWitness.Std.Leak.ReadReady s va acc n pair) :
    ∃ v t, (Call.mem (Mem.Call.readP va n acc pair)).run s = .ok v t ∧
      PlannedReadPost s va n v t := by
  obtain ⟨c, plan, hI, hA, hM, hsz, hps, hsc, hpe, hpo, hbk, hlt, hord, -, hlow⟩ := h
  obtain ⟨v, t, hrun, -, -, -, -, hby, hmem, -⟩ :=
    IsaWitness.Std.Mem.Store.SvebM1b.readCallPlan s va acc n pair c plan hI hA hM hsz hps hsc
      hpe hpo hbk hlt hord
  exact ⟨v, t, hrun, readCallPlan_regs hI hA hM hsz hps hsc hpe hpo hbk hlt hord hrun,
    c, plan, hpe, hby, hmem, fun hdis =>
      (readFrameOfPlan hI hA hM hsz hps hsc hpe hpo hbk hlt hord hlow hdis (Or.inl hrun)).2⟩

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- `ldp_step` with a planned read: the next PC is `PC + 4`, and `t` agrees outside `endFp` with
`pairRegs` of the post-read registers, which are the post-prefix registers. -/
theorem ldp_step_planned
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
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t) (hs0 : s.regs.PSTATE.EL = 0#2)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Forms.LoadStore.LdpOffset.form)
    (x : Forms.LoadStore.LdpOffset.Fields) (hx : Forms.LoadStore.LdpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hne : Forms.LoadStore.LdpOffset.ovLDP x = false)
    (hRn : x.Rn.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex
        s0.regs) } = false ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs → st.mem =
            s0.mem →
        IsaWitness.Std.Leak.ReadReady st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s0.regs
            + Forms.LoadStore.LdpOffset.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
            (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs))
                (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
      projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex sExec.regs ∧ st.mem =
          sExec.mem ∧
      PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn st.regs +
          Forms.LoadStore.LdpOffset.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 ∧ t.mem = t1.mem ∧
      t.regs._PC = s.regs._PC + 4#64 ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) →
        Agree [l] (pairRegs x.Rt x.Rt2 v st.regs) t.regs := by
  obtain ⟨sExec, st, t1, v, hp, est, mst, hPv, hmt, hpc, ha⟩ :=
    ldp_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw hcf x hx hsf hne hRn hpure
      (fun v st t => PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn st.regs
          + Forms.LoadStore.LdpOffset.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t)
      (fun s0 hr => by
        obtain ⟨hb, hl, hc⟩ := hreach s0 hr
        refine ⟨hb, hl, fun st D e m => ?_⟩
        have hva : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn st.regs =
            IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s0.regs := by rw [e]; rfl
        rw [← hva]
        exact plannedRead_run (hc st D e m |> fun h => by rw [← hva] at h; exact h))
      (fun v st t hpost => by rw [hpost.1]; exact ⟨rfl, rfl, rfl⟩)
      endFp hend
  refine ⟨sExec, st, t1, v, hp, est, mst, hPv, hmt, hpc, fun l hl => ?_⟩
  have h := ha l hl
  rwa [hPv.1] at h

end CertiFFI.Card.Rules.Release.Export.SvebM1b
