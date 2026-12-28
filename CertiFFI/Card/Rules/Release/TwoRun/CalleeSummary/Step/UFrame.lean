/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitStoreFrame
public import IsaWitness.Release.Export.KitStoreUSp
public import IsaWitness.Release.Export.KitLoadFrame
public import IsaWitness.Release.Export.KitLdpSp
public import IsaWitness.Release.Export.KitLoadUSp
/-!
# `Release.TwoRun.CalleeSummary.Step.UFrame`: user-register frames the kit lacks (D2309 C1)

* `storeU_userV1_KB`: `KitStp.storeU_userV1_K` for any base (`SP` included), from
  `KitStore.storeU_memB`.
* `loadU_userV1B`, `ldp_userV1B`: a single load and an LDP (signed offset), any base.
-/
open IsaWitness.Release.Export.KitStore (storeU_memB storeVAB)
open IsaWitness.Release.Export.KitStp (storeRegs_userV1)
open IsaWitness.Release.Export.SvebM1b (ExtraKept UserKept UserKeptV1 extraKept_of_endAgree extraKept_of_prefix extraKept_pairRegs extraKept_see extraKept_trans plannedRead_run userKeptV1_trans userKept_cycle userKept_of_endAgree userKept_pairRegs userKept_see userKept_trans)
open IsaWitness.Release.Export.SvebM1b (reach_regs)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Forms.Impl IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.KitLdpPost
open IsaWitness.Release.Export.KitMem IsaWitness.Release.Export.KitStore
open IsaWitness.Release.Export.KitStp
set_option autoImplicit false

variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **A single unsigned-offset store, any base, keeps the card frame** (`UserKeptV1`). -/
theorem storeU_userV1_KB
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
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
    {f : Form} (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks)
    (x : D.Fields) (hx : D.encode x = w)
    (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      (Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s0.regs) = false) ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st (storeVAB Rn off st.regs)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false (Rn.toNat != 31) Dc st.regs)
          (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) false false ∧
        isAligned (storeVAB Rn off st.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) = true)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    UserKeptV1 s.regs t.regs := by
  obtain ⟨sExec, st, t1, sMid, ⟨_, _, hre⟩, hp, est, -, hpost, -, hmr, -, ha⟩ :=
    storeU_memB I hI hCL hS4 hP hClean hDraws H hcyc w hfw D hdata hcf E see ks hc x hx dsz Rn Rt
      off hE hpure hready InstrFrame.endFp hend
  refine IsaWitness.Release.Export.KitBranch.userKeptV1_cycle hp (reach_regs hS4 H hre).2.2 hs0
    ?_ ha
  rw [hmr, hpost.1, est]
  exact userKeptV1_trans ⟨userKept_see see _, extraKept_see see _⟩ (storeRegs_userV1 _)


/-- **A single unsigned-offset load, any base, keeps the card frame** (`UserKeptV1`). -/
theorem loadU_userV1B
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
    {f : Form} (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks)
    (x : D.Fields) (hx : D.encode x = w)
    (dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.loadUProg dsz regsz sg Rn Rt off)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      (Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s0.regs) = false) ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st
          (IsaWitness.Release.Export.KitLdpPost.baseVal Rn s0.regs + off)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false (Rn.toNat != 31) Dc
            (Register.SEE.set see s0.regs)) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) false)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    UserKeptV1 s.regs t.regs := by
  obtain ⟨sExec, st, t1, v, hp, est, -, ⟨hPr, hPs⟩, -, -, ha⟩ :=
    IsaWitness.Release.Export.KitLoad.loadU_stepB I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw D hdata hcf E see ks hc x hx
      dsz regsz sg Rn Rt off hE hpure
      (fun _ st t => t.regs = st.regs ∧ st.regs.PSTATE = s.regs.PSTATE)
      (fun s0 hr => by
        obtain ⟨hb, hsp, hc⟩ := hreach s0 hr
        refine ⟨hb, hsp, fun st Dc e m => ?_⟩
        obtain ⟨v, t, hrun, hpost⟩ := IsaWitness.Release.Export.KitLoad.plannedReadU_run (hc st Dc e m)
        obtain ⟨_, _, hre⟩ := hr
        exact ⟨v, t, hrun, hpost.1, by rw [e]; exact (reach_regs hS4 H hre).2.2⟩)
      (fun _ st t h => by rw [h.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hPx : sExec.regs.PSTATE = s.regs.PSTATE := by rw [est] at hPs; exact hPs
  have hU1 : UserKept sExec.regs t1.regs := by rw [hPr, est]; exact userKept_see _ _
  have hX1 : ExtraKept sExec.regs t1.regs := by rw [hPr, est]; exact extraKept_see _ _
  exact ⟨userKept_cycle hp hs0 hcyc.2.2.2 (userKept_trans hU1 (userKept_trans
      (IsaWitness.Release.Export.KitLoad.userKept_loadRegs _ _ _) (userKept_of_endAgree (fun l hl => ha l hl)))),
    extraKept_trans (extraKept_of_prefix hp hPx) (extraKept_trans hX1 (extraKept_trans
      (IsaWitness.Release.Export.KitLoad.extraKept_loadRegs _ _ _) (extraKept_of_endAgree (fun l hl => ha l hl))))⟩

/-- **An LDP (signed offset), any base, keeps the card frame** (`UserKeptV1`). -/
theorem ldp_userV1B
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
    (hsf : x.sf = 1#1)
    (hne : Forms.LoadStore.LdpOffset.ovLDP x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs)
          } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
          Forms.LoadStore.LdpOffset.form.seeIndex s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s0.regs +
            Forms.LoadStore.LdpOffset.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false
            (Forms.LoadStore.LdpOffset.tc x) D (Register.SEE.set
              Forms.LoadStore.LdpOffset.form.seeIndex s0.regs))
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    UserKeptV1 s.regs t.regs := by
  obtain ⟨sExec, st, t1, v, hp, est, -, ⟨hPr, hPs⟩, -, -, ha⟩ :=
    IsaWitness.Release.Export.KitLdpSp.ldp_stepB I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw hcf x hx hsf hne hpure
      (fun _ st t => t.regs = st.regs ∧ st.regs.PSTATE = s.regs.PSTATE)
      (fun s0 hr => by
        obtain ⟨hb, hsp, hl, hc⟩ := hreach s0 hr
        refine ⟨hb, hsp, hl, fun st D e m => ?_⟩
        obtain ⟨v, t, hrun, hpost⟩ := plannedRead_run (hc st D e m)
        obtain ⟨_, _, hre⟩ := hr
        exact ⟨v, t, hrun, hpost.1, by rw [e]; exact (reach_regs hS4 H hre).2.2⟩)
      (fun _ st t h => by rw [h.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hPx : sExec.regs.PSTATE = s.regs.PSTATE := by rw [est] at hPs; exact hPs
  have hU1 : UserKept sExec.regs t1.regs := by rw [hPr, est]; exact userKept_see _ _
  have hX1 : ExtraKept sExec.regs t1.regs := by rw [hPr, est]; exact extraKept_see _ _
  exact ⟨userKept_cycle hp hs0 hcyc.2.2.2 (userKept_trans hU1 (userKept_trans
      (userKept_pairRegs _ _ _ _) (userKept_of_endAgree (fun l hl => ha l hl)))),
    extraKept_trans (extraKept_of_prefix hp hPx) (extraKept_trans hX1 (extraKept_trans
      (extraKept_pairRegs _ _ _ _) (extraKept_of_endAgree (fun l hl => ha l hl))))⟩

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
