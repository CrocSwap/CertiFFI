/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.WriteCallPlan
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.PlanLocality
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StorePairQRegs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.StoreFDefs
public import IsaWitness.Release.Export.KitStoreUMem
public import IsaWitness.Release.Export.KitStoreUSp
public import IsaWitness.Release.Export.KitStpMem
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FetchLocal
/-!
# `Release.TwoRun.CalleeSummary.Step.StoreF`: the planned store keeps the EL0 fetch view (D2309)

Additions-only `F` sibling of `KitStore.writeCall_post` (pipeline 16:35Z: no kit statement
change). `FetchKept s t`: every low VA's EL0 fetch physical address is unchanged.
`writeCall_postF`: `writeCall_post`'s post and, under the same antecedents (`ReadDescDisjoint`,
`WriteNoAlias`), `FetchKept s t`: the fetch walk of a low VA reads no plan PA (`WriteNoAlias`'s
second component, at the fetch access), so `Step.fetchPA_locality` applies to the plan fold
(`writeCallPlan`). No new hypothesis.
-/
open IsaWitness.Release.Export.KitMem (PlannedWritePost)
open IsaWitness.Release.Export.KitStore (storeRegs storeU_instr storeU_instrB storeVA storeVAB writeCall_post writePCall_post)
open IsaWitness.Release.Export.KitStp (stpData stpOff_instr stpPre_instr stpRegs)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.KitMem (WriteNoAlias)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open IsaWitness.Release.Export
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Release.Export.KitStore IsaWitness.Release.Export.KitMem
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Forms.Impl IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.KitLoad
open IsaWitness.Release.Export.KitStp IsaWitness.Release.Export.KitLdpPost
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]

/-- **`writeCall_post` with the fetch view kept.** -/
theorem writeCall_postF {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    (hW : IsaWitness.Std.Leak.WriteReady s va acc n false false)
    (hgpr : acc.acctype = AccessType.AccessType_GPR)
    (hplain : (acc.acqsc || acc.acqpc || acc.relsc) = false) (hal : isAligned va n = true)
    (w : BitVec (n * 8)) :
    ∃ t, (Mem.Call.write va n acc w).run s = .ok () t ∧ PlannedWritePost s va n w t ∧
      (IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s → WriteNoAlias s va n →
        FetchKept s t) := by
  obtain ⟨t, hrun, hpost⟩ := writeCall_post hW hgpr hplain hal w
  refine ⟨t, hrun, hpost, fun _ hna x hx => ?_⟩
  obtain ⟨C, plan, I, A, M, size, -, scope, planEq, planOk, little, -, -, hlow⟩ := hW
  obtain ⟨t2, hrun2, hregs, hmem⟩ :=
    writeCallPlan I A M size planEq planOk little hgpr hplain hal w
  rw [hrun] at hrun2
  cases hrun2
  obtain ⟨-, hA2, -⟩ := hna
  have hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some C := fun i hi => (scope i hi).cfg
  have entry (p) (hp : p ∈ plan) : ∃ j < n, p = plan[j]! := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have len := IsaWitness.Std.Leak.PlanProof.write_length planEq
    exact ⟨j, by omega, by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl⟩
  have view (j : Nat) (hj : j < n) :=
    IsaWitness.Std.Leak.TypedMem.Recovered.entryView planEq hcfg hj
  have hxC : cfgAt s x = some C := by
    rw [UserView.cfgAt_sameVARange s x va (by rw [hx, hlow])]
    exact I.cfg
  refine fetchPA_locality s t (fun key => ∃ p ∈ plan, p.1 = key) (plan.filterMap Prod.snd) x C
    (IsaWitness.Std.Translate.Proof.cfgAt_regs_only s t x hregs)
    (writePlan_validUpdates planEq hcfg) ?_ hxC ?_
  · intro key outside
    rw [hmem]
    exact storeFold_outside_data C.ee
      (fun i => (w.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8) plan key s.mem
      (fun p hp he => outside ⟨p, hp, he⟩)
  · intro d hd i hi ⟨p, hp, he⟩
    obtain ⟨j, hj, rfl⟩ := entry p hp
    exact hA2 j hj _ (view j hj).1 x C fetchAcc hxC d hd ⟨by omega, by omega⟩

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **`storeU_mem` with the fetch view kept** (`writeCall_postF` as the store's post). -/
theorem storeU_memF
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
    (hcyc : InstrCycle real inv s t)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    {f : Form} (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks)
    (x : D.Fields) (hx : D.encode x = w)
    (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off)
    (hRn : Rn.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st (storeVA Rn off st.regs)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false true Dc st.regs)
          (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) false false ∧
        isAligned (storeVA Rn off st.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) = true)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set see sExec.regs ∧ st.mem = sExec.mem ∧
      (PlannedWritePost st (storeVA Rn off st.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
        (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt st.regs)) t1 ∧
      (IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint st →
        WriteNoAlias st (storeVA Rn off st.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) →
        FetchKept st t1)) ∧
      sMid.mem = t1.mem ∧ sMid.regs = storeRegs t1.regs ∧
      EndOfInstructionPost sMid t ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs := by
  refine storeU_instr I hI hCL hS4 hP hClean hDraws H hcyc w hfw D hdata hcf E see ks hc x hx
    dsz Rn Rt off hE hRn hpure _ (fun s0 hr => ⟨(hready s0 hr).1, fun st Dc est mst => ?_⟩)
    endFp hend
  obtain ⟨hW, hal⟩ := (hready s0 hr).2 st Dc est mst
  obtain ⟨t', hrun, hpost⟩ := writeCall_postF hW rfl rfl hal _
  refine ⟨t', ?_, hpost⟩
  rw [← est]
  exact hrun


/-- **`writePCall_post` with the fetch view kept** (the pair store; the plan fold is
`storePairQ_regs`'s). -/
theorem writePCall_postF {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    (hW : IsaWitness.Std.Leak.WriteReady s va acc n true false)
    (hgpr : acc.acctype = AccessType.AccessType_GPR)
    (hplain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (hal2 : isAligned va (n / 2) = true) (hq : inQuantity16 va n)
    (w : BitVec (n * 8)) :
    ∃ t, (Mem.Call.writeP va n acc true w).run s = .ok () t ∧ PlannedWritePost s va n w t ∧
      (IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s → WriteNoAlias s va n →
        FetchKept s t) := by
  obtain ⟨t, hrun, hpost⟩ := writePCall_post hW hgpr hplain hal2 hq w
  refine ⟨t, hrun, hpost, fun _ hna x hx => ?_⟩
  obtain ⟨C, plan, I, A, M, -, pairSize, scope, planEq, planOk, little, -, -, hlow⟩ := hW
  have size := (pairSize rfl).1
  obtain ⟨hmmio, hwrapP, hdesc⟩ := planOk
  have hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false
      := by rw [hgpr]; rfl
  obtain ⟨t2, hok, hregs, hmem, -⟩ := storePairQ_regs s va acc n false w C plan I
    (storeAcc_of_data ⟨A.data, A.write, A.read, A.plain⟩ hplain) M size hal2 hq planEq hmmio
    hwrapP hdesc little hv
  have hrun2 : (Mem.Call.writeP va n acc true w).run s = .ok () t2 := by
    simpa only [Mem.Call.run, Mem_set__1, Sail.BitVec.castWidth_eq] using hok
  rw [hrun] at hrun2
  cases hrun2
  obtain ⟨-, hA2, -⟩ := hna
  have hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some C := fun i hi => (scope i hi).cfg
  have entry (p) (hp : p ∈ plan) : ∃ j < n, p = plan[j]! := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have len := IsaWitness.Std.Leak.PlanProof.write_length planEq
    exact ⟨j, by omega, by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl⟩
  have view (j : Nat) (hj : j < n) :=
    IsaWitness.Std.Leak.TypedMem.Recovered.entryView planEq hcfg hj
  have hxC : cfgAt s x = some C := by
    rw [UserView.cfgAt_sameVARange s x va (by rw [hx, hlow])]
    exact I.cfg
  refine fetchPA_locality s t (fun key => ∃ p ∈ plan, p.1 = key) (plan.filterMap Prod.snd) x C
    (IsaWitness.Std.Translate.Proof.cfgAt_regs_only s t x hregs)
    (writePlan_validUpdates planEq hcfg) ?_ hxC ?_
  · intro key outside
    rw [hmem]
    exact storeFold_outside_data C.ee
      (fun i => (w.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8) plan key s.mem
      (fun p hp he => outside ⟨p, hp, he⟩)
  · intro d hd i hi ⟨p, hp, he⟩
    obtain ⟨j, hj, rfl⟩ := entry p hp
    exact hA2 j hj _ (view j hj).1 x C fetchAcc hxC d hd ⟨by omega, by omega⟩

/-- `storeU_memB` (SP-base) with the fetch view kept. -/
theorem storeU_memBF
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
    (hcyc : InstrCycle real inv s t)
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
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set see sExec.regs ∧ st.mem = sExec.mem ∧
      (PlannedWritePost st (storeVAB Rn off st.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
        (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt st.regs)) t1∧
        (IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint st →
          WriteNoAlias st (storeVAB Rn off st.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) →
          FetchKept st t1)) ∧
      sMid.mem = t1.mem ∧ sMid.regs = storeRegs t1.regs ∧
      EndOfInstructionPost sMid t ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs := by
  refine storeU_instrB I hI hCL hS4 hP hClean hDraws H hcyc w hfw D hdata hcf E see ks hc x hx
    dsz Rn Rt off hE hpure _ (fun s0 hr => ⟨(hready s0 hr).1, (hready s0 hr).2.1,
      fun st Dc est mst => ?_⟩)
    endFp hend
  obtain ⟨hW, hal⟩ := (hready s0 hr).2.2 st Dc est mst
  obtain ⟨t', hrun, hpost⟩ := writeCall_postF hW rfl rfl hal _
  refine ⟨t', ?_, hpost⟩
  rw [← est]
  exact hrun

/-- `stpOff_mem` with the fetch view kept. -/
theorem stpOff_memF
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
    (hcyc : InstrCycle real inv s t)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Forms.LoadStore.StpOffset.form)
    (x : Forms.LoadStore.StpOffset.Fields) (hx : Forms.LoadStore.StpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpOffset.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs :=
        (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs) } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
        (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs →
        st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st
          (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpOffset.tc x) D st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true false ∧
        isAligned (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 / 2) = true ∧
        inQuantity16 (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64))
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex sExec.regs ∧
      st.mem = sExec.mem ∧
      (PlannedWritePost st (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) (stpData x.Rt x.Rt2 st.regs) t1∧
        (IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint st →
          WriteNoAlias st (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
              (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) →
          FetchKept st t1)) ∧
      sMid.mem = t1.mem ∧
      sMid.regs = stpRegs x.Rn false (baseVal x.Rn
        (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex sExec.regs) +
          Forms.LoadStore.StpOffset.offset x) t1.regs ∧ EndOfInstructionPost sMid t ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs := by
  refine stpOff_instr I hI hCL hS4 hP hClean hDraws H hcyc w hfw hcf x hx hsf hov hpure _
    (fun s0 hr => ⟨(hready s0 hr).1, (hready s0 hr).2.1, (hready s0 hr).2.2.1,
      fun st D est mst => ?_⟩) endFp hend
  obtain ⟨hW, hal2, hq⟩ := (hready s0 hr).2.2.2 st D est mst
  obtain ⟨t', hrun, hpost⟩ := writePCall_postF hW rfl rfl hal2 hq _
  refine ⟨t', ?_, hpost⟩
  rw [← est]
  exact hrun

/-- `stpPre_mem` with the fetch view kept. -/
theorem stpPre_memF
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
    (hcyc : InstrCycle real inv s t)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Forms.LoadStore.StpPre.form)
    (x : Forms.LoadStore.StpPre.Fields) (hx : Forms.LoadStore.StpPre.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpPre.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs :=
        (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs) } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
        (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs →
        st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st
          (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpPre.tc x) D st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true false ∧
        isAligned (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 / 2) = true ∧
        inQuantity16 (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64))
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex sExec.regs ∧
      st.mem = sExec.mem ∧
      (PlannedWritePost st (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) (stpData x.Rt x.Rt2 st.regs) t1∧
        (IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint st →
          WriteNoAlias st (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
              (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) →
          FetchKept st t1)) ∧
      sMid.mem = t1.mem ∧
      sMid.regs = stpRegs x.Rn true (baseVal x.Rn
        (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex sExec.regs) +
          Forms.LoadStore.StpPre.offset x) t1.regs ∧ EndOfInstructionPost sMid t ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs := by
  refine stpPre_instr I hI hCL hS4 hP hClean hDraws H hcyc w hfw hcf x hx hsf hov hpure _
    (fun s0 hr => ⟨(hready s0 hr).1, (hready s0 hr).2.1, (hready s0 hr).2.2.1,
      fun st D est mst => ?_⟩) endFp hend
  obtain ⟨hW, hal2, hq⟩ := (hready s0 hr).2.2.2 st D est mst
  obtain ⟨t', hrun, hpost⟩ := writePCall_postF hW rfl rfl hal2 hq _
  refine ⟨t', ?_, hpost⟩
  rw [← est]
  exact hrun

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
