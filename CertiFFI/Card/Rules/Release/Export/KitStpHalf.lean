/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitStp
public import CertiFFI.Card.Rules.Release.Export.KitStoreUMem
public import IsaWitness.ModelIface.Arch.Export.WritePCallHalf

public import CertiFFI.Card.Rules.Release.Export.KitStpGpr

/-! # Half-aligned STP
The two registers may span two 16-byte quantities. Each register is naturally aligned. -/
open IsaWitness.Release.Export.KitLdpPost (baseVal)
@[expose] public noncomputable section
open CertiFFI.Card.Execution.Std.Leak.TypedMem.Recovered
open CertiFFI.Card.Rules.Release.Export.KitL1
open CertiFFI.Card.Rules.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.KitStore
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.KitLoad
open CertiFFI.Card.Rules.Release.Export.KitMem
set_option autoImplicit false

variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]

/-- **A planned pair store call's post** (`Mem.Call.writeP`, pair; including crossing pairs,
`va` aligned to `n / 2`). -/
theorem writePCallHalf_post {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    (hW : IsaWitness.Std.Leak.WriteReady s va acc n true false)
    (hgpr : acc.acctype = AccessType.AccessType_GPR)
    (hplain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (hal2 : isAligned va (n / 2) = true)
    (w : BitVec (n * 8)) :
    ∃ t, (Mem.Call.writeP va n acc true w).run s = .ok () t ∧ PlannedWritePost s va n w t := by
  obtain ⟨C, plan, I, A, M, -, pairSize, scope, planEq, planOk, little, -, -, hlow⟩ := hW
  have size := (pairSize rfl).1
  obtain ⟨t, hrun, hregs⟩ :=
    writePCallPlanHalf I A M size scope planEq planOk little hgpr hplain hal2 w
  refine ⟨t, hrun, hregs, fun _ hna => ?_⟩
  obtain ⟨hA1, hA2, hA3⟩ := hna
  have hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some C := fun i hi => (scope i hi).cfg
  have len := IsaWitness.Std.Leak.PlanProof.write_length planEq
  have entry (p) (hp : p ∈ plan) : ∃ j < n, p = plan[j]! := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    exact ⟨j, by omega, by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl⟩
  have view (j : Nat) (hj : j < n) :=
    CertiFFI.Card.Execution.Std.Leak.TypedMem.Recovered.entryView planEq hcfg hj
  have away : ∀ p ∈ plan, ∀ (y : BitVec 64) (c' : Cfg) (ac : Access), cfgAt s y = some c' →
      ∀ d ∈ (translate c' (memOf s) ac y).reads, ∀ i < 8, p.1 ≠ d + i := by
    intro p hp y c' ac hc d hd i hi he
    obtain ⟨j, hj, rfl⟩ := entry p hp
    exact hA2 j hj _ (view j hj).1 y c' ac hc d hd ⟨by omega, by omega⟩
  obtain ⟨t', hrun', -, hback, hout⟩ :=
    writePCallViewHalf I A M size scope planEq planOk little hgpr hplain hal2 hlow away w
  rw [hrun] at hrun'
  cases hrun'
  refine ⟨fun x hx hnot => hout x hx (fun pa hpa => ⟨?_, ?_⟩),
    fun j hj => hback j hj (view j hj).1⟩
  · intro p hp he
    obtain ⟨j, hj, rfl⟩ := entry p hp
    exact hnot (hA1 x hx j hj pa (by rw [← he]; exact (view j hj).1) hpa)
  · intro u hu i hi
    obtain ⟨p, hp, hpu⟩ := List.mem_filterMap.mp hu
    obtain ⟨k, hk, rfl⟩ := entry p hp
    exact hA3 x pa hx hpa k hk C _ (hcfg k hk) u.addr ((view k hk).2.2 u hpu) i hi

end CertiFFI.Card.Rules.Release.Export.KitStore

namespace CertiFFI.Card.Rules.Release.Export.KitStp
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.KitMem CertiFFI.Card.Rules.Release.Export.KitStore
set_option autoImplicit false

variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **L3 `stpOffHalf_mem`**: `stpOff_instr` with the pair post (`writePCallHalf_post`), from
a per-state `WriteReady` (pair), the write aligned to 8, the SP
check and `FEAT_LSE2` (reviewer-3 S4: the `.ok` obligation explicit at every reachable state). -/
theorem stpOffHalf_mem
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
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 / 2) = true)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex sExec.regs ∧
      st.mem = sExec.mem ∧
      PlannedWritePost st (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) (stpData x.Rt x.Rt2 st.regs) t1 ∧
      sMid.mem = t1.mem ∧
      sMid.regs = stpRegs x.Rn false (baseVal x.Rn
        (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex sExec.regs) +
          Forms.LoadStore.StpOffset.offset x) t1.regs ∧ EndOfInstructionPost sMid t ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs := by
  refine stpOff_instr I hI hCL hS4 hP hClean hDraws H hcyc w hfw hcf x hx hsf hov hpure _
    (fun s0 hr => ⟨(hready s0 hr).1, (hready s0 hr).2.1, (hready s0 hr).2.2.1,
      fun st D est mst => ?_⟩) endFp hend
  obtain ⟨hW, hal2⟩ := (hready s0 hr).2.2.2 st D est mst
  obtain ⟨t', hrun, hpost⟩ := writePCallHalf_post hW rfl rfl hal2 _
  refine ⟨t', ?_, hpost⟩
  rw [← est]
  exact hrun

theorem stpOffHalf_gpr
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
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
    (hcf : classifyForm w = some Forms.LoadStore.StpOffset.form)
    (x : Forms.LoadStore.StpOffset.Fields) (hx : Forms.LoadStore.StpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpOffset.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs)
          } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.StpOffset.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex
          s0.regs) = false ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs →
        st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st
          (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpOffset.tc x) D st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true false ∧
        isAligned (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 / 2) = true)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (st t1 : State),
      PlannedWritePost st (baseVal x.Rn s.regs + Forms.LoadStore.StpOffset.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt s.regs)
          (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt2 s.regs)) t1 ∧
      t.mem = t1.mem ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = s.regs.gpr ∧ t.regs.SP_EL0 = s.regs.SP_EL0 := by
  obtain ⟨sExec, st, t1, hp, est, mst, ⟨hPv, hbe⟩, hmt, hpc, ha⟩ :=
    stpOff_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw hcf x hx hsf hov hpure
      (fun st t => PlannedWritePost st (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) (stpData x.Rt x.Rt2 st.regs) t ∧
        IsaWitness.Forms.Impl.LdstKit.bigEnd st.regs = false)
      (fun s0 hr => by
        obtain ⟨hb, hsp, hl, hbe, hc⟩ := hready s0 hr
        refine ⟨hb, hsp, hl, fun st D e m => ?_⟩
        obtain ⟨hW, hal2⟩ := hc st D e m
        obtain ⟨t', hrun, hpost⟩ := writePCallHalf_post hW rfl rfl hal2 _
        refine ⟨t', ?_, hpost, by rw [e]; exact hbe⟩
        rw [← e]
        exact hrun)
      (fun st t hpost => by rw [hpost.1.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hp
  have hspE : sExec.regs.SP_EL0 = s.regs.SP_EL0 := by
    simpa [projRegs] using congrArg UserRegs.sp hp
  have hbase : baseVal x.Rn st.regs = baseVal x.Rn s.regs := by
    rw [est, baseVal_see]; exact baseVal_congr _ hg hspE
  have hsg : st.regs.gpr = s.regs.gpr := by rw [est, see_gpr, hg]
  have hdata : stpData x.Rt x.Rt2 st.regs = stpLE
      (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt s.regs)
      (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt2 s.regs) := by
    rw [stpData_le _ _ _ hbe, storeData_congr 64 x.Rt hsg, storeData_congr 64 x.Rt2 hsg]
  have hsee : ∀ r : Regs, (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex r).SP_EL0 =
      r.SP_EL0 := fun _ => rfl
  refine ⟨st, t1, hbase ▸ hdata ▸ hPv, hmt, hpc, ?_, ?_⟩
  · rw [gpr_of_endAgree ha, stpRegs_gpr, hPv.1, est, see_gpr, hg, baseVal_see,
      baseVal_congr _ hg hspE]
    simp only [Bool.false_eq_true, false_and, ite_false]
  · rw [(CertiFFI.Card.Rules.Release.Export.KitL1.kept_of_endAgree ha).1, stpRegs_sp, hPv.1, est,
      baseVal_see, baseVal_congr _ hg hspE, hsee, hspE]
    simp only [Bool.false_eq_true, false_and, ite_false]

end CertiFFI.Card.Rules.Release.Export.KitStp
