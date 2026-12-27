/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitStp
public import CertiFFI.Card.Rules.Release.Export.KitTwoRunStep

/-! Exact state at the paired store, including the occurrence counters of the prefix. -/
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.SvebM1b (run_peek run_setRegs run_test)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.KitStpExact
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.KitLdpPost
set_option autoImplicit false


open CertiFFI.Card.Rules.Release.Export.KitStp
open CertiFFI.Card.Rules.Release.Export.KitTwoRunStep
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

theorem bump (k : Nat) (s : State) (p : Prog) :
    (Prog.bump k p).run s = p.run (bumpState k s) := rfl

theorem skip (ks : Regs → List Nat) (s : State) (p : Prog) :
    (Prog.skip ks p).run s = p.run (skipState (ks s.regs) s) := by
  have h := skipSites_eq_skipState (ks s.regs) s
  show (do let s ← get; skipSites (ks s.regs); p.run) s = p.run _
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h]

def drawn (s : State) (D : AccessDescriptor) : Prop :=
  let u := bumpState 4458 (bumpState 4457 (bumpState 4456 s))
  ∀ k : ModelGen.AccessDescriptor.ty → Prog,
    (Prog.choose 769 (Undef.model ModelGen.AccessDescriptor) k).run u =
      (k D).run (bumpState 769 u)

theorem both {s t : State} (cs : s.choiceState = t.choiceState)
    (oc : s.choiceOcc = t.choiceOcc) :
    ∃ D, (∀ k : ModelGen.AccessDescriptor.ty → Prog,
      (Prog.choose 769 (Undef.model ModelGen.AccessDescriptor) k).run s =
        (k D).run (bumpState 769 s)) ∧
      (∀ k : ModelGen.AccessDescriptor.ty → Prog,
      (Prog.choose 769 (Undef.model ModelGen.AccessDescriptor) k).run t =
        (k D).run (bumpState 769 t)) := by
  cases s
  cases t
  cases cs
  cases oc
  exact ⟨_,fun _ => rfl,fun _ => rfl⟩

theorem paired {s t : State} (cs : s.choiceState = t.choiceState)
    (oc : s.choiceOcc = t.choiceOcc) : ∃ D, drawn s D ∧ drawn t D := by
  unfold drawn
  apply both
  · exact cs
  simp only [bumpState,oc]

open IsaWitness.Forms.Impl.LdstKit

/-- The stack-base check consumes a draw and an endian-dependent regime prefix. -/
def spSites (Rn : BitVec 5) (r : Regs) : List Nat :=
  if Rn.toNat = 31 then 1352 :: (regime0Sites r ++ [667]) else []

def prefixSites (Rn : BitVec 5) (r : Regs) : List Nat :=
  [4456,4457,4458,769] ++ IsaWitness.Forms.Impl.Mem.accSites r ++ spSites Rn r ++
    [4459,739] ++ regime0Sites r ++ [667]

def before (Rn : BitVec 5) (s : State) := skipState (prefixSites Rn s.regs) s

theorem base (Rn : BitVec 5) (s : State)
    (rn : Rn.toNat = 31 → spBad s.regs = false) (k : BitVec 64 → Prog) :
    (baseProg Rn k).run s =
      (k (baseVal Rn s.regs)).run (skipState (spSites Rn s.regs) s) := by
  unfold baseProg spSites
  by_cases h : Rn.toNat = 31
  · let t := skipState (regime0Sites (bumpState 1352 s).regs ++ [667]) (bumpState 1352 s)
    have eq : t.regs = s.regs := KitTwoRunStep.skipState_regs _ _
    have ok : spBad t.regs = false := eq.symm ▸ rn h
    rw [ite_eq_left h, ite_eq_left h]
    unfold spCheckProg
    rw [bump,skip,run_test,ok]
    simp only [Bool.false_eq_true,ite_false]
    rw [run_peek,eq]
    simp only [baseVal,h,ite_true]
    rfl
  rw [ite_eq_right h, ite_eq_right h,run_peek]
  simp only [baseVal,h,ite_false]
  rfl

def dataAt (width : Nat) (rt rt2 : BitVec 5) (r : Regs) :
    BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 width * 8) :=
  Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.pairFull width
    (IsaWitness.Forms.Impl.LdstKit.bigEnd r)
    (IsaWitness.Forms.Impl.LdstKit.storeData width rt r)
    (IsaWitness.Forms.Impl.LdstKit.storeData width rt2 r))

theorem pair_run (width : Nat) (post : Bool) (Rn Rt Rt2 : BitVec 5) (off : BitVec 64) (wb tc : Bool) (s : State)
    (hsp : Rn.toNat = 31 → spBad s.regs = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (D : AccessDescriptor) (hd : drawn s D)
    (P : State → State → Prop)
    (hcall : ∀ (st : State), st.regs = s.regs → st.mem = s.mem → st = before Rn s →
      ∃ t, (Call.mem (Mem.Call.writeP (if post then baseVal Rn s.regs else baseVal Rn s.regs + off)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 width)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false tc D s.regs) true
        (dataAt width Rt Rt2 s.regs))).run st = .ok () t ∧ P st t) :
    ∃ t1, P (before Rn s) t1 ∧
      (IsaWitness.Forms.Impl.LdstKit.pairStoreProg width Rn Rt Rt2 off post wb false false
          tc).run s =
        .ok () { t1 with regs := stpRegs Rn wb (baseVal Rn s.regs + off) t1.regs } := by

  let s3 := bumpState 4458 (bumpState 4457 (bumpState 4456 s))
  have h4 := hd; unfold drawn at h4; dsimp only at h4
  let s4 := bumpState 769 s3
  let s5 := skipState (IsaWitness.Forms.Impl.Mem.accSites s4.regs) s4
  let s6 := skipState (spSites Rn s5.regs) s5
  let s8 := bumpState 739 (bumpState 4459 s6)
  let s9 := skipState (regime0Sites s8.regs) s8
  let s10 := bumpState 667 s9
  have e5 : s5.regs = s.regs := KitTwoRunStep.skipState_regs _ _
  have e6 : s6.regs = s.regs := (KitTwoRunStep.skipState_regs _ _).trans e5
  have e10 : s10.regs = s.regs := (KitTwoRunStep.skipState_regs _ s8).trans e6
  have f10 : s10.mem = s.mem := (skipState_mem _ s8).trans ((skipState_mem _ s5).trans (skipState_mem _ s4))
  have eb : s10 = before Rn s := by
    have e8 : s8.regs = s.regs := e6
    unfold before prefixSites skipState
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    unfold s10 s9
    rw [e8]
    unfold s8 s6
    rw [e5]
    rfl
  obtain ⟨t1, hc, hP⟩ := hcall s10 e10 f10 eb
  refine ⟨t1, eb ▸ hP, ?_⟩
  unfold pairStoreProg
  rw [bump, bump, bump]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [h4, skip, run_peek, base Rn s5 (fun h => by rw [e5]; exact hsp h)]
  unfold IsaWitness.Forms.Impl.LdstKit.storeDataProg
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  rw [run_peek, run_peek, run_test]
  have hl : featureAt s6.regs .FEAT_LSE2 = true := by rw [e6, hlse]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hl), bump]
  unfold IsaWitness.Forms.Impl.LdstKit.bigEndProg
  rw [bump, skip, bump, run_peek]
  rw [run_call _ _ _ () t1 (by
    rw [e10, e6, e5]
    unfold s10 s9 s8 s6 at hc
    rw [e5] at hc
    cases post <;> exact hc)]
  unfold IsaWitness.Forms.Impl.LdstKit.wbTail IsaWitness.Forms.Impl.LdstKit.setBase
    IsaWitness.Forms.Impl.LdstKit.speTail IsaWitness.Forms.Impl.LdstKit.setX
  rw [e5]
  cases wb
  · simp only [Bool.false_eq_true, ite_false]
    rw [run_test]
    split
    · rename_i hs
      rw [run_setRegs]
      simp only [stpRegs, Bool.false_eq_true, ite_false] at hs ⊢
      simp only [hs, ↓reduceIte]
      rfl
    · rename_i hs
      simp only [stpRegs, Bool.false_eq_true, ite_false] at hs ⊢
      simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rfl
  · simp only [ite_true, Bool.false_eq_true, ite_false]
    by_cases hR : Rn.toNat = 31
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hR)]
      unfold IsaWitness.Forms.Impl.LdstKit.setSP
      rw [run_setRegs, run_test]
      split
      · rename_i hs
        rw [run_setRegs]
        simp only [stpRegs, hR, ite_true] at hs ⊢
        simp only [hs, ↓reduceIte]
        rfl
      · rename_i hs
        simp only [stpRegs, hR, ite_true] at hs ⊢
        simp only [Bool.not_eq_true] at hs
        simp only [hs, Bool.false_eq_true, ↓reduceIte]
        rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hR)]
      rw [run_setRegs, run_test]
      split
      · rename_i hs
        rw [run_setRegs]
        simp only [stpRegs, hR, ite_false, ite_true] at hs ⊢
        simp only [hs, ↓reduceIte]
        rfl
      · rename_i hs
        simp only [stpRegs, hR, ite_false, ite_true] at hs ⊢
        simp only [Bool.not_eq_true] at hs
        simp only [hs, Bool.false_eq_true, ↓reduceIte]
        rfl

open IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore

theorem sites_eq [Reads.Facts] (Rn : BitVec 5) {r r' : Regs} (h : IsaWitness.Std.LdstKit.SysEq r r') :
    prefixSites Rn r = prefixSites Rn r' := by
  unfold prefixSites spSites
  rw [show IsaWitness.Forms.Impl.Mem.accSites r = IsaWitness.Forms.Impl.Mem.accSites r' from Reads.Facts.accSites_agree h,
    show regime0Sites r = regime0Sites r' from Reads.Facts.regime0Sites_agree h]

open IsaWitness.Forms.TwoRun

private def maskSubclass (r : Regs) : Regs := { r with bank_BitVec_8 := fun _ => 0 }

private theorem masked {r r' : Regs} (h : Agree sysReadsNs r r') :
    IsaWitness.Std.LdstKit.SysEq (maskSubclass r) (maskSubclass r') where
  feat := by
    have e := congrArg (fun q : Regs => q.FeatureImpl)
      (h _ (by decide : Loc.field .FeatureImpl ∈ sysReadsNs))
    simpa [maskSubclass, Loc.copy] using e
  sp := by
    have e := congrArg (fun q : Regs => q.SP_EL0)
      (h _ (by decide : Loc.field .SP_EL0 ∈ sysReadsNs))
    simpa [maskSubclass, Loc.copy] using e
  tstate := by
    have e := congrArg (fun q : Regs => q.TSTATE)
      (h _ (by decide : Loc.field .TSTATE ∈ sysReadsNs))
    simpa [maskSubclass, Loc.copy] using e
  inflight := IsaWitness.Std.agree_bBool h .SPESampleInFlight (by decide)
  subclass := rfl
  b64 := fun k hk => IsaWitness.Std.agree_b64 h k (List.mem_append_right _ (List.mem_map.mpr ⟨k, hk, rfl⟩))

theorem accSites_eq_ns [Reads.Facts] {r r2 : Regs} (h : Agree sysReadsNs r r2) :
    IsaWitness.Forms.Impl.Mem.accSites r = IsaWitness.Forms.Impl.Mem.accSites r2 :=
  by
    have e := Reads.Facts.accSites_agree (masked h)
    exact e

theorem sites_eq_ns [Reads.Facts] (Rn : BitVec 5) {r r' : Regs} (h : Agree sysReadsNs r r') :
    prefixSites Rn r = prefixSites Rn r' := by
  have e := sites_eq Rn (masked h)
  exact e

theorem descriptor_eq [Reads.Facts] {r r' : Regs} (h : Agree sysReadsNs r r')
    (tc : Bool) (D : AccessDescriptor) :
    IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false tc D r =
      IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false tc D r' := by
  exact Reads.Facts.accGPR0_agree (masked h) .MemOp_STORE false tc D

theorem load_descriptor_eq [Reads.Facts] {r r' : Regs} (h : Agree sysReadsNs r r')
    (tc : Bool) (D : AccessDescriptor) :
    IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D r =
      IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D r' := by
  exact Reads.Facts.accGPR0_agree (masked h) .MemOp_LOAD false tc D

theorem before_low [Reads.Facts] (Rn : BitVec 5) {s t : State} {L : Lab} (lo : Low L s t)
    (sys : Agree sysReadsNs s.regs t.regs) : Low L (before Rn s) (before Rn t) := by
  unfold before
  rw [sites_eq_ns Rn sys]
  refine ⟨?_, ?_, skipState_choiceOcc_congr _ lo.occ, ?_, ?_, ?_⟩
  all_goals simp only [KitTwoRunStep.skipState_regs, skipState_choiceState, skipState_mem]
  · exact lo.regs
  · exact lo.choice
  · exact lo.mem
  · exact lo.inv
  · exact lo.inv'

theorem case_run (x : Forms.LoadStore.StpOffset.Fields) (p : Prog)
    (hp : ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.StpOffset.form.seeIndex [] (IsaWitness.Forms.Impl.EodCases.eodW b
          (stpOffProg x)))
    (s : State)
    (hbti : btiFault { s with regs := (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex
      s.regs) } = false)
    (hsp : x.Rn.toNat = 31 → spBad (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s.regs) = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (D : AccessDescriptor) (hd : drawn { s with regs := Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s.regs } D)
    (P : State → State → Prop)
    (hcall : ∀ (st : State),
      st.regs = Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s.regs → st.mem = s.mem →
      st = (before x.Rn { s with regs := Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s.regs }) →
      ∃ t, (Call.mem (Mem.Call.writeP (baseVal x.Rn
          (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s.regs) +
            Forms.LoadStore.StpOffset.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
          (Forms.LoadStore.StpOffset.tc x) D
          (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s.regs)) true
        (stpData x.Rt x.Rt2
          (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s.regs)))).run st =
        .ok () t ∧ P st t) :
    ∃ t1, P (before x.Rn { s with regs := Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s.regs }) t1 ∧
      p.run s = .ok () { t1 with regs := stpRegs x.Rn false (baseVal x.Rn (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s.regs) +
          Forms.LoadStore.StpOffset.offset x) t1.regs } := by
  obtain ⟨b, rfl⟩ := hp
  let s' : State := { s with regs := (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex
    s.regs) }
  have hrun : (IsaWitness.Forms.Impl.BtiStep.decodePrefix Forms.LoadStore.StpOffset.form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b (stpOffProg x))).run s = (stpOffProg x).run s' := by
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix IsaWitness.Forms.Impl.EodCases.eodW
    rw [run_setRegs]
    cases b
    · rfl
    · show (Prog.test btiFault _ _).run s' = _
      rw [run_test, hbti]
      rfl
  rw [hrun]
  exact pair_run 64 false x.Rn x.Rt x.Rt2 (Forms.LoadStore.StpOffset.offset x)
    false (Forms.LoadStore.StpOffset.tc x) s' hsp hlse D hd P hcall

theorem pre_run (x : Forms.LoadStore.StpPre.Fields) (p : Prog)
    (hp : ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.StpPre.form.seeIndex [] (IsaWitness.Forms.Impl.EodCases.eodW b
          (stpPreProg x)))
    (s : State)
    (hbti : btiFault { s with regs := (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex
      s.regs) } = false)
    (hsp : x.Rn.toNat = 31 → spBad (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s.regs) = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (D : AccessDescriptor) (hd : drawn { s with regs := Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s.regs } D)
    (P : State → State → Prop)
    (hcall : ∀ (st : State),
      st.regs = Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s.regs → st.mem = s.mem →
      st = (before x.Rn { s with regs := Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s.regs }) →
      ∃ t, (Call.mem (Mem.Call.writeP (baseVal x.Rn
          (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s.regs) +
            Forms.LoadStore.StpPre.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
          (Forms.LoadStore.StpPre.tc x) D
          (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s.regs)) true
        (stpData x.Rt x.Rt2
          (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s.regs)))).run st =
        .ok () t ∧ P st t) :
    ∃ t1, P (before x.Rn { s with regs := Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s.regs }) t1 ∧
      p.run s = .ok () { t1 with regs := stpRegs x.Rn true (baseVal x.Rn (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s.regs) +
          Forms.LoadStore.StpPre.offset x) t1.regs } := by
  obtain ⟨b, rfl⟩ := hp
  let s' : State := { s with regs := (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex
    s.regs) }
  have hrun : (IsaWitness.Forms.Impl.BtiStep.decodePrefix Forms.LoadStore.StpPre.form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b (stpPreProg x))).run s = (stpPreProg x).run s' := by
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix IsaWitness.Forms.Impl.EodCases.eodW
    rw [run_setRegs]
    cases b
    · rfl
    · show (Prog.test btiFault _ _).run s' = _
      rw [run_test, hbti]
      rfl
  rw [hrun]
  exact pair_run 64 false x.Rn x.Rt x.Rt2 (Forms.LoadStore.StpPre.offset x)
    true (Forms.LoadStore.StpPre.tc x) s' hsp hlse D hd P hcall

end CertiFFI.Card.Rules.Release.Export.KitStpExact
end
