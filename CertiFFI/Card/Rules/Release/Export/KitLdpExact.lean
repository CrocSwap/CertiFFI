/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitStpExact
public import CertiFFI.Card.Rules.Release.Export.KitTwoRunStep

/-! Exact state at the paired load, including the occurrence counters of the prefix. -/
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.SvebM1b (run_peek run_setRegs run_test)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.KitLdpExact
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.KitLdpPost
set_option autoImplicit false


open CertiFFI.Card.Rules.Release.Export.KitStp
open CertiFFI.Card.Rules.Release.Export.KitTwoRunStep
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

open IsaWitness.Forms.Impl.LdstKit
open CertiFFI.Card.Rules.Release.Export.KitStpExact

def enter (rn : BitVec 5) (s : State) :=
  let u := bumpState 769 (bumpState 4458 (bumpState 4457 (bumpState 4456 s)))
  let w := skipState (IsaWitness.Forms.Impl.Mem.accSites u.regs) u
  skipState (spSites rn w.regs) w

def after (t : State) :=
  let w := bumpState 739 t
  bumpState 667 (skipState (regime0Sites w.regs) w)

def address (post : Bool) (rn : BitVec 5) (off : BitVec 64) (s : State) :=
  if post then baseVal rn s.regs else baseVal rn s.regs + off

def putPair (width : Nat) (rt rt2 : BitVec 5) (v : BitVec (pbytes2 width * 8)) (r : Regs) :=
  let h := halves width (bigEnd r) (Sail.BitVec.castWidth v)
  IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 rt2 (pval false h.2)
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 rt (pval false h.1) r)

def complete (r : Regs) :=
  if Register.SPESampleInFlight.get r then speGPR r else r

def result (width : Nat) (post : Bool) (rn rt rt2 : BitVec 5) (off : BitVec 64)
    (s : State) (v : BitVec (pbytes2 width * 8)) (r : Regs) :=
  let q := putPair width rt rt2 v r
  let a := baseVal rn s.regs + off
  complete (if post then
    if rn.toNat = 31 then {q with SP_EL0 := a}
    else IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 rn a q
    else q)

theorem run (width : Nat) (Rn Rt Rt2 : BitVec 5) (off : BitVec 64) (post tc : Bool) (s : State)
    (hsp : Rn.toNat = 31 → spBad s.regs = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (D : AccessDescriptor) (hd : drawn s D)
    (v : BitVec (pbytes2 width * 8)) (t1 : State)
    (hc : (Call.mem (Mem.Call.readP (address post Rn off s) (pbytes2 width)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D s.regs) true)).run
          (enter Rn s) = .ok v t1) :
    (pairLoadProg width false Rn Rt Rt2 off post post false false tc).run s =
      .ok () {after t1 with regs := result width post Rn Rt Rt2 off s v t1.regs} := by
  let s4 := bumpState 769 (bumpState 4458 (bumpState 4457 (bumpState 4456 s)))
  let s5 := skipState (IsaWitness.Forms.Impl.Mem.accSites s4.regs) s4
  let s6 := skipState (spSites Rn s5.regs) s5
  have e5 : s5.regs = s.regs := KitTwoRunStep.skipState_regs _ _
  have e6 : s6.regs = s.regs := (KitTwoRunStep.skipState_regs _ _).trans e5
  have e9 : (bumpState 667 (skipState (regime0Sites (bumpState 739 t1).regs) (bumpState 739 t1))).regs = t1.regs := KitTwoRunStep.skipState_regs _ _
  unfold drawn at hd
  dsimp only at hd
  unfold pairLoadProg
  rw [bump,bump,bump]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [hd,skip,run_peek,base Rn s5 (fun h => by rw [e5]; exact hsp h),run_test]
  have hl : (featureAt s6.regs .FEAT_LSE2 && !false) = true := by rw [e6,hlse]; rfl
  rw [ite_eq_left hl]
  have hbv : baseVal Rn s5.regs = baseVal Rn s.regs := by rw [e5]
  rw [hbv,run_call _ _ _ v t1 (by
    unfold enter at hc
    change (Call.mem (Mem.Call.readP _ _ _ true)).run s6 = _
    rw [e5]
    unfold address at hc
    cases post <;> exact hc)]
  unfold bigEndProg
  rw [bump,skip,bump,run_peek,e9]
  unfold setPair wbTail setBase speTail setX
  cases post
  · simp only [Bool.false_eq_true,ite_false,result]
    rw [run_setRegs, run_setRegs, run_test]
    split
    · rename_i hs
      rw [run_setRegs]
      simp only [complete,putPair,e9] at hs ⊢
      simp only [hs,↓reduceIte]
      rfl
    · rename_i hs
      simp only [complete,putPair,e9] at hs ⊢
      simp only [Bool.not_eq_true] at hs
      simp only [hs,Bool.false_eq_true,↓reduceIte]
      rfl
  · simp only [Bool.false_eq_true,ite_false,ite_true,result]
    rw [run_setRegs, run_setRegs]
    by_cases hR : Rn.toNat = 31
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hR)]
      unfold IsaWitness.Forms.Impl.LdstKit.setSP
      rw [run_setRegs, run_test]
      split
      · rename_i hs
        rw [run_setRegs]
        simp only [complete, putPair, hR, ite_true, e9] at hs ⊢
        simp only [hs, ↓reduceIte]
        rfl
      · rename_i hs
        simp only [complete, putPair, hR, ite_true, e9] at hs ⊢
        simp only [Bool.not_eq_true] at hs
        simp only [hs, Bool.false_eq_true, ↓reduceIte]
        rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hR)]
      rw [run_setRegs, run_test]
      split
      · rename_i hs
        rw [run_setRegs]
        simp only [complete, putPair, hR, ite_false, e9] at hs ⊢
        simp only [hs, ↓reduceIte]
        rfl
      · rename_i hs
        simp only [complete, putPair, hR, ite_false, e9] at hs ⊢
        simp only [Bool.not_eq_true] at hs
        simp only [hs, Bool.false_eq_true, ↓reduceIte]
        rfl
open IsaWitness.Std.TwoRun IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore

theorem regimes [Reads.Facts] {r q : Regs} (h : Agree sysReadsNs r q) :
    regime0Sites r = regime0Sites q := by
  have e := sites_eq_ns (0#5) h
  unfold prefixSites spSites at e
  rw [accSites_eq_ns h] at e
  simp only [show (0#5).toNat ≠ 31 by decide, ↓reduceIte] at e
  exact List.append_cancel_left (List.append_cancel_right e)

def entrySites (rn : BitVec 5) (r : Regs) :=
  [4456,4457,4458,769] ++ IsaWitness.Forms.Impl.Mem.accSites r ++ spSites rn r

theorem enter_eq (rn : BitVec 5) (s : State) :
    enter rn s = skipState (entrySites rn s.regs) s := by
  let u := bumpState 769 (bumpState 4458 (bumpState 4457 (bumpState 4456 s)))
  have eq : (skipState (IsaWitness.Forms.Impl.Mem.accSites u.regs) u).regs = s.regs :=
    KitTwoRunStep.skipState_regs _ _
  unfold enter
  dsimp only
  rw [eq]
  unfold entrySites skipState
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem after_eq (s : State) :
    after s = skipState ([739] ++ regime0Sites s.regs ++ [667]) s := by
  unfold after skipState
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem enter_low [Reads.Facts] (rn : BitVec 5) {s t : State} {L : Lab} (lo : Low L s t)
    (sys : Agree sysReadsNs s.regs t.regs) : Low L (enter rn s) (enter rn t) := by
  rw [enter_eq,enter_eq]
  unfold entrySites spSites
  rw [accSites_eq_ns sys,regimes sys]
  refine ⟨?_, ?_, skipState_choiceOcc_congr _ lo.occ, ?_, ?_, ?_⟩
  all_goals simp only [KitTwoRunStep.skipState_regs, skipState_choiceState, skipState_mem]
  · exact lo.regs
  · exact lo.choice
  · exact lo.mem
  · exact lo.inv
  · exact lo.inv'

theorem after_occ [Reads.Facts] {s t : State} (occ : s.choiceOcc = t.choiceOcc)
    (sys : Agree sysReadsNs s.regs t.regs) : (after s).choiceOcc = (after t).choiceOcc := by
  rw [after_eq,after_eq,regimes sys]
  exact skipState_choiceOcc_congr _ occ

end CertiFFI.Card.Rules.Release.Export.KitLdpExact
end
