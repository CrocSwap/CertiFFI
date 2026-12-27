/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitLoadExact
public import CertiFFI.Card.Rules.Release.Export.KitStorePost

/-! Exact occurrence counters and state for stack and post-index scalar memory accesses. -/
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.SvebM1b (run_peek run_setRegs run_test)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitScalarExact
open IsaWitness.Std.TwoRun IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Forms.Impl IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.KitStoreExact
open CertiFFI.Card.Rules.Release.Export.KitTwoRunStep
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

open CertiFFI.Card.Rules.Release.Export.KitLoad
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open CertiFFI.Card.Rules.Release.Export.KitStore (storeRegs)
open CertiFFI.Card.Rules.Release.Export.KitLoadPost (loadWbProg wbRegs)
open CertiFFI.Card.Rules.Release.Export.KitStorePost (storeWbProg baseRegs)

open Sail ArmFull

variable (l1 l2 : Nat)

def drawAt (s : State) (D : AccessDescriptor) : Prop :=
  let u := bumpState l2 (bumpState l1 s)
  ∀ k : ModelGen.AccessDescriptor.ty → Prog,
    (Prog.choose 769 (Undef.model ModelGen.AccessDescriptor) k).run u =
      (k D).run (bumpState 769 u)

theorem pairedAt {s t : State} (cs : s.choiceState = t.choiceState)
    (oc : s.choiceOcc = t.choiceOcc) : ∃ D, drawAt l1 l2 s D ∧ drawAt l1 l2 t D := by
  unfold drawAt
  apply KitStpExact.both
  · exact cs
  simp only [bumpState,oc]

def front (s : State) := skipState ([l1,l2,769] ++ IsaWitness.Forms.Impl.Mem.accSites s.regs) s

theorem front_low [Reads.Facts] {s t : State} {L : Lab} (lo : Low L s t)
    (sys : Agree sysReadsNs s.regs t.regs) : Low L (front l1 l2 s) (front l1 l2 t) := by
  unfold front
  rw [KitStpExact.accSites_eq_ns sys]
  refine ⟨?_, ?_, skipState_choiceOcc_congr _ lo.occ, ?_, ?_, ?_⟩
  all_goals simp only [KitTwoRunStep.skipState_regs, skipState_choiceState, skipState_mem]
  · exact lo.regs
  · exact lo.choice
  · exact lo.mem
  · exact lo.inv
  · exact lo.inv'

def start (rn : BitVec 5) (s : State) :=
  skipState (KitStpExact.spSites rn s.regs) (front l1 l2 s)

theorem regs (rn : BitVec 5) (s : State) : (start l1 l2 rn s).regs = s.regs :=
  (KitTwoRunStep.skipState_regs _ _).trans (KitTwoRunStep.skipState_regs _ _)

theorem loadOffset (dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (s : State) (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (D : AccessDescriptor) (hd : drawAt l1 l2 s D)
    (v : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8)) (t1 : State)
    (hc : (Call.mem (Mem.Call.read (baseVal Rn s.regs + off)
      (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false (Rn.toNat != 31) D s.regs))).run
      (start l1 l2 Rn s) = .ok v t1) :
    (IsaWitness.Forms.Impl.LdstKit.loadProg l1 l2 dsz regsz sg Rn Rt off false false false (Rn.toNat != 31)).run s =
      .ok () { t1 with regs := loadRegs Rt (IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg
        (Sail.BitVec.castWidth v)) t1.regs } := by
  unfold drawAt at hd
  dsimp only at hd
  let t := bumpState 769 (bumpState l2 (bumpState l1 s))
  let b := skipState (IsaWitness.Forms.Impl.Mem.accSites t.regs) t
  have eb : b.regs = s.regs := KitTwoRunStep.skipState_regs _ _
  have sp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad b.regs = false := by
    rw [eb]; exact hsp
  unfold IsaWitness.Forms.Impl.LdstKit.loadProg
  simp only [IsaWitness.Forms.Impl.LdstKit.wbTail, Bool.false_eq_true, ite_false]
  rw [KitStpExact.bump, KitStpExact.bump]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [hd, KitStpExact.skip, run_peek, KitStpExact.base Rn b sp]
  rw [eb]
  rw [run_call _ _ _ v t1 hc]
  unfold IsaWitness.Forms.Impl.LdstKit.setX IsaWitness.Forms.Impl.LdstKit.speTail
  rw [run_setRegs, run_test]
  split
  · rename_i hs
    rw [run_setRegs]
    simp only [loadRegs] at hs ⊢
    simp only [hs, ↓reduceIte]
    rfl
  · rename_i hs
    simp only [loadRegs] at hs ⊢
    simp only [Bool.not_eq_true] at hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem loadPost (dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (s : State) (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (D : AccessDescriptor) (hd : drawAt l1 l2 s D)
    (v : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8)) (t1 : State)
    (hc : (Call.mem (Mem.Call.read (baseVal Rn s.regs)
      (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D s.regs))).run
      (start l1 l2 Rn s) = .ok v t1) :
    (loadWbProg l1 l2 dsz regsz sg Rn Rt off true true).run s =
      .ok () { t1 with regs := wbRegs Rt Rn (IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg
        (Sail.BitVec.castWidth v)) (baseVal Rn s.regs + off) t1.regs } := by
  unfold drawAt at hd
  dsimp only at hd
  let t := bumpState 769 (bumpState l2 (bumpState l1 s))
  let b := skipState (IsaWitness.Forms.Impl.Mem.accSites t.regs) t
  have eb : b.regs = s.regs := KitTwoRunStep.skipState_regs _ _
  have sp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad b.regs = false := by
    rw [eb]; exact hsp
  unfold loadWbProg IsaWitness.Forms.Impl.LdstKit.loadProg
  rw [KitStpExact.bump, KitStpExact.bump]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [hd, KitStpExact.skip, run_peek, KitStpExact.base Rn b sp]
  rw [eb]
  rw [run_call _ _ _ v t1 hc]
  unfold IsaWitness.Forms.Impl.LdstKit.setX IsaWitness.Forms.Impl.LdstKit.wbTail
    IsaWitness.Forms.Impl.LdstKit.setBase IsaWitness.Forms.Impl.LdstKit.speTail
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [run_setRegs]
  by_cases hR : Rn.toNat = 31
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hR)]
    unfold IsaWitness.Forms.Impl.LdstKit.setSP
    rw [run_setRegs, run_test]
    split
    · rename_i hs
      rw [run_setRegs]
      simp only [wbRegs, hR, ite_true] at hs ⊢
      simp only [hs, ↓reduceIte]
      rfl
    · rename_i hs
      simp only [wbRegs, hR, ite_true] at hs ⊢
      simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hR)]
    unfold IsaWitness.Forms.Impl.LdstKit.setX
    rw [run_setRegs, run_test]
    split
    · rename_i hs
      rw [run_setRegs]
      simp only [wbRegs, hR, ite_false] at hs ⊢
      simp only [hs, ↓reduceIte]
      rfl
    · rename_i hs
      simp only [wbRegs, hR, ite_false] at hs ⊢
      simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rfl

theorem storeOffset (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (s : State) (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (D : AccessDescriptor) (hd : drawAt l1 l2 s D)
    (t1 : State)
    (hc : (Call.mem (Mem.Call.write (baseVal Rn s.regs + off)
      (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false (Rn.toNat != 31) D s.regs)
      (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt s.regs)))).run
      (start l1 l2 Rn s) = .ok () t1) :
    (IsaWitness.Forms.Impl.LdstKit.storeProg l1 l2 dsz Rn Rt off false false false false (Rn.toNat != 31)).run s =
      .ok () { t1 with regs := storeRegs t1.regs } := by
  unfold drawAt at hd
  dsimp only at hd
  let t := bumpState 769 (bumpState l2 (bumpState l1 s))
  let b := skipState (IsaWitness.Forms.Impl.Mem.accSites t.regs) t
  have eb : b.regs = s.regs := KitTwoRunStep.skipState_regs _ _
  have sp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad b.regs = false := by
    rw [eb]; exact hsp
  unfold IsaWitness.Forms.Impl.LdstKit.storeProg
  simp only [IsaWitness.Forms.Impl.LdstKit.wbTail, IsaWitness.Forms.Impl.LdstKit.storeDataProg, Bool.false_eq_true, ite_false]
  rw [KitStpExact.bump, KitStpExact.bump]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [hd, KitStpExact.skip, run_peek, KitStpExact.base Rn b sp]
  rw [eb]
  rw [run_peek]
  rw [run_call _ _ _ () t1 (by rw [KitTwoRunStep.skipState_regs, eb]; exact hc)]
  unfold IsaWitness.Forms.Impl.LdstKit.speTail
  rw [run_test]
  split
  · rename_i h
    rw [run_setRegs]
    simp only [storeRegs] at h ⊢
    simp only [h, ↓reduceIte]
    rfl
  · rename_i h
    simp only [storeRegs] at h ⊢
    simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem storePost (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (s : State) (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (D : AccessDescriptor) (hd : drawAt l1 l2 s D)
    (t1 : State)
    (hc : (Call.mem (Mem.Call.write (baseVal Rn s.regs)
      (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false true D s.regs)
      (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt s.regs)))).run
      (start l1 l2 Rn s) = .ok () t1) :
    (storeWbProg l1 l2 dsz Rn Rt off true true).run s =
      .ok () { t1 with regs := baseRegs Rn (baseVal Rn s.regs + off) t1.regs } := by
  unfold drawAt at hd
  dsimp only at hd
  let t := bumpState 769 (bumpState l2 (bumpState l1 s))
  let b := skipState (IsaWitness.Forms.Impl.Mem.accSites t.regs) t
  have eb : b.regs = s.regs := KitTwoRunStep.skipState_regs _ _
  have sp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad b.regs = false := by
    rw [eb]; exact hsp
  unfold storeWbProg IsaWitness.Forms.Impl.LdstKit.storeProg
  rw [KitStpExact.bump, KitStpExact.bump]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [hd, KitStpExact.skip, run_peek, KitStpExact.base Rn b sp]
  rw [eb]
  unfold IsaWitness.Forms.Impl.LdstKit.storeDataProg
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [run_peek]
  rw [run_call _ _ _ () t1 (by rw [KitTwoRunStep.skipState_regs, eb]; exact hc)]
  unfold IsaWitness.Forms.Impl.LdstKit.wbTail
    IsaWitness.Forms.Impl.LdstKit.setBase IsaWitness.Forms.Impl.LdstKit.speTail
  simp only [Bool.false_eq_true, ite_false, ite_true]
  by_cases hR : Rn.toNat = 31
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hR)]
    unfold IsaWitness.Forms.Impl.LdstKit.setSP
    rw [run_setRegs, run_test]
    split
    · rename_i hs
      rw [run_setRegs]
      simp only [baseRegs, hR, ite_true] at hs ⊢
      simp only [hs, ↓reduceIte]
      rfl
    · rename_i hs
      simp only [baseRegs, hR, ite_true] at hs ⊢
      simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hR)]
    unfold IsaWitness.Forms.Impl.LdstKit.setX
    rw [run_setRegs, run_test]
    split
    · rename_i hs
      rw [run_setRegs]
      simp only [baseRegs, hR, ite_false] at hs ⊢
      simp only [hs, ↓reduceIte]
      rfl
    · rename_i hs
      simp only [baseRegs, hR, ite_false] at hs ⊢
      simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rfl


theorem start_low [Reads.Facts] (rn : BitVec 5) {s t : State} {L : Lab}
    (lo : Low L s t) (sys : Agree sysReadsNs s.regs t.regs) : Low L (start l1 l2 rn s) (start l1 l2 rn t) := by
  have last := KitStpExact.sites_eq_ns 0 sys
  unfold KitStpExact.prefixSites at last
  rw [KitStpExact.accSites_eq_ns sys] at last
  have empty (r : Regs) : KitStpExact.spSites 0 r = [] := rfl
  simp only [empty,List.append_nil,List.append_assoc,List.append_cancel_left_eq,
    List.append_cancel_right_eq] at last
  have eq : KitStpExact.spSites rn s.regs = KitStpExact.spSites rn t.regs := by
    unfold KitStpExact.spSites
    rw [last]
  have mid := front_low l1 l2 lo sys
  unfold start
  rw [eq]
  refine ⟨?_, ?_, skipState_choiceOcc_congr _ mid.occ, ?_, ?_, ?_⟩
  all_goals simp only [KitTwoRunStep.skipState_regs, skipState_choiceState, skipState_mem]
  · exact mid.regs
  · exact mid.choice
  · exact mid.mem
  · exact mid.inv
  · exact mid.inv'

end CertiFFI.Card.Rules.Release.Export.KitScalarExact
end
