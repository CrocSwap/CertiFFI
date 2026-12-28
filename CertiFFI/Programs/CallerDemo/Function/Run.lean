/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.CallerDemo.Function.Gen.Image

/-! The run of `pick` in two parts: from its entry to the second instruction of `scale`, and from there to
the return. The second part starts in any state at that instruction in which `x30` and the stack pointer
are those inside the call, and the stack still holds the values of `x29`, `x30` and `x19` that `pick` saved.
The steps are those of the generated proofs. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.CallerDemo.Function.Demo.scale
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open OSWitness.Machine
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000


theorem one {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) :
    RecordedContractN plan E P 1 (site img 0) (site img 1)
      (atSnap s t) (atSnap s (path0.after0 img t)) := by
  intro u cur snap
  have step0 := stepAddShiftTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) (⟨1, 0, 0, 1, 0, 0⟩) (l.code 0 (by decide)) (l.code 1 (by decide)) (continues_of_ok (by decide +kernel)) (by decide +kernel) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v0,_,r0,a0,s0⟩ := step0 u cur snap
  have h0 := Recorded.noData (P := P) r0 det cur (op := listing.op 0)
    (l.code 0 (by decide)) (l.planAt 0 (by decide))
    (by decide +kernel) (by decide +kernel) rfl
  exact ⟨v0,r0,a0,s0,h0⟩
/-- The register X0 after the second instruction. -/
def two (img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 0, 0, 5, 0⟩ : AddSubImm.Fields) (snapRegs (site img 1) t.g t.sp 0#4)).1, t.sp, t.fl, t.V⟩
theorem second {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) :
    RecordedContractN plan E P 1 (site img 1) (site img 2)
      (atSnap s t) (atSnap s (two img t)) := by
  intro u cur snap
  have step1 := stepAddGprTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) (⟨1, 0, 0, 5, 0⟩) (l.code 1 (by decide)) (l.code 2 (by decide)) (continues_of_ok (by decide +kernel)) (by decide +kernel) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v1,_,r1,a1,s1⟩ := step1 u cur snap
  have h1 := Recorded.noData (P := P) r1 det cur (op := listing.op 1)
    (l.code 1 (by decide)) (l.planAt 1 (by decide))
    (by decide +kernel) (by decide +kernel) rfl
  exact ⟨v1,r1,a1,s1,h1⟩
end CertiFFI.Programs.CallerDemo.Function.Demo.scale

namespace CertiFFI.Programs.CallerDemo.Function.Demo.pick
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open OSWitness.Machine
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000


/-- What the caller needs again after the call: its stack pointer, its return address and the three
registers that it saved. -/
structure Mid (img : Image) (s : State) (z : StateSnap) : Prop where
  sp : z.sp = bottom s + BitVec.ofNat 64 0
  lr : z.g[30] = site img 6
  x29 : Saved.Spill z.V (bottom s + BitVec.ofNat 64 0) 8 (s.regs.gpr[29]'(by decide))
  x30 : Saved.Spill z.V (bottom s + BitVec.ofNat 64 8) 8 (s.regs.gpr[30]'(by decide))
  x19 : Saved.Spill z.V (bottom s + BitVec.ofNat 64 16) 8 (s.regs.gpr[19]'(by decide))

theorem next (img : Image) : Layout.pc img.pickPC listing 5 + 4#64 = site img 6 := by
  simp [Layout.pc, BitVec.add_assoc]

/-- Seven instructions: five of `pick`, the call, and the first of `scale`. -/
theorem front {img : Image} {plan : AccessPlan} {E : Env} {s : State}
    (linked : Linked img plan E) (good : E.Safe) (det : CodeDet E.code)
    (start : At E (site img 0) s) (grant : ByteBudget E s (bottom s) abi.frame) (target : Target img)
    (edge4 : branchTaken (s.regs.gpr[0]'(by decide)) (s.regs.gpr[1]'(by decide)) = false) :
    ∃ x z, Run E 7 s x ∧ Recorded plan E (stackScope s) 7 s x ∧
      At E (CertiFFI.Programs.CallerDemo.Function.Demo.scale.site img 1) x ∧ atSnap s z x ∧ Mid img s z := by
    obtain ⟨l,l1⟩ := linked
    let x0 := s.regs.gpr[0]'(by decide)
    let x1 := s.regs.gpr[1]'(by decide)
    have sp0 : (initial s).sp = bottom s + BitVec.ofNat 64 32 :=
      FrameSlots.top _ _
    have mem0 : Versions.Effect (initial s).V (initial s).V (bottom s) 32 :=
      fun _ _ => rfl
    have loc0 : ((initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) = (bottom s + BitVec.ofNat 64 0) :=
      FrameSlots.move sp0 (by decide +kernel)
    have acc0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc0
    have span0 := acc0.1
    have stack0 : stackOK (initial s).sp 31 := FrameSlots.aligned grant 2 (by decide) sp0
    have perm0 := acc0.2
    have held0_0 : (initial s).g[29]'(by decide) = (s.regs.gpr[29]'(by decide)) := rfl
    have data0_0 : IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (IsaWitness.Release.Export.KitL1.onGpr (initial s).g) = (s.regs.gpr[29]'(by decide)) :=
      (IsaWitness.Release.Export.Entry.CallSafety.Versions.storeReg (initial s).g 29 (by decide)).trans held0_0
    have held0_1 : (initial s).g[30]'(by decide) = (s.regs.gpr[30]'(by decide)) := rfl
    have data0_1 : IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (IsaWitness.Release.Export.KitL1.onGpr (initial s).g) = (s.regs.gpr[30]'(by decide)) :=
      (IsaWitness.Release.Export.Entry.CallSafety.Versions.storeReg (initial s).g 30 (by decide)).trans held0_1
    have view0 : (path1.after0 img (initial s)).V = patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) 16
        (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (IsaWitness.Release.Export.KitL1.onGpr (initial s).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (IsaWitness.Release.Export.KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
    have new0 := FrameSlots.storePair (V := (initial s).V) data0_0 data0_1 loc0
    have slot1_0 : Saved.Spill (path1.after0 img (initial s)).V (bottom s + BitVec.ofNat 64 0) 8 (s.regs.gpr[29]'(by decide)) :=
      by rw [view0]; exact new0.1
    have slot1_8 : Saved.Spill (path1.after0 img (initial s)).V (bottom s + BitVec.ofNat 64 8) 8 (s.regs.gpr[30]'(by decide)) :=
      by rw [view0]; exact new0.2
    have mem1 : Versions.Effect (initial s).V (path1.after0 img (initial s)).V (bottom s) 32 :=
      by rw [view0]; exact FrameSlots.effect mem0 (by decide) (by decide) loc0 _
    have sp1 : (path1.after0 img (initial s)).sp = (bottom s + BitVec.ofNat 64 0) :=
      loc0
    have write0 : (path1.after0 img (initial s)).g = s.regs.gpr :=
      by dsimp only [path1.after0, ByteAccess.savePair, initial]
    have sp2 : (path1.after1 img (initial s)).sp = (bottom s + BitVec.ofNat 64 0) :=
      by dsimp only [path1.after1]; exact sp1
    have view1 : (path1.after1 img (initial s)).V = (path1.after0 img (initial s)).V :=
      by dsimp only [path1.after1]
    have slot2_0 : Saved.Spill (path1.after1 img (initial s)).V (bottom s + BitVec.ofNat 64 0) 8 (s.regs.gpr[29]'(by decide)) :=
      by rw [view1]; exact slot1_0
    have slot2_8 : Saved.Spill (path1.after1 img (initial s)).V (bottom s + BitVec.ofNat 64 8) 8 (s.regs.gpr[30]'(by decide)) :=
      by rw [view1]; exact slot1_8
    have mem2 : Versions.Effect (initial s).V (path1.after1 img (initial s)).V (bottom s) 32 :=
      by rw [view1]; exact mem1
    have write1 : (path1.after1 img (initial s)).g = (path1.after0 img (initial s)).g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 1) (path1.after0 img (initial s)).g (path1.after0 img (initial s)).sp 0#4)).1 :=
      by dsimp only [path1.after1]
    have loc2 : ((path1.after1 img (initial s)).sp + BitVec.ofInt 64 (16)) = (bottom s + BitVec.ofNat 64 16) :=
      FrameSlots.move sp2 (by decide +kernel)
    have acc2 := FrameSlots.grantAt grant 16 8 8 (by decide) (by decide) (by decide) loc2
    have span2 := acc2.1
    have stack2 : stackOK (path1.after1 img (initial s)).sp 31 := FrameSlots.aligned grant 0 (by decide) sp2
    have perm2 := acc2.2
    have held2_0 : (path1.after1 img (initial s)).g[19]'(by decide) = (s.regs.gpr[19]'(by decide)) := by simp (disch := decide +kernel) only [write1, write0, Vector.getElem_setIfInBounds_ne]
    have data2_0 : IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (IsaWitness.Release.Export.KitL1.onGpr (path1.after1 img (initial s)).g) = (s.regs.gpr[19]'(by decide)) :=
      (IsaWitness.Release.Export.Entry.CallSafety.Versions.storeReg (path1.after1 img (initial s)).g 19 (by decide)).trans held2_0
    have view2 : (path1.after2 img (initial s)).V = patch (path1.after1 img (initial s)).V ((path1.after1 img (initial s)).sp + BitVec.ofInt 64 (16)) 8
        (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (IsaWitness.Release.Export.KitL1.onGpr (path1.after1 img (initial s)).g))).extractLsb' (8 * j) 8) := rfl
    have new2 := FrameSlots.storeWord (V := (path1.after1 img (initial s)).V) data2_0 loc2
    have slot3_16 : Saved.Spill (path1.after2 img (initial s)).V (bottom s + BitVec.ofNat 64 16) 8 (s.regs.gpr[19]'(by decide)) :=
      by rw [view2]; exact new2
    have slot3_0 : Saved.Spill (path1.after2 img (initial s)).V (bottom s + BitVec.ofNat 64 0) 8 (s.regs.gpr[29]'(by decide)) :=
      by rw [view2]; exact FrameSlots.carry slot2_0 (by decide) (by decide) loc2 _
    have slot3_8 : Saved.Spill (path1.after2 img (initial s)).V (bottom s + BitVec.ofNat 64 8) 8 (s.regs.gpr[30]'(by decide)) :=
      by rw [view2]; exact FrameSlots.carry slot2_8 (by decide) (by decide) loc2 _
    have mem3 : Versions.Effect (initial s).V (path1.after2 img (initial s)).V (bottom s) 32 :=
      by rw [view2]; exact FrameSlots.effect mem2 (by decide) (by decide) loc2 _
    have sp3 : (path1.after2 img (initial s)).sp = (bottom s + BitVec.ofNat 64 0) :=
      by dsimp only [path1.after2]; exact sp2
    have write2 : (path1.after2 img (initial s)).g = (path1.after1 img (initial s)).g :=
      by dsimp only [path1.after2]
    have sp4 : (path1.after3 img (initial s)).sp = (bottom s + BitVec.ofNat 64 0) :=
      by dsimp only [path1.after3]; exact sp3
    have view3 : (path1.after3 img (initial s)).V = (path1.after2 img (initial s)).V :=
      by dsimp only [path1.after3]
    have slot4_16 : Saved.Spill (path1.after3 img (initial s)).V (bottom s + BitVec.ofNat 64 16) 8 (s.regs.gpr[19]'(by decide)) :=
      by rw [view3]; exact slot3_16
    have slot4_0 : Saved.Spill (path1.after3 img (initial s)).V (bottom s + BitVec.ofNat 64 0) 8 (s.regs.gpr[29]'(by decide)) :=
      by rw [view3]; exact slot3_0
    have slot4_8 : Saved.Spill (path1.after3 img (initial s)).V (bottom s + BitVec.ofNat 64 8) 8 (s.regs.gpr[30]'(by decide)) :=
      by rw [view3]; exact slot3_8
    have mem4 : Versions.Effect (initial s).V (path1.after3 img (initial s)).V (bottom s) 32 :=
      by rw [view3]; exact mem3
    let v3 : BitVec 64 := x1
    have arg3_1 : (path1.after2 img (initial s)).g[1]'(by decide) = x1 := by simp (disch := decide +kernel) only [write2, write1, write0, Vector.getElem_setIfInBounds_ne, x1]
    have write3 : (path1.after3 img (initial s)).g = (path1.after2 img (initial s)).g.setIfInBounds 19 v3 := by
      as_aux_lemma =>
        have stepEq := fun (baseRegs : Vector (BitVec 64) 31) =>
          (show _ = baseRegs[1] from Transfer.copyX baseRegs 1 19 (by decide))
        have h := stepEq (path1.after2 img (initial s)).g
        rw [arg3_1] at h
        exact congrArg (fun z => (path1.after2 img (initial s)).g.setIfInBounds 19 z) h
    have sp5 : (path1.after4 img (initial s)).sp = (bottom s + BitVec.ofNat 64 0) :=
      by dsimp only [path1.after4]; exact sp4
    have view4 : (path1.after4 img (initial s)).V = (path1.after3 img (initial s)).V :=
      by dsimp only [path1.after4]
    have slot5_16 : Saved.Spill (path1.after4 img (initial s)).V (bottom s + BitVec.ofNat 64 16) 8 (s.regs.gpr[19]'(by decide)) :=
      by rw [view4]; exact slot4_16
    have slot5_0 : Saved.Spill (path1.after4 img (initial s)).V (bottom s + BitVec.ofNat 64 0) 8 (s.regs.gpr[29]'(by decide)) :=
      by rw [view4]; exact slot4_0
    have slot5_8 : Saved.Spill (path1.after4 img (initial s)).V (bottom s + BitVec.ofNat 64 8) 8 (s.regs.gpr[30]'(by decide)) :=
      by rw [view4]; exact slot4_8
    have mem5 : Versions.Effect (initial s).V (path1.after4 img (initial s)).V (bottom s) 32 :=
      by rw [view4]; exact mem4
    have guard4 : cbzIsZero 1#1 0 (path1.after3 img (initial s)).g = false := by
      have operand : (path1.after3 img (initial s)).g[0]'(by decide) = x0 := by simp (disch := decide +kernel) only [write3, write2, write1, write0, Vector.getElem_setIfInBounds_ne, x0]
      exact (CompareValue.cbzX _ 0 (by decide) operand).trans edge4
    have write4 : (path1.after4 img (initial s)).g = (path1.after3 img (initial s)).g := rfl
    obtain ⟨u5,run5,cur5,snap5,log5⟩ :=
      path1.body l good det s (stackScope s) (initial s) span0 stack0 perm0 span2 perm2 stack2 guard4 s start (startSnap s)

    obtain ⟨row,_⟩ := Layout.checkedCall l l1 good target.1 (by decide)
    obtain ⟨v,ent⟩ := Return.enter (scope := stackScope s) good det row ⟨run5.toSysRun,cur5,snap5⟩
    have first : img.scalePC + CertiFFI.Programs.CallerDemo.Function.Demo.scale.listing.entry = CertiFFI.Programs.CallerDemo.Function.Demo.scale.site img 0 := by
      simp [Layout.pc]
    obtain ⟨x,rx,ax,sx,hx⟩ :=
      CertiFFI.Programs.CallerDemo.Function.Demo.scale.one l1 good det s (stackScope s) _ v (first ▸ ent.cursor) ent.snap
    refine ⟨x,_,(run5.append ent.run).append rx,(log5.append ent.log).append hx,ax,sx,sp5,?_,slot5_0,slot5_8,slot5_16⟩
    refine (Vector.getElem_setIfInBounds_ne (by decide) (by decide)).trans ?_
    exact (Return.link_lr _ _).trans (next img)

/-- Seven instructions again: two of `scale`, five of `pick`, the last one the return. -/
theorem back {img : Image} {plan : AccessPlan} {E : Env} {s u : State} {z : StateSnap}
    (linked : Linked img plan E) (good : E.Safe) (det : CodeDet E.code)
    (grant : ByteBudget E s (bottom s) abi.frame) (low : E.ret.toNat < 2^55)
    (lr : s.regs.gpr[30] = E.ret)
    (place : At E (CertiFFI.Programs.CallerDemo.Function.Demo.scale.site img 1) u) (snap : atSnap s z u) (mid : Mid img s z) :
    ∃ w, Run E 7 u w ∧ Recorded plan E (stackScope s) 7 u w ∧ w.regs._PC = E.ret := by
    obtain ⟨l,l1⟩ := linked
    obtain ⟨a,ra,aa,sa,ha⟩ := CertiFFI.Programs.CallerDemo.Function.Demo.scale.second l1 good det s (stackScope s) z u place snap
    generalize wd : CertiFFI.Programs.CallerDemo.Function.Demo.scale.two img z = w5 at sa
    have sp6 : w5.sp = bottom s + BitVec.ofNat 64 0 := by rw [← wd]; exact mid.sp
    have slot6_16 : Saved.Spill w5.V (bottom s + BitVec.ofNat 64 16) 8 (s.regs.gpr[19]'(by decide)) := by
      rw [← wd]; exact mid.x19
    have slot6_0 : Saved.Spill w5.V (bottom s + BitVec.ofNat 64 0) 8 (s.regs.gpr[29]'(by decide)) := by
      rw [← wd]; exact mid.x29
    have slot6_8 : Saved.Spill w5.V (bottom s + BitVec.ofNat 64 8) 8 (s.regs.gpr[30]'(by decide)) := by
      rw [← wd]; exact mid.x30
    have link5 : w5.g[30] = site img 6 := by
      rw [← wd]
      exact (Vector.getElem_setIfInBounds_ne (by decide) (by decide)).trans mid.lr
    obtain ⟨dst5,rb,at5,snap5,hb⟩ := Return.internal (scope := stackScope s) good det
      (Layout.checkedRet l1 (i := 2) (by decide +kernel)) ⟨_,l.code 6 (by decide)⟩ aa sa link5
    have sp7 : (path2.after6 img w5).sp = (bottom s + BitVec.ofNat 64 0) :=
      by dsimp only [path2.after6]; exact sp6
    have view6 : (path2.after6 img w5).V = w5.V :=
      by dsimp only [path2.after6]
    have slot7_16 : Saved.Spill (path2.after6 img w5).V (bottom s + BitVec.ofNat 64 16) 8 (s.regs.gpr[19]'(by decide)) :=
      by rw [view6]; exact slot6_16
    have slot7_0 : Saved.Spill (path2.after6 img w5).V (bottom s + BitVec.ofNat 64 0) 8 (s.regs.gpr[29]'(by decide)) :=
      by rw [view6]; exact slot6_0
    have slot7_8 : Saved.Spill (path2.after6 img w5).V (bottom s + BitVec.ofNat 64 8) 8 (s.regs.gpr[30]'(by decide)) :=
      by rw [view6]; exact slot6_8
    have sp8 : (path2.after7 img w5).sp = (bottom s + BitVec.ofNat 64 0) :=
      by dsimp only [path2.after7]; exact sp7
    have view7 : (path2.after7 img w5).V = (path2.after6 img w5).V :=
      by dsimp only [path2.after7]
    have slot8_16 : Saved.Spill (path2.after7 img w5).V (bottom s + BitVec.ofNat 64 16) 8 (s.regs.gpr[19]'(by decide)) :=
      by rw [view7]; exact slot7_16
    have slot8_0 : Saved.Spill (path2.after7 img w5).V (bottom s + BitVec.ofNat 64 0) 8 (s.regs.gpr[29]'(by decide)) :=
      by rw [view7]; exact slot7_0
    have slot8_8 : Saved.Spill (path2.after7 img w5).V (bottom s + BitVec.ofNat 64 8) 8 (s.regs.gpr[30]'(by decide)) :=
      by rw [view7]; exact slot7_8
    have loc8 : ((path2.after7 img w5).sp + BitVec.ofInt 64 (16)) = (bottom s + BitVec.ofNat 64 16) :=
      FrameSlots.move sp8 (by decide +kernel)
    have acc8 := FrameSlots.grantAt grant 16 8 8 (by decide) (by decide) (by decide) loc8
    have span8 := acc8.1
    have stack8 : stackOK (path2.after7 img w5).sp 31 := FrameSlots.aligned grant 0 (by decide) sp8
    have perm8 := FrameSlots.readWord grant (by decide) loc8 slot8_16
    have sp9 : (path2.after8 img w5 (s.regs.gpr[19]'(by decide))).sp = (bottom s + BitVec.ofNat 64 0) :=
      by dsimp only [path2.after8]; exact sp8
    have view8 : (path2.after8 img w5 (s.regs.gpr[19]'(by decide))).V = (path2.after7 img w5).V :=
      by dsimp only [path2.after8]
    have slot9_16 : Saved.Spill (path2.after8 img w5 (s.regs.gpr[19]'(by decide))).V (bottom s + BitVec.ofNat 64 16) 8 (s.regs.gpr[19]'(by decide)) :=
      by rw [view8]; exact slot8_16
    have slot9_0 : Saved.Spill (path2.after8 img w5 (s.regs.gpr[19]'(by decide))).V (bottom s + BitVec.ofNat 64 0) 8 (s.regs.gpr[29]'(by decide)) :=
      by rw [view8]; exact slot8_0
    have slot9_8 : Saved.Spill (path2.after8 img w5 (s.regs.gpr[19]'(by decide))).V (bottom s + BitVec.ofNat 64 8) 8 (s.regs.gpr[30]'(by decide)) :=
      by rw [view8]; exact slot8_8
    have loc9 : (path2.after8 img w5 (s.regs.gpr[19]'(by decide))).sp = (bottom s + BitVec.ofNat 64 0) :=
      sp9
    have acc9 := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) loc9
    have span9 := acc9.1
    have stack9 : stackOK (path2.after8 img w5 (s.regs.gpr[19]'(by decide))).sp 31 := FrameSlots.aligned grant 0 (by decide) sp9
    have perm9 := FrameSlots.readPair grant (by decide) loc9 slot9_0 slot9_8
    have sp10 : (path2.after9 img w5 (s.regs.gpr[19]'(by decide)) (s.regs.gpr[29]'(by decide)) (s.regs.gpr[30]'(by decide))).sp = (bottom s + BitVec.ofNat 64 32) :=
      FrameSlots.move sp9 (by decide +kernel)
    have view9 : (path2.after9 img w5 (s.regs.gpr[19]'(by decide)) (s.regs.gpr[29]'(by decide)) (s.regs.gpr[30]'(by decide))).V = (path2.after8 img w5 (s.regs.gpr[19]'(by decide))).V :=
      by dsimp only [path2.after9]
    obtain ⟨u,pathRun,cursor,snap,log⟩ :=
      path2.body l good det s (stackScope s) w5 (s.regs.gpr[19]'(by decide)) (s.regs.gpr[29]'(by decide)) (s.regs.gpr[30]'(by decide)) span8 perm8 stack8 span9 stack9 perm9 dst5 at5 snap5
    have ret := Layout.checkedRet l (i := 10) (by decide +kernel)
    obtain ⟨d,placed⟩ := ret.placed
    have home : (path2.after9 img w5 (s.regs.gpr[19]'(by decide)) (s.regs.gpr[29]'(by decide)) (s.regs.gpr[30]'(by decide))).g[30] = E.ret :=
      (Vector.getElem_setIfInBounds_self _).trans lr
    obtain ⟨w,rw,stop,_,hw⟩ := Recorded.stepReturn (P := stackScope s)
      good det ret.code (by change (path2.after9 img w5 _ _ _).g[30].toNat < _; rw [home]; exact low) home cursor snap placed
    exact ⟨w,((ra.append rb).append pathRun).append rw,((ha.append hb).append log).append hw,stop⟩

end CertiFFI.Programs.CallerDemo.Function.Demo.pick
