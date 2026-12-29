/- SPDX-License-Identifier: Apache-2.0 -/
/- A function that a called function never comes back to: `outer` calls `half`, and for an odd number `half` goes to `stop`. The run ends there, inside the call, with both frames still on the stack. -/
import CertiFFI.Card.Tests.JointClaim.LeaveOuter.Code
import CertiFFI.Card.Tests.JointClaim.LeaveOuter.Paths
import CertiFFI.Card.Tests.JointClaim.LeaveCall.Code
import CertiFFI.Card.Tests.JointClaim.LeaveCall.Paths
import CertiFFI.Card.Entry.CallSafety.JointClaimExitCall
import CertiFFI.Card.Entry.CallSafety.JointClaimLand
import CertiFFI.Card.Entry.CallSafety.KnownCall
import CertiFFI.Card.Entry.CallSafety.LoopScalar
import CertiFFI.Card.Entry.CallSafety.BranchValue

noncomputable section
namespace CertiFFI.Card.Tests.LeaveOuter
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

abbrev header : Header :=
  { code := fun _ => code, reaches := fun _ => [CertiFFI.Card.Tests.LeaveCall.code], kept := 18, answer := .bits 0 0 64,
    exits := [⟨0x100000b0, .bits 0 0 64⟩] }

def answer (n : BitVec 64) : End header :=
  if n.toNat % 2 = 0 then
    .returns ⟨n / 2 + 1, (), ⟨(), (), (), (), (), ()⟩, []⟩
  else
    .leaves ⟨0, by decide⟩ (n + 100) ⟨(), (), (), (), (), ()⟩

def value (a : header.Seen) (_ : header.Held) := answer (a.x 0)


namespace Child
open CertiFFI.Card.Tests.LeaveCall.Steps.half

/-- Pin the width to 64 so `decide` can compute the UBFM masks. -/
private def halfMasks : Option (BitVec 64 × BitVec 64) := Bitfield.masks ⟨1, 1, 1, 63, 0, 0⟩
private theorem masks : halfMasks = some (0xffffffffffffffff#64, 0x7fffffffffffffff#64) := by decide +kernel

private theorem maskEq : Bitfield.masks ⟨1, 1, 1, 63, 0, 0⟩ = some (0xffffffffffffffff#64, 0x7fffffffffffffff#64) := masks

/-- Instruction 1 implements unsigned division by two for all 64-bit words. -/
theorem shift (b : StateSnap) :
    (path1.out CertiFFI.Card.Tests.LeaveCall.image b).g =
      b.g.setIfInBounds 0 (b.g[0] / 2) := by
  unfold path1.out path1.after1
  dsimp only
  apply congrArg (b.g.setIfInBounds 0)
  simp only [maskEq]
  refine (Scalar.lsrX b.g 0 0 1 0xffffffffffffffff 0x7fffffffffffffff (by decide) (by decide +kernel) (by decide +kernel)).trans ?_
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_udiv]
  rfl

/-- TBNZ reads w0. Its low bit also gives the parity of x0. -/
theorem branch (b : StateSnap) :
    (!tbzIsZero 0 0 0 b.g) = decide (b.g[0].toNat % 2 ≠ 0) := by
  refine (BranchValue.bitLSet b.g 0 (by decide) (v := b.g[0]) rfl 0
    (m := 1#64) (by decide)).trans ?_
  have eq : (b.g[0] &&& 1#64).toNat = b.g[0].toNat % 2 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  have iff : b.g[0] &&& 1#64 = 0#64 ↔ b.g[0].toNat % 2 = 0 :=
    ⟨fun h => eq.symm.trans (congrArg BitVec.toNat h),
     fun h => BitVec.eq_of_toNat_eq (eq.trans h)⟩
  simp only [ne_eq, iff]

theorem exitOK : callOutOK CertiFFI.Card.Tests.LeaveCall.code.pc CertiFFI.Card.Tests.LeaveCall.code.text 6 0x100000b0 = true := by decide +kernel

theorem exitValue (b : StateSnap) :
    (Return.link (site CertiFFI.Card.Tests.LeaveCall.image 6) (path0.out CertiFFI.Card.Tests.LeaveCall.image b)).g[0] =
      b.g[0] + 100 := by
  rw [Return.link_arg _ _ ⟨0, by decide⟩ (by decide)]
  unfold path0.out path0.after5 path0.after4 path0.after3 path0.after0 ByteAccess.savePair
  dsimp only
  change ((b.g.setIfInBounds 0 _).setIfInBounds 29 _)[0] = _
  rw [Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_self]
  exact Transfer.addImm _ _ _ 0 0 100 (by decide)


end Child

open Steps.outer

theorem intoHalf : callOutOK code.pc code.text 2 (CertiFFI.Card.Tests.LeaveCall.Steps.half.site CertiFFI.Card.Tests.LeaveCall.image 0) = true := by
  decide +kernel

theorem works : WorksJoint header () 0 (fun _ _ => True) (fun _ _ => 32) none (exactly value) := by
  constructor
  · intro e he
    cases List.mem_singleton.mp he
    refine ⟨?_, nofun⟩
    intro c hc
    rcases List.mem_cons.mp hc with h | h
    · subst c
      decide +kernel
    · cases List.mem_singleton.mp h
      decide +kernel
  intro plan E s placed good det start own hid m hs prem
  obtain ⟨l, known⟩ := placed
  change Layout.Placed plan E CertiFFI.Card.Tests.LeaveCall.code.pc CertiFFI.Card.Tests.LeaveCall.listing CertiFFI.Card.Tests.LeaveCall.width at known
  obtain ⟨_, _, exits, _, _, lent, _⟩ := prem
  have stack : StackGiven 32 E s := lent (show (32 : Nat) ≠ 0 by decide)
  have grant := stack.bytes
  let all := header.allAreas 0 s hid 32 m ++ header.errnoArea own
  have area : (⟨true, below s 32, 32⟩ : Area) ∈ all := List.mem_cons_self ..
  have wide : ∀ {p : BitVec 64} {n a : Nat},
      CertiFFI.Card.Interrupt.SpanAt (InFootX (below s 32) 32) p n a →
      CertiFFI.Card.Interrupt.SpanAt (InAreas all) p n a := fun h =>
    ⟨h.low, h.aligned, fun i hi => ⟨_, area, h.covers i hi⟩⟩
  refine Rest.ends_exit (fars := []) (lands := []) start (startSnap s) fun low link => ?_
  -- Save the caller's pair in the upper half of the stack.
  have sp0 : (initial s).sp = below s 32 + BitVec.ofNat 64 32 := FrameSlots.top _ _
  have loc0 : (initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ =
      below s 32 + BitVec.ofNat 64 16 := FrameSlots.move sp0 (by decide +kernel)
  have acc0 := FrameSlots.grantAt grant 16 16 16 (by decide) (by decide) (by decide) loc0
  refine Rest.own (path0.body (img := image) l good det s _ (initial s) (wide acc0.1)
    (FrameSlots.aligned grant 2 (by decide) sp0) acc0.2) ?_
  let a := path0.out image (initial s)
  have regsA : ∀ j (hj : j < 31), j ≠ 29 → a.g[j] = s.regs.gpr[j] := by
    intro j hj ne
    change (s.regs.gpr.setIfInBounds 29 _)[j] = _
    exact Vector.getElem_setIfInBounds_ne _ (by omega)
  have mem : Versions.Effect (memory s) a.V (below s 32) 32 := by
    unfold a path0.out path0.after1 path0.after0 ByteAccess.savePair
    dsimp only
    exact FrameSlots.effect (V := memory s) (fun _ _ => rfl) (by decide) (by decide) loc0 _
  -- Follow the BL as one instruction. Both functions use the same stack grant.
  let b := Return.link (site image 2) a
  have enter : RecordedContractN plan E (InAreas all) 1 (site image 2)
      (CertiFFI.Card.Tests.LeaveCall.Steps.half.site CertiFFI.Card.Tests.LeaveCall.image 0) (atSnap s a) (atSnap s b) := by
    intro u here snap
    obtain ⟨v, moved, log, there, after⟩ := callOut (scope := InAreas all) l
      ⟨_, known.code 0 (by decide)⟩ good det (i := 2) intoHalf here snap
    exact ⟨v, moved, there, after, log⟩
  refine Rest.own enter ?_
  have regsB : ∀ j (hj : j < 31), j ≠ 30 → b.g[j] = a.g[j] := by
    intro j hj ne
    exact Return.link_arg _ _ ⟨j, hj⟩ ne
  have same : b.g[0] = s.regs.gpr[0] :=
    (regsB 0 (by decide) (by decide)).trans (regsA 0 (by decide) (by decide))
  have guardEq := Child.branch b
  rw [same] at guardEq
  by_cases even : s.regs.gpr[0].toNat % 2 = 0
  · have guard0 := guardEq.trans (decide_eq_false (not_not_intro even))
    refine Rest.own (CertiFFI.Card.Tests.LeaveCall.Steps.half.path1.body (img := CertiFFI.Card.Tests.LeaveCall.image) known good det s _ b guard0) ?_
    let c := CertiFFI.Card.Tests.LeaveCall.Steps.half.path1.out CertiFFI.Card.Tests.LeaveCall.image b
    have regsC : ∀ j (hj : j < 31), j ≠ 0 → c.g[j] = b.g[j] := by
      intro j hj ne
      unfold c
      rw [Child.shift]
      exact Vector.getElem_setIfInBounds_ne _ (by omega)
    have x0 : c.g[0] = s.regs.gpr[0] / 2 := by
      unfold c
      rw [Child.shift, Vector.getElem_setIfInBounds_self, same]
    have lrB : b.g[30] = site image 3 := (Return.link_lr _ _).trans (by decide +kernel)
    refine Rest.retOwn (target := site image 3) good det (Layout.checkedRet known (i := 2) (by decide +kernel))
      ⟨_, l.code 3 (by decide)⟩ ((regsC 30 (by decide) (by decide)).trans lrB) ?_
    have pair := FrameSlots.storePair (V := (initial s).V) (Versions.storeReg (initial s).g 29 (by decide))
      (Versions.storeReg (initial s).g 30 (by decide)) loc0
    have slot29 : Saved.Spill c.V (below s 32 + BitVec.ofNat 64 16) 8 s.regs.gpr[29] := pair.1
    have slot30 : Saved.Spill c.V (below s 32 + BitVec.ofNat 64 24) 8 s.regs.gpr[30] := pair.2
    have sp3 : (path1.after3 image c).sp = below s 32 + BitVec.ofNat 64 16 := loc0
    have acc4 := FrameSlots.grantAt grant 16 16 8 (by decide) (by decide) (by decide) sp3
    refine Rest.own (path1.body (img := image) l good det s _ c s.regs.gpr[29] s.regs.gpr[30]
      (wide acc4.1) (FrameSlots.aligned grant 1 (by decide) sp3)
      (FrameSlots.readPair grant (by decide) sp3 slot29 slot30)) ?_
    have val : (path1.out image c s.regs.gpr[29] s.regs.gpr[30]).g = ((c.g.setIfInBounds 0 (s.regs.gpr[0] / 2 + 1#64)).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30] := by
      have sum : (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 0, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site image 3) c.g c.sp 0#4)).1 = s.regs.gpr[0] / 2 + 1#64 := by
        refine (Transfer.addImm c.g (site image 3) c.sp 0#5 0#5 1#12 (by decide)).trans ?_
        rw [show c.g[(0#5 : BitVec 5).toNat] = s.regs.gpr[0] / 2 from x0]
        rfl
      exact congrArg (fun x => ((c.g.setIfInBounds 0 x).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30]) sum
    have spEnd : (path1.out image c s.regs.gpr[29] s.regs.gpr[30]).sp = s.regs.SP_EL0 := (FrameSlots.move sp3 (by decide +kernel)).trans sp0.symm
    refine Rest.finish good det (Layout.checkedRet l (i := 5) (by decide +kernel)) low link (by rw [val]; simp) fun t stop floats snap => ?_

    refine ⟨fun _ => follows_none rfl .., _, rfl, ?_⟩
    change (_ → header.Arrives _ _ _ _ (answer s.regs.gpr[0])) ∧
      header.Holds _ _ _ _ _ _ _ _ _ (answer s.regs.gpr[0])
    rw [answer, ite_eq_left even]
    refine ⟨fun _ => ⟨stop, floats⟩, _, _, rfl,
      ⟨snap.1, snap.2.1, snap.2.2.1.trans spEnd, trivial, snap.2.2.2.2⟩,
      ?_, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, trivial, trivial, trivial, trivial, trivial, trivial⟩
    · intro j hj ge
      have ge : (18 : Nat) ≤ j := ge
      rw [val]
      by_cases e30 : j = 30
      · subst e30; simp
      by_cases e29 : j = 29
      · subst e29; simp
      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
      exact (regsC j hj (by omega)).trans ((regsB j hj e30).trans (regsA j hj e29))
    · change (path1.out image c s.regs.gpr[29] s.regs.gpr[30]).g[0] = s.regs.gpr[0] / 2 + 1
      rw [val]
      simp
    · exact fun q outside => Library.outside_frame (s := s) (F := 32) (room := 0) mem q
        (outside _ area rfl)
  · -- On the odd path both pairs are still on the stack at the exit.
    have guard0 := guardEq.trans (decide_eq_true even)
    have spB : b.sp = below s 32 + BitVec.ofNat 64 16 := loc0
    have loc : b.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ =
        below s 32 + BitVec.ofNat 64 0 := FrameSlots.move spB (by decide +kernel)
    have acc := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc
    refine Rest.own (CertiFFI.Card.Tests.LeaveCall.Steps.half.path0.body (img := CertiFFI.Card.Tests.LeaveCall.image) known good det s _ b guard0
      (wide acc.1) (FrameSlots.aligned grant 1 (by decide) spB) acc.2) ?_
    have there : ∃ w, E.code 0x100000b0 w := exits _ (List.mem_cons_self ..)
    refine Rest.leaveCall known there good det (i := 6) Child.exitOK ?_
    intro t atExit _ snap
    refine ⟨fun _ => follows_none rfl .., _, rfl, ?_⟩
    change (_ → header.Arrives _ _ _ _ (answer s.regs.gpr[0])) ∧
      header.Holds _ _ _ _ _ _ _ _ _ (answer s.regs.gpr[0])
    rw [answer, ite_eq_right even]
    have spEnd : (CertiFFI.Card.Tests.LeaveCall.Steps.half.path0.out CertiFFI.Card.Tests.LeaveCall.image b).sp = below s 32 :=
      loc.trans (BitVec.add_zero _)
    have both : Versions.Effect (memory s) (CertiFFI.Card.Tests.LeaveCall.Steps.half.path0.out CertiFFI.Card.Tests.LeaveCall.image b).V
        (below s 32) 32 := by
      unfold CertiFFI.Card.Tests.LeaveCall.Steps.half.path0.out CertiFFI.Card.Tests.LeaveCall.Steps.half.path0.after5
        CertiFFI.Card.Tests.LeaveCall.Steps.half.path0.after4 CertiFFI.Card.Tests.LeaveCall.Steps.half.path0.after3 ByteAccess.savePair
      dsimp only
      exact FrameSlots.effect mem (by decide) (by decide) loc _
    refine ⟨fun _ => atExit, _, 32, none, _, rfl,
      ⟨snap.1, snap.2.1, snap.2.2.1.trans spEnd, trivial, snap.2.2.2.2⟩,
      Nat.le_refl _, rfl, (Child.exitValue b).trans (congrArg (· + 100) same), ?_,
      trivial, trivial, trivial, trivial, trivial, trivial⟩
    exact fun q outside => Library.outside_frame (s := s) (F := 32) (room := 0) both q
      (outside _ area rfl)

end CertiFFI.Card.Tests.LeaveOuter
end
