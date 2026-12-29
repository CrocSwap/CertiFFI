/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.LeaveCall.Code
import CertiFFI.Card.Tests.JointClaim.LeaveCall.Paths
import CertiFFI.Card.Entry.CallSafety.JointClaimExitCall
import CertiFFI.Card.Entry.CallSafety.LoopScalar
import CertiFFI.Card.Entry.CallSafety.BranchValue

noncomputable section
namespace CertiFFI.Card.Tests.LeaveCall
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
open Steps.half
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

abbrev header : Header :=
  { code := fun _ => code, kept := 18, answer := .bits 0 0 64,
    exits := [⟨0x100000b0, .bits 0 0 64⟩] }

def answer (n : BitVec 64) : End header :=
  if n.toNat % 2 = 0 then
    .returns ⟨n / 2, (), ⟨(), (), (), (), (), ()⟩, []⟩
  else
    .leaves ⟨0, by decide⟩ (n + 100) ⟨(), (), (), (), (), ()⟩

def value (a : header.Seen) (_ : header.Held) := answer (a.x 0)

/-- Pin the width to 64 so `decide` can compute the UBFM masks. -/
private def halfMasks : Option (BitVec 64 × BitVec 64) := Bitfield.masks ⟨1, 1, 1, 63, 0, 0⟩
private theorem masks : halfMasks = some (0xffffffffffffffff#64, 0x7fffffffffffffff#64) := by decide +kernel

private theorem maskEq : Bitfield.masks ⟨1, 1, 1, 63, 0, 0⟩ = some (0xffffffffffffffff#64, 0x7fffffffffffffff#64) := masks

/-- Instruction 1 implements unsigned division by two for all 64-bit words. -/
theorem shift (s : State) :
    (path1.out image (initial s)).g =
      s.regs.gpr.setIfInBounds 0 (s.regs.gpr[0] / 2) := by
  unfold path1.out path1.after1
  dsimp only
  apply congrArg (s.regs.gpr.setIfInBounds 0)
  simp only [maskEq]
  refine (Scalar.lsrX s.regs.gpr 0 0 1 0xffffffffffffffff 0x7fffffffffffffff (by decide) (by decide +kernel) (by decide +kernel)).trans ?_
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_udiv]
  rfl

/-- TBNZ reads w0. Its low bit also gives the parity of x0. -/
theorem branch (s : State) :
    (!tbzIsZero 0 0 0 (initial s).g) = decide (s.regs.gpr[0].toNat % 2 ≠ 0) := by
  refine (BranchValue.bitLSet s.regs.gpr 0 (by decide) (v := s.regs.gpr[0]) rfl 0
    (m := 1#64) (by decide)).trans ?_
  have eq : (s.regs.gpr[0] &&& 1#64).toNat = s.regs.gpr[0].toNat % 2 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  have iff : s.regs.gpr[0] &&& 1#64 = 0#64 ↔ s.regs.gpr[0].toNat % 2 = 0 :=
    ⟨fun h => eq.symm.trans (congrArg BitVec.toNat h),
     fun h => BitVec.eq_of_toNat_eq (eq.trans h)⟩
  simp only [ne_eq, iff]

theorem exitOK : callOutOK code.pc code.text 6 0x100000b0 = true := by decide +kernel

theorem exitValue (s : State) :
    (Return.link (site image 6) (path0.out image (initial s))).g[0] =
      s.regs.gpr[0] + 100 := by
  rw [Return.link_arg _ _ ⟨0, by decide⟩ (by decide)]
  change ((s.regs.gpr.setIfInBounds 0 _).setIfInBounds 29 _)[0] = _
  rw [Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_self]
  exact Transfer.addImm _ _ _ 0 0 100 (by decide)

theorem works : WorksJoint header () 0 (fun _ _ => True) (fun _ _ => 16) none (exactly value) := by
  constructor
  · intro e he
    cases List.mem_singleton.mp he
    refine ⟨?_, nofun⟩
    intro c hc
    cases List.mem_singleton.mp hc
    decide +kernel
  intro plan E s l good det start own hid m hs prem
  obtain ⟨_, _, exits, _, _, lent, _⟩ := prem
  refine Rest.ends_exit (fars := []) (lands := []) start (startSnap s) fun low link => ?_
  by_cases even : s.regs.gpr[0].toNat % 2 = 0
  · -- Even. Shift and return through the original x30.
    have guard0 := (branch s).trans (decide_eq_false (not_not_intro even))
    refine Rest.own (path1.body (img := image) l good det s _ (initial s) guard0) ?_
    refine Rest.finish good det (Layout.checkedRet l (i := 2) (by decide +kernel)) low link
      (by rw [shift]; simp) ?_
    intro t stop floats snap
    refine ⟨fun _ => follows_none rfl .., _, rfl, ?_⟩
    change (_ → header.Arrives _ _ _ _ (answer s.regs.gpr[0])) ∧
      header.Holds _ _ _ _ _ _ _ _ _ (answer s.regs.gpr[0])
    rw [answer, ite_eq_left even]
    refine ⟨fun _ => ⟨stop, floats⟩, _, _, rfl, snap, ?_, by simp [AllPoint], ?_,
      nofun, trivial, trivial, fun _ _ => rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    · intro j hj ge
      rw [shift]
      exact Vector.getElem_setIfInBounds_ne _ (by have : 18 ≤ j := ge; omega)
    · change (path1.out image (initial s)).g[0] = s.regs.gpr[0] / 2
      rw [shift, Vector.getElem_setIfInBounds_self]
  · -- Odd. Save x29 and x30 in the lent frame, add 100 and leave by BL.
    have guard0 := (branch s).trans (decide_eq_true even)
    have stack : StackGiven 16 E s := lent (show (16 : Nat) ≠ 0 by decide)
    have sp0 : s.regs.SP_EL0 = below s 16 + BitVec.ofNat 64 16 := FrameSlots.top _ _
    have loc : s.regs.SP_EL0 + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ =
        below s 16 + BitVec.ofNat 64 0 := FrameSlots.move sp0 (by decide +kernel)
    have acc := FrameSlots.grantAt stack.bytes 0 16 16 (by decide) (by decide) (by decide) loc
    let all := header.allAreas 0 s hid 16 m ++ header.errnoArea own
    have area : (⟨true, below s 16, 16⟩ : Area) ∈ all := List.mem_cons_self ..
    have wide : CertiFFI.Card.Interrupt.SpanAt (InAreas all)
        (s.regs.SP_EL0 + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16 :=
      ⟨acc.1.low, acc.1.aligned, fun i hi => ⟨_, area, acc.1.covers i hi⟩⟩
    refine Rest.own (path0.body (img := image) l good det s _ (initial s) guard0 wide
      (FrameSlots.aligned stack.bytes 1 (by decide) sp0) acc.2) ?_
    have there : ∃ w, E.code 0x100000b0 w := exits _ (List.mem_cons_self ..)
    refine Rest.leaveCall l there good det (i := 6) exitOK ?_
    intro t atExit _ snap
    refine ⟨fun _ => follows_none rfl .., _, rfl, ?_⟩
    change (_ → header.Arrives _ _ _ _ (answer s.regs.gpr[0])) ∧
      header.Holds _ _ _ _ _ _ _ _ _ (answer s.regs.gpr[0])
    rw [answer, ite_eq_right even]
    have spEnd : (path0.out image (initial s)).sp = below s 16 := loc.trans (BitVec.add_zero _)
    have mem : Versions.Effect (memory s) (path0.out image (initial s)).V (below s 16) 16 := by
      unfold path0.out path0.after5 path0.after4 path0.after3 ByteAccess.savePair
      dsimp only
      exact FrameSlots.effect (V := memory s) (fun _ _ => rfl) (by decide) (by decide) loc _
    refine ⟨fun _ => atExit, _, 16, none, _, rfl,
      ⟨snap.1, snap.2.1, snap.2.2.1.trans spEnd, trivial, snap.2.2.2.2⟩,
      Nat.le_refl _, rfl, exitValue s, ?_, trivial, trivial, trivial, trivial, trivial, trivial⟩
    exact fun q outside => Library.outside_frame (s := s) (F := 16) (room := 0) mem q
      (outside _ area rfl)

end CertiFFI.Card.Tests.LeaveCall
end
