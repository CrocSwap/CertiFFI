/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.LeaveNever.Code
import CertiFFI.Card.Tests.JointClaim.LeaveNever.Paths
import CertiFFI.Card.Entry.CallSafety.JointClaimExitCall
import CertiFFI.Card.Entry.CallSafety.LoopScalar
import CertiFFI.Card.Entry.CallSafety.BranchValue
/-! Our own example of a function that NEVER COMES BACK. In C:
  void stop(unsigned long n) { if (n & 1) die(n + 100); leave(n >> 1); }
Every call ends at the first instruction of `die` or of `leave`. What the two do is not said: if one of them came back, the statement would say nothing of what follows. The last instruction of `stop` is a call. -/

noncomputable section
namespace CertiFFI.Card.Tests.LeaveNever
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
open Steps.stop
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- No result, for no call comes back. The exits in the order of --exit: `die`, `leave`. Each gets a number of 64 bits in x0. -/
abbrev header : Header :=
  { code := fun _ => code, kept := 18, answer := .void, exits := [⟨0x10000114, .bits 0 0 64⟩, ⟨0x10000110, .bits 0 0 64⟩] }

/-- An even number goes to `leave`, halved. An odd one goes to `die`, with 100 more (modulo 2^64). -/
def goes (n : BitVec 64) : End header :=
  if n.toNat % 2 = 0 then .leaves ⟨1, by decide⟩ (n / 2) ⟨(), (), (), (), (), ()⟩ else .leaves ⟨0, by decide⟩ (n + 100) ⟨(), (), (), (), (), ()⟩
def value (a : header.Seen) (_ : header.Held) := goes (a.x 0)

private def halfMasks : Option (BitVec 64 × BitVec 64) := Bitfield.masks ⟨1, 1, 1, 63, 0, 0⟩
private theorem masks : halfMasks = some (0xffffffffffffffff#64, 0x7fffffffffffffff#64) := by decide +kernel
private theorem maskEq : Bitfield.masks ⟨1, 1, 1, 63, 0, 0⟩ = some (0xffffffffffffffff#64, 0x7fffffffffffffff#64) := masks

/-- The shift is a division by two. -/
theorem shift (t : StateSnap) : (path2.out image t).g = t.g.setIfInBounds 0 (t.g[0] / 2) := by
  unfold path2.out path2.after5
  dsimp only
  apply congrArg (t.g.setIfInBounds 0)
  simp only [maskEq]
  refine (Scalar.lsrX t.g 0 0 1 0xffffffffffffffff 0x7fffffffffffffff (by decide) (by decide +kernel) (by decide +kernel)).trans ?_
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_udiv]
  rfl

theorem kept (s : State) : (path0.out image (initial s)).g[0] = s.regs.gpr[0] := Vector.getElem_setIfInBounds_ne _ (by decide)

/-- TBZ reads w0. Its low bit also gives the parity of x0. -/
theorem branch (s : State) : (!tbzIsZero 0 0 0 (path0.after1 image (initial s)).g) = decide (s.regs.gpr[0].toNat % 2 ≠ 0) := by
  refine (BranchValue.bitLSet (path0.after1 image (initial s)).g 0 (by decide) (v := s.regs.gpr[0]) (kept s) 0 (m := 1#64) (by decide)).trans ?_
  have eq : (s.regs.gpr[0] &&& 1#64).toNat = s.regs.gpr[0].toNat % 2 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  have iff : s.regs.gpr[0] &&& 1#64 = 0#64 ↔ s.regs.gpr[0].toNat % 2 = 0 :=
    ⟨fun h => eq.symm.trans (congrArg BitVec.toNat h), fun h => BitVec.eq_of_toNat_eq (eq.trans h)⟩
  simp only [ne_eq, iff]

theorem dieOK : callOutOK code.pc code.text 4 0x10000114 = true := by decide +kernel
theorem leaveOK : callOutOK code.pc code.text 6 0x10000110 = true := by decide +kernel

theorem dieValue (s : State) : (Return.link (site image 4) (path1.out image (initial s))).g[0] = s.regs.gpr[0] + 100 := by
  rw [Return.link_arg _ _ ⟨0, by decide⟩ (by decide)]
  change ((s.regs.gpr.setIfInBounds 29 _).setIfInBounds 0 _)[0] = _
  rw [Vector.getElem_setIfInBounds_self]
  refine (Transfer.addImm _ _ _ 0 0 100 (by decide)).trans ?_
  exact congrArg (· + 100) (Vector.getElem_setIfInBounds_ne _ (by decide))

theorem leaveValue (s : State) : (Return.link (site image 6) (path2.out image (path0.out image (initial s)))).g[0] = s.regs.gpr[0] / 2 := by
  rw [Return.link_arg _ _ ⟨0, by decide⟩ (by decide)]
  change (path2.out image (path0.out image (initial s))).g[0] = _
  rw [shift, Vector.getElem_setIfInBounds_self, kept]

theorem works : WorksJoint header () 0 (fun _ _ => True) (fun _ _ => 16) none (exactly value) := by
  constructor
  · intro e he
    refine ⟨?_, nofun⟩
    intro c hc
    cases List.mem_singleton.mp hc
    rcases List.mem_cons.mp he with rfl | he
    · decide +kernel
    · cases List.mem_singleton.mp he
      decide +kernel
  intro plan E s l good det start own hid m hs prem
  obtain ⟨_, _, exits, _, _, lent, _⟩ := prem
  refine Rest.ends_exit (fars := []) (lands := []) start (startSnap s) fun low link => ?_
  have stack : StackGiven 16 E s := lent (show (16 : Nat) ≠ 0 by decide)
  have sp0 : s.regs.SP_EL0 = below s 16 + BitVec.ofNat 64 16 := FrameSlots.top _ _
  have loc : s.regs.SP_EL0 + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = below s 16 + BitVec.ofNat 64 0 := FrameSlots.move sp0 (by decide +kernel)
  have acc := FrameSlots.grantAt stack.bytes 0 16 16 (by decide) (by decide) (by decide) loc
  let all := header.allAreas 0 s hid 16 m ++ header.errnoArea own
  have area : (⟨true, below s 16, 16⟩ : Area) ∈ all := List.mem_cons_self ..
  have wide : CertiFFI.Card.Interrupt.SpanAt (InAreas all) (s.regs.SP_EL0 + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16 :=
    ⟨acc.1.low, acc.1.aligned, fun i hi => ⟨_, area, acc.1.covers i hi⟩⟩
  have saved : Versions.Effect (memory s) (path0.out image (initial s)).V (below s 16) 16 := by
    unfold path0.out path0.after2 path0.after1 path0.after0 ByteAccess.savePair
    dsimp only
    exact FrameSlots.effect (V := memory s) (fun _ _ => rfl) (by decide) (by decide) loc _
  have spEnd : (path0.out image (initial s)).sp = below s 16 := loc.trans (BitVec.add_zero _)
  by_cases even : s.regs.gpr[0].toNat % 2 = 0
  · have zero : tbzIsZero 0 0 0 (path0.after1 image (initial s)).g = true := by
      have h := (branch s).trans (decide_eq_false (not_not_intro even))
      simpa using h
    refine Rest.own (path0.body (img := image) l good det s _ (initial s) wide (FrameSlots.aligned stack.bytes 1 (by decide) sp0) acc.2 zero) ?_
    refine Rest.own (path2.body (img := image) l good det s _ (path0.out image (initial s))) ?_
    refine Rest.leaveCall l (exits _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) good det (i := 6) leaveOK ?_
    intro t atExit _ snap
    refine ⟨fun _ => follows_none rfl .., _, rfl, ?_⟩
    change (_ → header.Arrives _ _ _ _ (goes s.regs.gpr[0])) ∧ header.Holds _ _ _ _ _ _ _ _ _ (goes s.regs.gpr[0])
    rw [goes, ite_eq_left even]
    refine ⟨fun _ => atExit, _, 16, none, _, rfl, ⟨snap.1, snap.2.1, snap.2.2.1.trans spEnd, trivial, snap.2.2.2.2⟩,
      Nat.le_refl _, rfl, leaveValue s, ?_, trivial, trivial, trivial, trivial, trivial, trivial⟩
    exact fun q outside => Library.outside_frame (s := s) (F := 16) (room := 0) saved q (outside _ area rfl)
  · have one : tbzIsZero 0 0 0 (path1.after1 image (initial s)).g = false := by
      have h : tbzIsZero 0 0 0 (path0.after1 image (initial s)).g = false := by
        have h := (branch s).trans (decide_eq_true even)
        simpa using h
      exact h
    refine Rest.own (path1.body (img := image) l good det s _ (initial s) wide (FrameSlots.aligned stack.bytes 1 (by decide) sp0) acc.2 one) ?_
    refine Rest.leaveCall l (exits _ (List.mem_cons_self ..)) good det (i := 4) dieOK ?_
    intro t atExit _ snap
    refine ⟨fun _ => follows_none rfl .., _, rfl, ?_⟩
    change (_ → header.Arrives _ _ _ _ (goes s.regs.gpr[0])) ∧ header.Holds _ _ _ _ _ _ _ _ _ (goes s.regs.gpr[0])
    rw [goes, ite_eq_right even]
    refine ⟨fun _ => atExit, _, 16, none, _, rfl, ⟨snap.1, snap.2.1, snap.2.2.1.trans spEnd, trivial, snap.2.2.2.2⟩,
      Nat.le_refl _, rfl, dieValue s, ?_, trivial, trivial, trivial, trivial, trivial, trivial⟩
    exact fun q outside => Library.outside_frame (s := s) (F := 16) (room := 0) saved q (outside _ area rfl)

end CertiFFI.Card.Tests.LeaveNever
end
