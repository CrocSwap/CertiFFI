/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.LeaveJump.Code
import CertiFFI.Card.Tests.JointClaim.LeaveJump.Paths
import CertiFFI.Card.Entry.CallSafety.JointClaimExits
import CertiFFI.Card.Entry.CallSafety.FlagValue

noncomputable section
namespace CertiFFI.Card.Tests.LeaveJump
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open Steps.next
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- All 64 bits of x0 are allowed. Both outcomes report all 64 bits. -/
abbrev header : Header :=
  { code := fun _ => CertiFFI.Card.Tests.LeaveJump.code, inputs := [⟨0, 0, 64, []⟩], kept := 18,
    answer := .bits 0 0 64, exits := [⟨0x100000b4, .bits 0 0 64⟩] }

def value (a : header.Seen) (_ : header.Held) : End header :=
  let n := a.x 0
  if n.toNat < 10 then
    .returns ⟨n + 1, (), ⟨(), (), (), (), (), ()⟩, []⟩
  else
    .leaves ⟨0, by decide⟩ n ⟨(), (), (), (), (), ()⟩

theorem test (s : State) :
    ∃ fl, (path0.after0 image (initial s)).fl = some fl ∧
      condHolds 8 fl = decide (9 < s.regs.gpr[0].toNat) := by
  refine ⟨_, rfl, ?_⟩
  exact FlagValue.hi64 s.regs.gpr[0] 9#64

/-- CMP discards its arithmetic result (destination XZR). -/
theorem unchanged (s : State) :
    (path0.out image (initial s)).g = s.regs.gpr := by
  change s.regs.gpr.setIfInBounds 31 _ = _
  apply Vector.ext
  intro i hi
  exact Vector.getElem_setIfInBounds_ne hi (by omega)

theorem added (s : State) :
    (path1.out image (initial s)).g =
      s.regs.gpr.setIfInBounds 0 (s.regs.gpr[0] + 1) := by
  unfold path1.out path1.after2
  have same : (path1.after1 image (initial s)).g = s.regs.gpr := unchanged s
  simp only [same]
  exact congrArg (fun x => s.regs.gpr.setIfInBounds 0 x)
    (Transfer.addImm s.regs.gpr (site image 2) s.regs.SP_EL0 0#5 0#5 1#12 (by decide))

theorem works : WorksJoint header () 0 (fun _ _ => True) (fun _ _ => 0) none (exactly value) := by
  refine ⟨?_, ?_⟩
  · intro e he
    cases List.mem_singleton.mp he
    refine ⟨?_, nofun⟩
    intro c hc
    cases List.mem_singleton.mp hc
    decide +kernel
  intro plan E s l good det start own hid m hs prem
  have there := prem.2.2.1 _ (List.mem_cons_self ..)
  obtain ⟨fl, flags, hi⟩ := test s
  refine Rest.ends_exit start (startSnap s) fun low link => ?_
  by_cases small : s.regs.gpr[0].toNat < 10
  · have guard : condHolds 8 fl = false := hi.trans (decide_eq_false (by omega))
    refine Rest.own (path1.body (img := image) l good det s _ (initial s) ⟨fl, flags, guard⟩) ?_
    refine Rest.finish good det (Layout.checkedRet l (i := 3) (by decide +kernel))
      low link (by rw [added]; simp) fun t stop floats snap => ?_
    refine ⟨fun _ => trivial, .returns ⟨s.regs.gpr[0] + 1, (), ⟨(), (), (), (), (), ()⟩, []⟩,
      ?_, fun _ => ⟨stop, floats⟩, (path1.out image (initial s)).g, (initial s).V, rfl,
      ⟨snap.1, snap.2.1, snap.2.2.1, trivial, snap.2.2.2.2⟩, ?_, by simp [AllPoint],
      ?_, nofun, trivial, trivial, fun _ _ => rfl, trivial, trivial,
      trivial, trivial, trivial, trivial⟩
    · unfold exactly value
      simp only [ite_eq_left (show ((header.seen s (header.replies own [])).x 0).toNat < 10 from small)]
      rfl
    · intro j hj ge
      have : 18 ≤ j := ge
      rw [added]
      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    · show reg 64 (path1.out image (initial s)).g 0 = s.regs.gpr[0] + 1
      rw [added]; simp [reg]
  · have guard : condHolds 8 fl = true := hi.trans (decide_eq_true (by omega))
    refine Rest.own (path0.body (img := image) l good det s _ (initial s) ⟨fl, flags, guard⟩) ?_
    refine Rest.leave (i := 4) l there good det (by decide +kernel) fun t atExit _ snap => ?_
    refine ⟨fun _ => trivial, .leaves ⟨0, by decide⟩ s.regs.gpr[0] ⟨(), (), (), (), (), ()⟩,
      ?_, fun _ => atExit, s.regs.gpr, 0, none, (initial s).V, rfl, ?_, Nat.le_refl _, rfl,
      ?_, fun _ _ => rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    · unfold exactly value
      simp only [ite_eq_right (show ¬ ((header.seen s (header.replies own [])).x 0).toNat < 10 from small)]
      rfl
    · have sp : below s 0 = s.regs.SP_EL0 := by simp [below]
      rw [sp]
      rw [← unchanged s]
      exact snap
    · show reg 64 s.regs.gpr 0 = s.regs.gpr[0]
      simp [reg]

end CertiFFI.Card.Tests.LeaveJump
end
