/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.BranchCalls
public import CertiFFI.Card.Interrupt.RegPair
public import IsaWitness.ModelIface.Arch.Export.RuntimeBranch
import IsaWitness.ModelIface.Arch.Export.BranchProfOff
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.ProfileOff

public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView IsaWitness.Std.UserView.SpeQuery
open IsaWitness.ModelIface.Step.TwoRun.ProfileOff
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts (agree_refl)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

private theorem BranchRegs.reads [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.ForArch] {r q : Regs} (h : BranchRegs r q) : Agree speReads r q := by
  have step (a b : Regs) (e : ∀ l ∈ speReads, l.copy a b = l.copy b b) : Agree speReads a b :=
    fun l hl => (e l hl).trans (agree_refl (r := b) (l := l) _ (.head _))
  induction h <;> (try apply IsaWitness.Std.Cycle.InstrFrame.agreeL_trans (by assumption : Agree speReads r _)) <;> apply step
  all_goals
    intro l hl
    simp only [speReads, regimeReads, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

private def flag : Loc := .bBool .SPESamplePreviousBranchAddressValid
private def clear : Regs → Regs := Register.SPESamplePreviousBranchAddressValid.set false

private theorem clearFrame : Footprint.Frames [flag] clear := by
  intro r
  have self := agree_refl (r := r) (l := flag) _ (.head _)
  simpa [Footprint.restore, flag, Loc.copy, clear, Register.SPESamplePreviousBranchAddressValid,
    ArmFull.Regs.ref_Bool, RegMap.set] using self

private theorem clearAgree (r a : Regs) : Agree [flag] (clear r) (clear a) := by
  intro l hl
  rw [List.mem_singleton.mp hl]
  simp [flag, Loc.copy, clear, Register.SPESamplePreviousBranchAddressValid, ArmFull.Regs.ref_Bool,
    RegMap.set]

/-- Each profiling call uses its own target and choices. The taken case clears
the previous-address validity bit in both register files. -/
theorem BranchCalls.ofOff [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    {obs : List Loc} {M : Memory → Memory → Prop} {r a : State}
    (closed : ClosedWrites obs replayWrites) (hr : Debug.Off r) (ha : Debug.Off a) :
    BranchCalls (Related obs replayWrites r.regs a.regs M) r.regs a.regs := by
  constructor
  · intro s g tg bt c tk
    obtain ⟨t,run,_⟩ := IsaWitness.ModelIface.Arch.RuntimeBranch.spe s
      (speOffR_of_answers hr.speOff s g.reads) tg bt c tk
    exact ⟨t,run⟩
  intro s u g f rel tg tg' bt c tk t run
  obtain ⟨t',eq,regs,mem,_⟩ := IsaWitness.ModelIface.Arch.RuntimeBranch.spe s
    (speOffR_of_answers hr.speOff s g.reads) tg bt c tk
  rw [run] at eq
  cases eq
  obtain ⟨b,ok,regs',mem',_⟩ := IsaWitness.ModelIface.Arch.RuntimeBranch.spe u
    (speOffR_of_answers ha.speOff u f.reads) tg' bt c tk
  refine ⟨b,ok,?_,by rw [mem,mem']; exact rel.2⟩
  cases tk
  · exact ⟨by rw [regs,regs']; exact rel.1.agree, by rw [regs]; exact rel.1.left,
      by rw [regs']; exact rel.1.right, by rw [regs,regs']; exact rel.1.written⟩
  · have next := rel.1.update closed (g := fun _ => clear) (fun _ => clearFrame)
      (by decide +kernel) (clearAgree s.regs u.regs)
    exact ⟨by rw [regs,regs']; exact next.agree, by rw [regs]; exact next.left,
      by rw [regs']; exact next.right, by rw [regs,regs']; exact next.written⟩

end CertiFFI.Card.Interrupt.Replay
end
