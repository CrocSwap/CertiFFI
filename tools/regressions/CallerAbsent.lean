/- SPDX-License-Identifier: Apache-2.0 -/
/-
This regression file has no module header, and nothing imports it. Like `CallerInterrupted.lean` it imports two
program folders: `CertiFFI/Programs/CallerDemo`, whose function `pick` calls `scale`, and `CertiFFI/Programs/Signer`.
The example runs on the signer's kernel record and memory image, with the two functions added to that memory.
It states nothing about the signer.

What it checks: the generated certificate `Demo.pick.certified` carries over to a start in which nothing that `pick`
needs is in memory, neither its code nor its stack. This is the step from a pass of the tool to such a start, for one
real function with a call and with written memory. The conditions are those of `AbsentStart`, and that Linux lets the
program write to the 32 stack bytes. They are taken from `Mapped`, `CodeImage` and what is assumed about Linux
(`PageWise`, and that the processor ignores the top byte). The third, that the contents of a missing page are fixed, is
in `Mapped.known` and `CodeImage`. `CoveredFrom` speaks about every execution from that start that meets the premises
about the machine and returns: it ends with 126 in x0. The file does not show that such an execution exists.
-/
import CertiFFI.Card.Entry.InterruptedTwinSupply
import CertiFFI.Programs.CallerDemo.Function.Gen.Interrupted
import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Caller.Absent

noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller.Absent
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State)
open CertiFFI.Programs.CallerDemo.Function (image pickM)
open CertiFFI.Programs.CallerDemo.Function.Demo
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000
variable {t : State}

theorem linked : pick.Linked image pick.jointPlan env := by
  refine pick.linked ?_ ?_
  · have h : ∀ i : Fin 11, pick.site image i.val = pcC + BitVec.ofNat 64 (4 * i.val) ∧
        pick.listing.words i.val = wordsC.getD i.val 0 := by decide +kernel
    intro i hi
    have hi' : i < 11 := hi
    exact ⟨⟨i, by omega⟩, by change i ≠ 11; omega, (h ⟨i, hi'⟩).1, (h ⟨i, hi'⟩).2⟩
  · have h : ∀ i : Fin 3, scale.site image i.val = pcC + BitVec.ofNat 64 (4*(12 + i.val)) ∧
        scale.listing.words i.val = wordsC.getD (12 + i.val) 0 := by decide +kernel
    intro i hi
    have hi' : i < 3 := hi
    exact ⟨⟨12 + i, by omega⟩, by change 12 + i ≠ 11; omega, (h ⟨i, hi'⟩).1, (h ⟨i, hi'⟩).2⟩

/-- The certificate of `pick` as the claim for real starts with absent pages. Acceptance builds this form;
the generated file states the older one, for a start with everything in memory, so it is proved by hand here. -/
theorem claim (start : Region.At env (pick.site image 0) t) (grant : CalleeFrame.ByteBudget env t (pick.bottom t) pick.abi.frame)
    (room : pick.abi.frame ≤ t.regs.SP_EL0.toNat ∧ t.regs.SP_EL0.toNat ≤ 2^55 ∧ t.regs.SP_EL0.toNat % 16 = 0) :
    InterruptibleFrom env t (pick.stackScope t) (fun n => n = pick.steps t)
      (pick.Done t (pickM t.regs.gpr[0] t.regs.gpr[1])) :=
  fun low lr _ _ _ _ code data core same =>
    Interrupted.coverTwin safe start code data (RetryPlan.both pick.retries scale.retries) core.facts same rfl
      (pick.certified.2 pick.jointPlan (Interrupted.cleared env) t
        (by have h := linked; clear_entry h) (by have h := safe; clear_entry h) det (by clear_entry start)
        (by clear_entry grant) room low lr)

/-- The stack bytes: declared, and Linux lets the program write to them. -/
theorem stack : Writable env Declared kernelG sG low 32 where
  low := by decide +kernel
  all j hj := ⟨_, .inr ⟨j, hj, rfl⟩, rfl⟩
  permit j hj := (stackMay j hj).1
  wx j hj _ _ _ := (stackMay j hj).2
  inside := budget.inW

theorem spG : sG.regs.SP_EL0 - BitVec.ofNat 64 32 = low := by rw [sG_regs]; exact sC_bottom
theorem x0 : sG.regs.gpr[0] = 7#64 := by
  have h : (Vector.ofFn callX)[0] = callX ⟨0, by decide⟩ := Vector.getElem_ofFn _
  have g : sG.regs.gpr = Vector.ofFn callX := by rw [sG_regs, sC_regs]; exact s0_gpr
  simp only [g]; exact h
theorem x1 : sG.regs.gpr[1] = 100#64 := by
  have h : (Vector.ofFn callX)[1] = callX ⟨1, by decide⟩ := Vector.getElem_ofFn _
  have g : sG.regs.gpr = Vector.ofFn callX := by rw [sG_regs, sC_regs]; exact s0_gpr
  simp only [g]; exact h
theorem entryPC : sG.regs._PC = pick.site image 0 := by
  have h : pick.site image 0 = pcC := by decide +kernel
  rw [h, sG_regs]; exact sC_pc

/-- `pick 7 100` with neither code nor stack in memory at the start. Every execution that `CoveredFrom` speaks about
ends with 126 in x0. `t` is the same start with all declared pages present. -/
theorem pickAbsent (launch : Launch) :
    (∀ v, TagClosed Declared v → IsaWitness.Std.Translate.el0ReadByte? sG v = none) ∧
    ∃ t, Interrupted.Twin launch Declared kernelG t sG ∧
      Interrupted.CoveredFrom launch Declared kernelG env t sG (fun n => n = pick.steps t)
        (fun u => u.regs.gpr[0] = 126#64 ∧ pick.Done t 126#64 u) := by
  refine ⟨fun _ h => absent h, ?_⟩
  obtain ⟨c, _, _, _, _, h⟩ := mappedStart
  obtain ⟨t, ready, same, covered⟩ := h.interrupted (launch := launch) (scope := pick.stackScope)
    (fits := fun t n => n = pick.steps t) (Done := fun t => pick.Done t (pickM t.regs.gpr[0] t.regs.gpr[1]))
    safe retLow (by rw [sG_regs]; exact link) codeDeclared
    (fun t e v m => by
      change KitMem.InFootX (t.regs.SP_EL0 - BitVec.ofNat 64 32) 32 v at m
      rw [e, spG] at m; exact .inr m)
    (fun t start same ready => by
      rw [entryPC] at start
      refine claim start ?_ ?_
      · change CalleeFrame.ByteBudget env t (t.regs.SP_EL0 - BitVec.ofNat 64 32) 32
        rw [ready.regs, spG]
        exact ready.budget start same stack (by decide +kernel)
      · rw [ready.regs, sG_regs]; exact spRange)
  refine ⟨t, same, ?_⟩
  obtain ⟨n, u, whole, ret, fits, done, going⟩ := covered
  have value : pickM t.regs.gpr[0] t.regs.gpr[1] = 126#64 := by
    rw [ready.regs, x0, x1]; decide +kernel
  rw [value] at done
  refine ⟨n, u, whole, ret, fits, ⟨?_, done⟩, going⟩
  obtain ⟨g, V, at_, _, _, out⟩ := done
  have e : u.regs.gpr = g := at_.2.1
  simp only [e]; exact out

/--
info: 'CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller.Absent.pickAbsent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pickAbsent
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller.Absent
