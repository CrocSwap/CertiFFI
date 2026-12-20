/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.TailJump
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Csinc

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open KitL1 IsaWitness.Std.UserView Tail
variable {C : Context} {q : Tail.Ent} {s t : State} {i : Nat}

theorem cset47 (h : Leaving C q 2 s) (z : s.regs.PSTATE.Z = q.z)
    (bit : q.g0[20] = 0#64 ∨ q.g0[20] = 1#64) :
    ∃ t, C.Read 1 s t ∧ Leaving C q 3 t := by
  have cur : C.At 47 s := h.cur
  have hw : Continues (word 47) := ⟨hav_47,by decide⟩
  obtain ⟨t,_,_,r⟩ := csinc cur.ready (cur.guard hw (by decide +kernel)) x47
    (by decide +kernel) (by decide +kernel)
  obtain ⟨run,next⟩ := regNext cur (by decide) hw static_48 r
  refine ⟨t,run,next,?_,r.out.2.2.2.1.trans h.sp⟩
  have cond : holdsU (Forms.Conditional.Csinc.operands x47).condition (projRegs s) =
      !(s.regs.PSTATE.Z == 1#1) := by rw [holdsU_eq _ _ cur.ready.el];rfl
  have val : selectU true false (Forms.Conditional.Csinc.operands x47) (projRegs s) =
      q.result := by
    unfold selectU
    rw [cond,z]
    unfold Tail.Ent.z Tail.Ent.result
    rcases bit with b|b <;> rw [b] <;> rfl
  rw [r.out.2.1,val,h.g];rfl

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
