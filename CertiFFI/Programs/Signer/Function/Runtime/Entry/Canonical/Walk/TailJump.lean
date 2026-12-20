/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.ReleaseCount
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Tail.Trajectory
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Tail.SiteFields
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Avoid9
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Static8
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Static9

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

structure Leaving (C : Context) (q : Tail.Ent) (i : Nat) (s : State) : Prop where
  cur : C.At (Tail.idx i) s
  g : s.regs.gpr = q.gAt i
  sp : s.regs.SP_EL0 = q.spAt i

theorem skip42 (h : Leaving C q 0 s) :
    ∃ t, C.Read 1 s t ∧ Leaving C q 1 t := by
  have cur : C.At 42 s := h.cur
  have target : Forms.Branch.B.target x42 s.regs = C.pc 46 := by
    change s.regs._PC + 16#64 = _
    rw [cur.ready.atPC,Context.pc,BitVec.add_assoc]
    rfl
  have hw : Continues (word 42) := ⟨hav_42,by decide⟩
  have guard : BGuard s (word 42) x42 :=
    ⟨by decide +kernel,by decide +kernel,by decide +kernel,(cur.guard hw (by decide +kernel)).av,
      cur.bt,cur.sep,by
        rw [target,Context.pc,BitVec.toNat_add,BitVec.toNat_ofNat]
        have := C.low
        omega⟩
  obtain ⟨t,_,_,r⟩ := jump cur.ready guard
  obtain ⟨run,next⟩ := Context.readStep cur (by decide) (by decide : 46 < 57)
    hw static_46 r.cycle r.extra r.vec (r.pc.trans target) (fun x _ => r.frame x)
  exact ⟨t,run,next,r.gpr.trans h.g,r.sp.trans h.sp⟩

theorem cmp46 (h : Leaving C q 1 s) (bit : q.g0[20] = 0#64 ∨ q.g0[20] = 1#64) :
    ∃ t, C.Read 1 s t ∧ Leaving C q 2 t ∧ t.regs.PSTATE.Z = q.z := by
  have cur : C.At 46 s := h.cur
  have hw : Continues (word 46) := ⟨hav_46,by decide⟩
  obtain ⟨t,_,_,r⟩ := subsImm cur.ready (cur.guard hw (by decide +kernel)) x46
    (by decide +kernel) (by decide +kernel)
  obtain ⟨run,next⟩ := regNext cur (by decide) hw static_47 r
  have op : op64U x46.Rn (projRegs s) = q.g0[20] := by
    change s.regs.gpr[20] = _
    rw [h.g];rfl
  refine ⟨t,run,⟨next,?_,r.out.2.2.2.1.trans h.sp⟩,?_⟩
  · rw [r.out.2.1,h.g,show x46.Rd.toNat = 31 by rfl]
    simp [Vector.setIfInBounds,Array.setIfInBounds,Tail.Ent.gAt,Tail.Ent.stepG]
  · rw [r.out.2.2.1.2.1]
    unfold addSubImmU Tail.Ent.z
    rw [op]
    rcases bit with b|b <;> rw [b] <;> rfl

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
