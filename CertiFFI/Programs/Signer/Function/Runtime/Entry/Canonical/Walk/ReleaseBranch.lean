/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.ReleaseCount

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

open KitL1 IsaWitness.Std.UserView
open RC
variable {C : Context} {q : RC.Ent} {s t : State} {i : Nat}

theorem fall39 (h : Releasing C q 3 s) (z : s.regs.PSTATE.Z = 1#1) :
    ∃ t, C.Read 1 s t ∧ Releasing C q 4 t := by
  have cur : C.At 39 s := h.cur
  have target : Forms.Branch.Cond.target x39.imm19 s.regs = C.pc 43 := by
    change s.regs._PC + 16#64 = _
    rw [cur.ready.atPC,Context.pc,BitVec.add_assoc]
    rfl
  have hw : Continues (word 39) := ⟨hav_39,by decide⟩
  have guard : BcondGuard s (word 39) x39 :=
    ⟨by decide +kernel,by decide +kernel,by decide +kernel,(cur.guard hw (by decide +kernel)).av,
      cur.bt,cur.sep,by
        rw [target,Context.pc,BitVec.toNat_add,BitVec.toNat_ofNat]
        have := C.low
        omega⟩
  obtain ⟨t,_,_,r⟩ := bcond cur.ready guard
  have pos : t.regs._PC = C.pc 40 := by
    rw [r.pc,target,cur.ready.atPC,C.next]
    change (if !(s.regs.PSTATE.Z == 1#1) then _ else _) = _
    rw [z];rfl
  obtain ⟨run,next⟩ := Context.readStep cur (by decide) (by decide : 40 < 57)
    hw static_40 r.cycle r.extra r.vec pos (fun q _ => r.frame q)
  exact ⟨t,run,next,by rw [r.gpr,h.g];rfl,r.sp.trans h.sp⟩

theorem block40 (h : Releasing C q 4 s) :
    ∃ t, C.Read 1 s t ∧ Releasing C q 5 t := by
  have cur : C.At 40 s := h.cur
  have hw : Continues (word 40) := ⟨hav_40,by decide⟩
  obtain ⟨t,_,_,r⟩ := orr cur.ready (cur.guard hw (by decide +kernel)) x40
    (by decide +kernel) (by decide +kernel) (by decide)
  obtain ⟨run,next⟩ := regNext cur (by decide) hw static_41 r
  refine ⟨t,run,next,?_,r.out.2.2.2.1.trans h.sp⟩
  rw [r.out.2.1,orrValue,gprVec_projRegs,h.g]
  change (q.gAt 4).setIfInBounds 0 (0#64 ||| ((q.gAt 4)[19] <<< 0)) = _
  simp [RC.Ent.gAt,RC.Ent.stepG,RC.Ent.blk]

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
