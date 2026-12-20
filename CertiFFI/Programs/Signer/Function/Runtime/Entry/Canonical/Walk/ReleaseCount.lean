/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Compared
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.RC.Trajectory
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.RC.SiteFields
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Avoid7
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Avoid8
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Static7
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Subs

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

structure Releasing (C : Context) (q : RC.Ent) (i : Nat) (s : State) : Prop where
  cur : C.At (36 + i) s
  g : s.regs.gpr = q.gAt i
  sp : s.regs.SP_EL0 = q.sp

theorem count36 (h : Releasing C q 0 s) (data : ReadSite s q.blk 4 1#32) :
    ∃ t, C.Read 1 s t ∧ Releasing C q 1 t := by
  have cur : C.At 36 s := h.cur
  have hw : Continues (word 36) := ⟨hav_36,by decide⟩
  have addr : KitLdpPost.baseVal x36.Rn s.regs + Forms.LoadStore.LdrImmU.offset x36 = q.blk := by
    change s.regs.gpr[19] + 0#64 = _
    rw [BitVec.add_zero,h.g];rfl
  obtain ⟨t,_,_,r⟩ := ldr cur.ready x36 (by decide +kernel) (by decide +kernel) (by decide) 1#32
    (ReadSite.guard (sz := Forms.LoadStore.LdrImmU.dsz x36) data cur hw (by decide +kernel)
      (fun bad => ((by decide : x36.Rn.toNat ≠ 31) bad).elim) (by decide) addr)
  obtain ⟨run,next⟩ := loaded cur (by decide) hw static_37 r
  exact ⟨t,run,next,by rw [r.gpr,h.g];rfl,r.kept.1.1.trans h.sp⟩

theorem result37 (h : Releasing C q 1 s) :
    ∃ t, C.Read 1 s t ∧ Releasing C q 2 t := by
  have cur : C.At 37 s := h.cur
  have hw : Continues (word 37) := ⟨hav_37,by decide⟩
  obtain ⟨t,_,_,r⟩ := orr cur.ready (cur.guard hw (by decide +kernel)) x37
    (by decide +kernel) (by decide +kernel) (by decide)
  obtain ⟨run,next⟩ := regNext cur (by decide) hw static_38 r
  refine ⟨t,run,next,?_,r.out.2.2.2.1.trans h.sp⟩
  rw [r.out.2.1,orrValue,gprVec_projRegs,h.g]
  change (q.gAt 1).setIfInBounds 20 (0#64 ||| ((q.gAt 1)[0] <<< 0)) = _
  simp [RC.Ent.gAt,RC.Ent.stepG]

theorem dec38 (h : Releasing C q 2 s) :
    ∃ t, C.Read 1 s t ∧ Releasing C q 3 t ∧ t.regs.PSTATE.Z = 1#1 := by
  have cur : C.At 38 s := h.cur
  have hw : Continues (word 38) := ⟨hav_38,by decide⟩
  obtain ⟨t,_,_,r⟩ := subsImm cur.ready (cur.guard hw (by decide +kernel)) x38
    (by decide +kernel) (by decide +kernel)
  obtain ⟨run,next⟩ := regNext cur (by decide) hw static_39 r
  have op : op64U x38.Rn (projRegs s) = 1#64 := by
    change s.regs.gpr[8] = _
    rw [h.g];simp [RC.Ent.gAt,RC.Ent.stepG]
  have v : addSubImmU true x38 (projRegs s) = (0#64,6#4) := by
    unfold addSubImmU
    rw [op];rfl
  refine ⟨t,run,⟨next,?_,r.out.2.2.2.1.trans h.sp⟩,?_⟩
  · rw [r.out.2.1,v,h.g];rfl
  · rw [r.out.2.2.1.2.1,v];rfl

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
