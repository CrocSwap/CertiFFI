/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Stack
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Immediate
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Avoid4
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Static5
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Alu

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
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push (movX29_val)
variable {C : Context} {s t : State} {i d : Nat} {v : VA} {f : BitVec 4} {e : Main.Ent}

theorem regNext (cur : C.At i s) (hi : i+1 < 57) (hw : Continues (word i))
    (st : LineCert.WordStatic (word (i+1))) (r : RegPost s t (word i) d v f) :
    C.Read 1 s t ∧ C.At (i+1) t :=
  Context.readStep cur (by omega) hi hw st r.cycle r.extra r.vec
    (by rw [r.out.1,cur.ready.atPC,C.next]) (fun q _ => r.frame q)

theorem Saving.reg (h : Saving C e i s) (hi : i+3 < 57) (hw : Continues (word (i+2)))
    (st : LineCert.WordStatic (word (i+3))) (r : RegPost s t (word (i+2)) d v f)
    (g : (e.gAt i).setIfInBounds d v = e.gAt (i+1)) (sp : e.spAt i = e.spAt (i+1))
    (mem : e.viewAt i = e.viewAt (i+1)) :
    ∃ u, C.Read 1 s u ∧ Saving C e (i+1) u := by
  obtain ⟨run,next⟩ := regNext h.cur hi hw st r
  exact ⟨t,run,next,by rw [r.out.2.1,h.g,g],r.out.2.2.2.1.trans (h.sp.trans sp),
    by rw [← mem]; exact h.view.read run⟩

set_option maxHeartbeats 250000 in
theorem fp19 (h : Saving C e 17 s) :
    ∃ t, C.Read 1 s t ∧ Saving C e 18 t := by
  have cur : C.At 19 s := h.cur
  have hw : Continues (word 19) := ⟨hav_19,by decide⟩
  obtain ⟨t,_,_,r⟩ := addGpr cur.ready (cur.guard hw (by decide +kernel)) x19
    (by decide) (by decide +kernel) enc_19
  refine h.reg (by decide) hw static_20 r ?_ rfl rfl
  have val : (addSubImmU false x19 (projRegs s)).1 = (projRegs s).sp := movX29_val _
  rw [val]
  change (e.gAt 17).setIfInBounds 29 s.regs.SP_EL0 = _
  rw [h.sp]
  rfl

set_option maxHeartbeats 250000 in
theorem request20 (h : Saving C e 18 s) :
    ∃ t, C.Read 1 s t ∧ Saving C e 19 t := by
  have cur : C.At 20 s := h.cur
  have hw : Continues (word 20) := ⟨hav_20,by decide⟩
  obtain ⟨t,_,_,r⟩ := movz cur.ready (cur.guard hw (by decide +kernel)) x20
    (by decide +kernel) enc_20 (by decide)
  refine h.reg (by decide) hw static_21 r ?_ rfl rfl
  have val (g : Vector VA 31) : moveWideG .MoveWideOp_Z x20 g = 40#64 := by
    have eq : moveWideG .MoveWideOp_Z x20 g =
        moveWideG .MoveWideOp_Z x20 (Vector.replicate 31 0) := rfl
    rw [eq]
    decide +kernel
  rw [val]
  rfl

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
