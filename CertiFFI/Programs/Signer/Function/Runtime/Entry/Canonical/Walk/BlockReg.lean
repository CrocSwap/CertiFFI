/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Block
public import CertiFFI.Card.Rules.Release.Export.KitL1Adrp
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Immediate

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

open KitMem
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open Forms.LoadStore
variable {C : Context} {d : SegB.Ent} {s t : State} {i : Nat}

open KitL1 IsaWitness.Std.UserView
theorem Building.reg {rd : Nat} {v : VA} {f : BitVec 4} (h : Building C d i s)
    (hi : 26 + i + 1 < 57) (hw : Continues (word (26 + i)))
    (st : LineCert.WordStatic (word (26 + i + 1))) (r : RegPost s t (word (26 + i)) rd v f)
    (g : (d.gAt i).setIfInBounds rd v = d.gAt (i+1)) (mem : d.viewAt i = d.viewAt (i+1)) :
    ∃ u, C.Read 1 s u ∧ Building C d (i+1) u := by
  obtain ⟨run,next⟩ := regNext h.cur hi hw st r
  exact ⟨t,run,next,by rw [r.out.2.1,h.g,g],r.out.2.2.2.1.trans h.sp,
    by rw [← mem]; exact h.view.read run⟩

theorem page27 (h : Building C d 1 s) (al : d.b.toNat % 4096 = 0)
    (base : C.base = d.b + isCanonicalOff) :
    ∃ t, C.Read 1 s t ∧ Building C d 2 t := by
  have cur : C.At 27 s := h.cur
  have hw : Continues (word 27) := ⟨hav_27,by decide⟩
  obtain ⟨t,_,_,r⟩ := adrp cur.ready (cur.guard hw (by decide +kernel)) x27
    (by decide +kernel) enc_27
  have pc : (projRegs s).pc = d.b + (isCanonicalOff + 108#64) := by
    simp only [projRegs,cur.ready.el,beq_self_eq_true,ite_true,cur.ready.atPC,Context.pc,
      base,BitVec.add_assoc]
  refine h.reg (by decide) hw static_28 r ?_ rfl
  rw [adrpU_page _ _ _ _ pc al]
  rfl

theorem one30 (h : Building C d 4 s) :
    ∃ t, C.Read 1 s t ∧ Building C d 5 t := by
  have cur : C.At 30 s := h.cur
  have hw : Continues (word 30) := ⟨hav_30,by decide⟩
  obtain ⟨t,_,_,r⟩ := movz cur.ready (cur.guard hw (by decide +kernel)) x30
    (by decide +kernel) enc_30 (by decide)
  refine h.reg (by decide) hw static_31 r ?_ (by simp only [SegB.Ent.viewAt,SegB.Ent.stepV])
  have val (g : Vector VA 31) : moveWideG .MoveWideOp_Z x30 g = 1#64 := by
    have eq : moveWideG .MoveWideOp_Z x30 g =
        moveWideG .MoveWideOp_Z x30 (Vector.replicate 31 0) := rfl
    rw [eq]
    decide +kernel
  rw [val]
  simp only [SegB.Ent.gAt,SegB.Ent.stepG]
  rfl

theorem save31 (h : Building C d 5 s) :
    ∃ t, C.Read 1 s t ∧ Building C d 6 t := by
  have cur : C.At 31 s := h.cur
  have hw : Continues (word 31) := ⟨hav_31,by decide⟩
  obtain ⟨t,_,_,r⟩ := orr cur.ready (cur.guard hw (by decide +kernel)) x31
    (by decide +kernel) enc_31 (by decide)
  refine h.reg (by decide) hw static_32 r ?_ (by simp only [SegB.Ent.viewAt,SegB.Ent.stepV])
  rw [orrValue,gprVec_projRegs,h.g]
  change (d.gAt 5).setIfInBounds 19 (0#64 ||| ((d.gAt 5)[0] <<< 0)) = _
  rw [d.g5_0,BitVec.shiftLeft_zero,BitVec.zero_or]
  simp only [SegB.Ent.gAt,SegB.Ent.stepG,SegB.Ent.blk]

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
