/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.ReadSite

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

open IsaWitness.Forms.Impl.LdstKit (dbytes)
theorem load28 (h : Building C d 2 s) (site : ReadSite s (d.blk + 4#64) 2 d.h) :
    ∃ t, C.Read 1 s t ∧ Building C d 3 t := by
  have cur : C.At 28 s := h.cur
  have hw : Continues (word 28) := ⟨hav_28,by decide⟩
  have addr : KitLdpPost.baseVal x28.Rn s.regs + LdrhImmU.offset x28 = d.blk + 4#64 := by
    change s.regs.gpr[0] + 4#64 = _
    rw [h.g,d.g2_0]
  obtain ⟨t,_,_,r⟩ := ldrh cur.ready x28 (by decide +kernel) enc_28 (by decide) d.h
    (ReadSite.guard (sz := LdrhImmU.dsz x28) site cur hw (by decide +kernel)
      (fun bad => ((by decide : x28.Rn.toNat ≠ 31) bad).elim) (by decide) addr)
  obtain ⟨run,next⟩ := loaded cur (by decide) hw static_29 r
  refine ⟨t,run,next,?_,r.kept.1.1.trans h.sp,?_⟩
  · rw [r.gpr,h.g]
    simp only [SegB.Ent.gAt,SegB.Ent.stepG]
    rfl
  · have v := h.view.read run
    simp only [SegB.Ent.viewAt,SegB.Ent.stepV] at v ⊢
    exact v

theorem load29 (h : Building C d 3 s) (site : ReadSite s (d.gotA) 8 d.got) :
    ∃ t, C.Read 1 s t ∧ Building C d 4 t := by
  have cur : C.At 29 s := h.cur
  have hw : Continues (word 29) := ⟨hav_29,by decide⟩
  have addr : KitLdpPost.baseVal x29.Rn s.regs + LdrImmU.offset x29 = d.gotA := by
    change s.regs.gpr[10] + 3728#64 = _
    rw [h.g,d.g3_10,SegB.Ent.pg,BitVec.add_assoc];rfl
  obtain ⟨t,_,_,r⟩ := ldr cur.ready x29 (by decide +kernel) enc_29 (by decide) d.got
    (ReadSite.guard (sz := LdrImmU.dsz x29) site cur hw (by decide +kernel)
      (fun bad => ((by decide : x29.Rn.toNat ≠ 31) bad).elim) (by decide) addr)
  obtain ⟨run,next⟩ := loaded cur (by decide) hw static_30 r
  refine ⟨t,run,next,?_,r.kept.1.1.trans h.sp,?_⟩
  · rw [r.gpr,h.g]
    simp only [SegB.Ent.gAt,SegB.Ent.stepG]
    rfl
  · have v := h.view.read run
    simp only [SegB.Ent.viewAt,SegB.Ent.stepV] at v ⊢
    exact v

theorem load33 (h : Building C d 7 s) (site : ReadSite s (d.got) 8 d.nv) :
    ∃ t, C.Read 1 s t ∧ Building C d 8 t := by
  have cur : C.At 33 s := h.cur
  have hw : Continues (word 33) := ⟨hav_33,by decide⟩
  have addr : KitLdpPost.baseVal x33.Rn s.regs + LdrImmU.offset x33 = d.got := by
    change s.regs.gpr[10] + 0#64 = _
    rw [h.g,d.g7_10,BitVec.add_zero]
  obtain ⟨t,_,_,r⟩ := ldr cur.ready x33 (by decide +kernel) enc_33 (by decide) d.nv
    (ReadSite.guard (sz := LdrImmU.dsz x33) site cur hw (by decide +kernel)
      (fun bad => ((by decide : x33.Rn.toNat ≠ 31) bad).elim) (by decide) addr)
  obtain ⟨run,next⟩ := loaded cur (by decide) hw static_34 r
  refine ⟨t,run,next,?_,r.kept.1.1.trans h.sp,?_⟩
  · rw [r.gpr,h.g]
    simp only [SegB.Ent.gAt,SegB.Ent.stepG]
    rfl
  · have v := h.view.read run
    simp only [SegB.Ent.viewAt,SegB.Ent.stepV] at v ⊢
    exact v

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
