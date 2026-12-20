/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Block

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
set_option maxHeartbeats 440000
set_option maxRecDepth 1500
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open KitMem
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open Forms.LoadStore
variable {C : Context} {d : SegB.Ent} {s t : State} {i : Nat}

theorem BlockSpace.header (h : BlockSpace d s) : Writable s d.blk 8 := by
  have span : ∀ j < 8, InFootX d.blk 40 (d.blk + BitVec.ofNat 64 j) :=
    fun j hj => ⟨j,by omega,rfl⟩
  exact ⟨aliasOfBytes (fun j hj => h.alias _ (span j hj)),fun j hj => h.wr _ (span j hj),
    by simpa only [Mem.Store.isAligned,beq_iff_eq] using h.al,by have := h.low;omega⟩

theorem store32 (h : Building C d 6 s) (safe : SafeText C d.foot) (space : BlockSpace d s) :
    ∃ t, C.Run d.foot 1 s t ∧ Building C d 7 t := by
  have cur : C.At 32 s := h.cur
  have hw : Continues (word 32) := ⟨hav_32,by decide⟩
  have addr : pairVa x32 s = d.blk := by
    change s.regs.gpr[0] + 0#64 = _
    rw [BitVec.add_zero,h.g,d.g6_0]
  have guard : WriteGuard s (word 32) x32.Rn (pairVa x32 s) 8 := by
    rw [addr]
    exact storeGuard cur hw (by decide +kernel) _ (fun bad => (by decide : x32.Rn.toNat ≠ 31) bad |>.elim) (by decide) space.header
  obtain ⟨t,_,_,r⟩ := stpOffW cur.ready x32 (by decide +kernel) enc_32
    (by decide) (by decide) guard
  have fr : Outside s t d.blk 8 := by rw [← addr]; exact r.frame
  obtain ⟨run,next⟩ := writeStep cur (by decide) hw static_33 r.cycle r.extra r.vec r.pc safe
    (fun q v => ⟨(_,8),by simp [SegB.Ent.stores],v⟩) fr
  refine ⟨t,run,next,by rw [r.gpr,h.g]; simp only [SegB.Ent.gAt,SegB.Ent.stepG],r.sp.trans h.sp,?_⟩
  have bytes := r.bytes
  rw [addr] at bytes
  change ∀ j < 8, el0ReadByte? t (d.blk + BitVec.ofNat 64 j) =
    some (((s.regs.gpr[9].setWidth 32) ++ (s.regs.gpr[8].setWidth 32)).extractLsb' (8*j) 8) at bytes
  rw [h.g,d.g6_9,d.g6_8,BitVec.setWidth_setWidth_of_le d.h (by decide : 32 ≤ 64)] at bytes
  have post := fr.view (v := d.hdr) h.view space.header.low bytes
  simp only [SegB.Ent.viewAt,SegB.Ent.stepV] at post ⊢
  exact post

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
