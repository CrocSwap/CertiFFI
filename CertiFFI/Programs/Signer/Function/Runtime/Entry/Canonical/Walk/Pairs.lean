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
set_option maxHeartbeats 200000
set_option maxRecDepth 1500
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open KitMem
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open Forms.LoadStore
variable {C : Context} {d : SegB.Ent} {s t : State} {i : Nat}
theorem store26 (h : Building C d 0 s) (safe : SafeText C d.foot) (space : BlockSpace d s) :
    ∃ t, C.Run d.foot 1 s t ∧ Building C d 1 t := by
  have cur : C.At 26 s := h.cur
  have hw : Continues (word 26) := ⟨hav_26,by decide⟩
  have addr : pairVa x26 s = d.blk + 8#64 := by
    change s.regs.gpr[0] + 8#64 = _
    rw [h.g,d.g0_0]
  have guard : WriteHalfGuard s (word 26) x26.Rn (pairVa x26 s) 16 := by
    rw [addr]
    exact space.guard (j := 8) cur hw (by decide +kernel) (by decide) (by decide)
  obtain ⟨t,_,_,r⟩ := stpOffHalf cur.ready x26 (by decide +kernel) enc_26
    (by decide) (by decide) guard
  have fr : Outside s t (d.blk + 8#64) 16 := by rw [← addr]; exact r.frame
  obtain ⟨run,next⟩ := writeStep cur (by decide) hw static_27 r.cycle r.extra r.vec r.pc safe
    (fun q v => ⟨(_,16),by simp [SegB.Ent.stores],v⟩) fr
  refine ⟨t,run,next,by rw [r.gpr,h.g]; simp only [SegB.Ent.gAt, SegB.Ent.stepG],r.sp.trans h.sp,?_⟩
  have bytes := r.bytes
  rw [addr] at bytes
  change ∀ j < 16, el0ReadByte? t (d.blk + 8#64 + BitVec.ofNat 64 j) =
    some ((s.regs.gpr[21] ++ s.regs.gpr[20]).extractLsb' (8*j) 8) at bytes
  rw [h.g] at bytes
  have low : (d.blk + 8#64).toNat + 16 ≤ 2^55 := by
    have := space.low
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  have post := fr.view (v := d.g0[21] ++ d.g0[20]) h.view low bytes
  simp only [SegB.Ent.viewAt,SegB.Ent.stepV] at post ⊢
  exact post

theorem store34 (h : Building C d 8 s) (safe : SafeText C d.foot) (space : BlockSpace d s) :
    ∃ t, C.Run d.foot 1 s t ∧ Building C d 9 t := by
  have cur : C.At 34 s := h.cur
  have hw : Continues (word 34) := ⟨hav_34,by decide⟩
  have addr : pairVa x34 s = d.blk + 24#64 := by
    change s.regs.gpr[0] + 24#64 = _
    rw [h.g,d.g8_0]
  have guard : WriteHalfGuard s (word 34) x34.Rn (pairVa x34 s) 16 := by
    rw [addr]
    exact space.guard (j := 24) cur hw (by decide +kernel) (by decide) (by decide)
  obtain ⟨t,_,_,r⟩ := stpOffHalf cur.ready x34 (by decide +kernel) enc_34
    (by decide) (by decide) guard
  have fr : Outside s t (d.blk + 24#64) 16 := by rw [← addr]; exact r.frame
  obtain ⟨run,next⟩ := writeStep cur (by decide) hw static_35 r.cycle r.extra r.vec r.pc safe
    (fun q v => ⟨(_,16),by simp [SegB.Ent.stores],v⟩) fr
  refine ⟨t,run,next,by rw [r.gpr,h.g]; simp only [SegB.Ent.gAt, SegB.Ent.stepG],r.sp.trans h.sp,?_⟩
  have bytes := r.bytes
  rw [addr] at bytes
  change ∀ j < 16, el0ReadByte? t (d.blk + 24#64 + BitVec.ofNat 64 j) =
    some ((s.regs.gpr[23] ++ s.regs.gpr[22]).extractLsb' (8*j) 8) at bytes
  rw [h.g,d.g8_23,d.g8_22] at bytes
  have low : (d.blk + 24#64).toNat + 16 ≤ 2^55 := by
    have := space.low
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  have post := fr.view (v := d.g0[23] ++ d.g0[22]) h.view low bytes
  simp only [SegB.Ent.viewAt,SegB.Ent.stepV] at post ⊢
  exact post

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
