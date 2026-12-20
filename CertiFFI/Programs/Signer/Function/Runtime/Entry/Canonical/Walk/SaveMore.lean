/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Save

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

open KitMem KitStore Forms.LoadStore
variable {C : Context} {e : Main.Ent} {s : State}

theorem storeGuard {i n : Nat} {a : VA} (cur : C.At i s)
    (hw : Continues (word i)) (nr : CardNoRetry.NonRaiserWord (word i) = true)
    (rn : BitVec 5) (sp : rn.toNat = 31 → s.regs.SP_EL0.toNat % 16 = 0)
    (sz : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (w : Writable s a n) : WriteGuard s (word i) rn a n :=
  ⟨nr,(cur.guard hw nr).av,cur.bt,cur.small,cur.sep,w.alias,
    fun h => spAligned _ (sp h),w.wr,w.align,sz,w.low⟩

theorem save16 (h : Saving C e 14 s) (safe : SafeText C e.foot)
    (al : (e.sp - 64#64).toNat % 16 = 0) (w : Writable s (e.sp - 48#64) 8) :
    ∃ t, C.Run e.foot 1 s t ∧ Saving C e 15 t := by
  have cur : C.At 16 s := h.cur
  have hw : Continues (word 16) := ⟨hav_16,by decide⟩
  have addr : storeVAB x16.Rn (StrImmU.offset x16) s.regs = e.sp - 48#64 := by
    change s.regs.SP_EL0 + 16#64 = _
    rw [h.sp]
    change e.sp - 64#64 + 16#64 = _
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]
    rfl
  have guard : WriteGuard s (word 16) x16.Rn (storeVAB x16.Rn (StrImmU.offset x16) s.regs) 8 := by
    rw [addr]
    exact storeGuard cur hw (by decide +kernel) _ (fun _ => by rw [h.sp]; exact al) (by decide) w
  obtain ⟨t,_,_,r⟩ := strU cur.ready x16 (by decide +kernel) enc_16 guard
  have fr : Outside s t (e.sp - 48#64) 8 := by rw [← addr]; exact r.frame
  obtain ⟨run,next⟩ := writeStep cur (by decide) hw static_17 r.cycle
    r.kept.2 r.kept.1.2.2.2.2.2.2 r.pc safe
    (fun q mem => ⟨(e.sp - 48#64,8),by simp [Main.Ent.stores],mem⟩) fr
  refine ⟨t,run,next,r.gpr.trans h.g,r.kept.1.1.trans h.sp,?_⟩
  have bytes := r.bytes
  rw [addr] at bytes
  change ∀ j < 8, el0ReadByte? t (e.sp - 48#64 + BitVec.ofNat 64 j) =
    some ((s.regs.gpr[23]).extractLsb' (8*j) 8) at bytes
  rw [h.g,e.g14_23] at bytes
  exact fr.view (v := e.g0[23]) h.view w.low bytes

theorem save17 (h : Saving C e 15 s) (safe : SafeText C e.foot)
    (al : (e.sp - 64#64).toNat % 16 = 0) (w : Writable s (e.sp - 32#64) 16) :
    ∃ t, C.Run e.foot 1 s t ∧ Saving C e 16 t := by
  have cur : C.At 17 s := h.cur
  have hw : Continues (word 17) := ⟨hav_17,by decide⟩
  have addr : pairVa x17 s = e.sp - 32#64 := by
    change s.regs.SP_EL0 + 32#64 = _
    rw [h.sp]
    change e.sp - 64#64 + 32#64 = _
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]
    rfl
  have guard : WriteGuard s (word 17) x17.Rn (pairVa x17 s) 16 := by
    rw [addr]
    exact storeGuard cur hw (by decide +kernel) _ (fun _ => by rw [h.sp]; exact al) (by decide) w
  obtain ⟨t,_,_,r⟩ := stpOff cur.ready x17 (by decide +kernel) enc_17 (by decide) (by decide) guard
  have fr : Outside s t (e.sp - 32#64) 16 := by rw [← addr]; exact r.frame
  obtain ⟨run,next⟩ := writeStep cur (by decide) hw static_18 r.cycle
    r.extra r.vec r.pc safe
    (fun q mem => ⟨(e.sp - 32#64,16),by simp [Main.Ent.stores],mem⟩) fr
  refine ⟨t,run,next,r.gpr.trans h.g,r.sp.trans h.sp,?_⟩
  have bytes := r.bytes
  rw [addr] at bytes
  change ∀ j < 16, el0ReadByte? t (e.sp - 32#64 + BitVec.ofNat 64 j) =
    some ((s.regs.gpr[21] ++ s.regs.gpr[22]).extractLsb' (8*j) 8) at bytes
  rw [h.g,e.g15_21,e.g15_22] at bytes
  exact fr.view (v := e.g0[21] ++ e.g0[22]) h.view w.low bytes

theorem save18 (h : Saving C e 16 s) (safe : SafeText C e.foot)
    (al : (e.sp - 64#64).toNat % 16 = 0) (w : Writable s (e.sp - 16#64) 16) :
    ∃ t, C.Run e.foot 1 s t ∧ Saving C e 17 t := by
  have cur : C.At 18 s := h.cur
  have hw : Continues (word 18) := ⟨hav_18,by decide⟩
  have addr : pairVa x18 s = e.sp - 16#64 := by
    change s.regs.SP_EL0 + 48#64 = _
    rw [h.sp]
    change e.sp - 64#64 + 48#64 = _
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]
    rfl
  have guard : WriteGuard s (word 18) x18.Rn (pairVa x18 s) 16 := by
    rw [addr]
    exact storeGuard cur hw (by decide +kernel) _ (fun _ => by rw [h.sp]; exact al) (by decide) w
  obtain ⟨t,_,_,r⟩ := stpOff cur.ready x18 (by decide +kernel) enc_18 (by decide) (by decide) guard
  have fr : Outside s t (e.sp - 16#64) 16 := by rw [← addr]; exact r.frame
  obtain ⟨run,next⟩ := writeStep cur (by decide) hw static_19 r.cycle
    r.extra r.vec r.pc safe
    (fun q mem => ⟨(e.sp - 16#64,16),by simp [Main.Ent.stores],mem⟩) fr
  refine ⟨t,run,next,r.gpr.trans h.g,r.sp.trans h.sp,?_⟩
  have bytes := r.bytes
  rw [addr] at bytes
  change ∀ j < 16, el0ReadByte? t (e.sp - 16#64 + BitVec.ofNat 64 j) =
    some ((s.regs.gpr[19] ++ s.regs.gpr[20]).extractLsb' (8*j) 8) at bytes
  rw [h.g,e.g16_19,e.g16_20] at bytes
  exact fr.view (v := e.g0[19] ++ e.g0[20]) h.view w.low bytes

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
