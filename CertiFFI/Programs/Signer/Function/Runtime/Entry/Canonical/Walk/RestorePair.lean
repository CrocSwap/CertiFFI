/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.TailSet
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Avoid10
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Avoid11
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Static10
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.PairOff
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.LdpPost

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

open KitMem
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
theorem ReadSite.afterRead {a : VA} {n m : Nat} {v : BitVec (n*8)}
    (site : ReadSite s a n v) (run : C.Read m s t) : ReadSite t a n v := by
  refine ⟨?_,?_,site.low,site.al⟩
  · intro j hj
    have bound : j < n := by omega
    rw [show userMem t _ = userMem s _ from run.frame _ (lowBit (lowAdd site.low j bound))
      (fun ⟨_,bad,_⟩ => bad)]
    exact site.bytes j hj
  · intro j hj
    exact run.walk (fun u => NormalLeaf u _)
      (fun h hop => SvebLeafFlags.normalLeaf_of_taken hop.1 hop.2 h) (site.normal j hj)

theorem ReadSite.pair {a lo hi : VA} (site : ReadSite s a 16 (SvebM1b.pair16 lo hi)) (cur : C.At i s) :
    LineCert.LdpView a lo hi (seeReset s) := by
  refine ⟨cur.sep,?_,site.normal,site.low⟩
  intro j hj
  rw [el0ReadByte_seeReset]
  exact site.bytes j hj

theorem restore48 (h : Leaving C q 3 s) (al : q.sp.toNat % 16 = 0)
    (site : ReadSite s (q.sp + 48#64) 16 (SvebM1b.pair16 q.saved[20] q.saved[19])) :
    ∃ t, C.Read 1 s t ∧ Leaving C q 4 t := by
  have cur : C.At 48 s := h.cur
  have hw : Continues (word 48) := ⟨hav_48,by decide⟩
  have sp : s.regs.SP_EL0 = q.sp := h.sp
  have guard : PairGuard s (word 48) x48 q.saved[20] q.saved[19] :=
    ⟨by decide +kernel,by decide +kernel,rfl,by decide,by decide,by decide,by decide +kernel,
      (cur.guard hw (by decide +kernel)).av,cur.bt,fun _ => spAligned _ (by rwa [sp]),by
      change LineCert.LdpView (s.regs.SP_EL0 + 48#64) _ _ _
      rw [sp];exact site.pair cur⟩
  obtain ⟨t,_,_,r⟩ := pairOff cur.ready guard
  obtain ⟨run,next⟩ := Context.readStep cur (by decide) (by decide : 49 < 57)
    hw static_49 r.cycle r.extra r.vec (by rw [r.pc,cur.ready.atPC,C.next]) r.frame
  exact ⟨t,run,next,by rw [r.gpr,h.g];rfl,by rw [r.sp,sp];rfl⟩

theorem restore50 (h : Leaving C q 5 s) (al : q.sp.toNat % 16 = 0)
    (site : ReadSite s (q.sp + 32#64) 16 (SvebM1b.pair16 q.saved[22] q.saved[21])) :
    ∃ t, C.Read 1 s t ∧ Leaving C q 6 t := by
  have cur : C.At 50 s := h.cur
  have hw : Continues (word 50) := ⟨hav_50,by decide⟩
  have sp : s.regs.SP_EL0 = q.sp := h.sp
  have guard : PairGuard s (word 50) x50 q.saved[22] q.saved[21] :=
    ⟨by decide +kernel,by decide +kernel,rfl,by decide,by decide,by decide,by decide +kernel,
      (cur.guard hw (by decide +kernel)).av,cur.bt,fun _ => spAligned _ (by rwa [sp]),by
      change LineCert.LdpView (s.regs.SP_EL0 + 32#64) _ _ _
      rw [sp];exact site.pair cur⟩
  obtain ⟨t,_,_,r⟩ := pairOff cur.ready guard
  obtain ⟨run,next⟩ := Context.readStep cur (by decide) (by decide : 51 < 57)
    hw static_51 r.cycle r.extra r.vec (by rw [r.pc,cur.ready.atPC,C.next]) r.frame
  exact ⟨t,run,next,by rw [r.gpr,h.g];rfl,by rw [r.sp,sp];rfl⟩

theorem restore51 (h : Leaving C q 6 s) (al : q.sp.toNat % 16 = 0)
    (site : ReadSite s q.sp 16 (SvebM1b.pair16 q.saved[29] q.saved[30])) :
    ∃ t, C.Read 1 s t ∧ Leaving C q 7 t := by
  have cur : C.At 51 s := h.cur
  have hw : Continues (word 51) := ⟨hav_51,by decide⟩
  have sp : s.regs.SP_EL0 = q.sp := h.sp
  have guard : LdpPostGuard s (word 51) x51 q.saved[29] q.saved[30] :=
    ⟨by decide +kernel,by decide +kernel,rfl,by decide,by decide,rfl,by decide,by decide,by decide +kernel,
      (cur.guard hw (by decide +kernel)).av,cur.bt,cur.small,spAligned _ (by rwa [sp]),by
      rw [sp];exact site.pair cur⟩
  obtain ⟨t,_,_,r⟩ := ldpPost cur.ready guard
  obtain ⟨run,next⟩ := Context.readStep cur (by decide) (by decide : 52 < 57)
    hw static_52 r.cycle r.extra r.vec (by rw [r.pc,cur.ready.atPC,C.next]) r.frame
  exact ⟨t,run,next,by rw [r.gpr,h.g];rfl,by rw [r.sp,sp];rfl⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
