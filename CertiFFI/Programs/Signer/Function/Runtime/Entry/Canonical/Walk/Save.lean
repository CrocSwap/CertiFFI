/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Avoid3
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Static3
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Static4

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

theorem spAligned (x : BitVec 64) (h : x.toNat % 16 = 0) :
    (x != ArmFull.Functions.Align_bits x 16) = false := by
  have eq : ArmFull.Functions.Align_bits x 16 = x := by
    apply BitVec.eq_of_toNat_eq
    rw [IsaWitness.Std.Mem.Store.alignBits16_toNat]
    omega
  simp [eq]

open KitMem

/-- The main trace is indexed by executed steps. After the taken branch
it skips words 13 and 14. -/
structure Saving (C : Context) (e : Main.Ent) (i : Nat) (s : State) : Prop where
  cur : C.At (i + 2) s
  g : s.regs.gpr = e.gAt i
  sp : s.regs.SP_EL0 = e.spAt i
  view : View s (e.viewAt i)

variable {C : Context} {e : Main.Ent} {s : State}

theorem save15 (h : Saving C e 13 s) (safe : SafeText C e.foot)
    (al : e.sp.toNat % 16 = 0) (w : Writable s (e.sp - 64#64) 16) :
    ∃ t, C.Run e.foot 1 s t ∧ Saving C e 14 t := by
  have cur : C.At 15 s := h.cur
  have hw : Continues (word 15) := ⟨hav_15,by decide⟩
  have addr : pairAddr s x15 = e.sp - 64#64 := by
    change s.regs.SP_EL0 + (-64#64) = _
    rw [h.sp,BitVec.sub_eq_add_neg]
    rfl
  have guard : StpPreGuard s (word 15) x15 :=
    ⟨by decide +kernel,enc_15,by decide,by decide,rfl,by decide +kernel,
     (cur.guard hw (by decide +kernel)).av,cur.bt,cur.small,cur.sep,
     by rw [addr]; exact w.alias, spAligned _ (by rw [h.sp]; exact al),
     by rw [addr]; exact w.wr, by rw [addr]; exact w.align, by rw [addr]; exact w.low⟩
  obtain ⟨t,_,_,r⟩ := stpPre cur.ready guard
  have fr : Outside s t (e.sp - 64#64) 16 := by rw [← addr]; exact r.frame
  obtain ⟨run,next⟩ := writeStep cur (by decide) hw static_16 r.cycle r.extra r.vec r.pc safe
    (fun q mem => ⟨(_,16),List.mem_cons_self,mem⟩) fr
  refine ⟨t,run,next,r.gpr.trans h.g,r.sp.trans addr,?_⟩
  have bytes := r.bytes
  rw [addr] at bytes
  change ∀ j < 16, el0ReadByte? t (e.sp - 64#64 + BitVec.ofNat 64 j) =
    some ((s.regs.gpr[30] ++ s.regs.gpr[29]).extractLsb' (8*j) 8) at bytes
  rw [h.g,e.g13_30,e.g13_29] at bytes
  exact fr.view (v := e.g0[30] ++ e.g0[29]) h.view w.low bytes

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
