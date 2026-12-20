/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Guard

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

open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Spec.Secp256k1
variable {C : Context} {s t : State} {e : Ent}

theorem throughBranch (h : Front C e 0 s) (v : Input e s) :
    ∃ t, C.Read 13 s t ∧ Marked C (Front C e) 0 13 s t ∧ t.regs.gpr = e.gAt 13 ∧ t.regs.SP_EL0 = e.sp ∧
      C.At (if passes e then 15 else 13) t := by
  obtain ⟨_,a,m,h11⟩ := prefixRun h v
  obtain ⟨_,b,h12,z⟩ := test11 h11
  obtain ⟨_,c,out⟩ := branch12 h12 z
  exact ⟨_,(a.append b).append c,(m.push b h11).push c h12,out⟩

theorem reject13 (h : Front C e 13 s) :
    ∃ t, C.Read 1 s t ∧ Front C e 14 t := by
  refine h.orr x13 (by decide) ⟨hav_13,by decide⟩ static_14 (by decide +kernel)
    enc_13 (by decide) (by decide +kernel) ?_
  have val (g : Vector VA 31) : orrV x13 g = 0#64 := by
    change Sail.BitVec.zeroExtend (0#32 ||| (0#32 <<< 0)) 64 = _
    decide +kernel
  rw [val]
  rfl

theorem return14 (h : Front C e 14 s) (link : e.g0[30] = C.ret)
    (low : C.ret.toNat < 2^55) :
    ∃ t, C.Read 1 s t ∧ CardReturned C.ret t ∧ t.regs.gpr = e.gAt 15 ∧
      t.regs.SP_EL0 = e.sp := by
  have lr : s.regs.gpr[30] = C.ret := by rw [h.g,e.g14_30,link]
  have guard : RetGuard s (word 14) x14 :=
    ⟨by decide +kernel,enc_14,by decide +kernel,hav_14,h.cur.bt,h.cur.sep,rfl,by rwa [lr]⟩
  obtain ⟨t,_,el,r⟩ := SealWitness.Path.ret h.cur.ready guard
  refine ⟨t,Chunk.one h.cur.ready (C.miss (by decide)) hav_14 r.cycle r.extra r.vec ?_,
    ⟨el,r.pc.trans lr⟩,r.gpr.trans h.g,r.sp.trans h.sp⟩
  intro q _ _
  rw [r.frame,el0ReadByte_seeReset]

theorem preserved (hs : s.regs.PSTATE.EL = 0#2) (ht : t.regs.PSTATE.EL = 0#2)
    (g : ∀ i (hi : i < 31), 19 ≤ i → i ≤ 29 → t.regs.gpr[i] = s.regs.gpr[i])
    (sp : t.regs.SP_EL0 = s.regs.SP_EL0) (extra : SvebM1b.ExtraKept s.regs t.regs) :
    CertiFFI.Card.PreservedV1 (userSide s) (userSide t) := by
  obtain ⟨fc,dit,ssbs,rw,ro⟩ := extra
  refine ⟨fun i h1 h2 => g i.val i.isLt h1 h2,sp,fc,?_,?_,rw,ro⟩
  · show (if (t.regs.PSTATE.EL == 0#2) = true then t.regs.PSTATE.DIT else _) =
      (if (s.regs.PSTATE.EL == 0#2) = true then s.regs.PSTATE.DIT else _)
    rw [ht,hs]
    exact dit
  · show (if (t.regs.PSTATE.EL == 0#2) = true then t.regs.PSTATE.SSBS else _) =
      (if (s.regs.PSTATE.EL == 0#2) = true then s.regs.PSTATE.SSBS else _)
    rw [ht,hs]
    exact ssbs

theorem early (h : Front C e 0 s) (v : Input e s) (link : e.g0[30] = C.ret)
    (low : C.ret.toNat < 2^55) (reject : passes e = false) :
    ∃ t, C.Read 15 s t ∧ Marked C (Front C e) 0 15 s t ∧ CardReturned C.ret t ∧ t.regs.gpr[0] = 0#64 ∧
      CertiFFI.Card.PreservedV1 (userSide s) (userSide t) := by
  obtain ⟨u,a,m,g,sp,cur⟩ := throughBranch h v
  simp only [reject,Bool.false_eq_true,↓reduceIte] at cur
  obtain ⟨_,b,h14⟩ := reject13 (C := C) (e := e) (s := u) ⟨cur,g,sp⟩
  obtain ⟨t,c,ret,gt,spt⟩ := return14 h14 link low
  have run := (a.append b).append c
  refine ⟨t,run,(m.push b ⟨cur,g,sp⟩).push c h14,ret,by rw [gt,e.g15_0],
    preserved h.cur.ready.el ret.1 ?_ (spt.trans h.sp.symm) run.extra⟩
  intro i hi lo _
  rw [gt,h.g,e.g15_hi i lo hi]
  rfl

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
