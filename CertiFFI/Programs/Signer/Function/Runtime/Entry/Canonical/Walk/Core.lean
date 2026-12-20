/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Scope
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Mem
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.OrrValue
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Avoid0
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Avoid1
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Avoid2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Static0
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Static1
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Static2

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
set_option maxHeartbeats 240000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open Forms.LoadStore Forms.LogicalShift
variable {C : Context} {i : Nat} {s : State} {e : Ent}

/-- Common prefix of both branches. -/
structure Front (C : Context) (e : Ent) (i : Nat) (s : State) : Prop where
  cur : C.At i s
  g : s.regs.gpr = e.gAt i
  sp : s.regs.SP_EL0 = e.sp

theorem Front.pair (h : Front C e i s) (x : LdpOffset.Fields)
    (hi : i+1 < 57) (hw : Continues (word i)) (st : LineCert.WordStatic (word (i+1)))
    (cf : classifyForm (word i) = some LdpOffset.form)
    (enc : LdpOffset.encode x = word i) (sf : x.sf = 1#1)
    (ov : LdpOffset.ovLDP x = false) (rt : x.Rt.toNat ≠ 31) (rt2 : x.Rt2.toNat ≠ 31)
    (nr : CardNoRetry.NonRaiserWord (word i) = true) (rn : x.Rn.toNat ≠ 31)
    {a lo high : VA} (addr : KitLdpPost.baseVal x.Rn s.regs + LdpOffset.offset x = a)
    (view : LineCert.LdpView a lo high (seeReset s))
    (g : ((e.gAt i).setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat high = e.gAt (i+1)) :
    ∃ t, C.Read 1 s t ∧ Front C e (i+1) t := by
  have guard : PairGuard s (word i) x lo high :=
    ⟨cf,enc,sf,ov,rt,rt2,nr,(h.cur.guard hw nr).av,h.cur.bt,
      fun bad => (rn bad).elim,by rw [addr]; exact view⟩
  obtain ⟨t,_,_,r⟩ := pairOff h.cur.ready guard
  obtain ⟨run,cur⟩ := Context.readStep h.cur (by omega) hi hw st r.cycle r.extra r.vec
    (by rw [r.pc,h.cur.ready.atPC,C.next]) r.frame
  exact ⟨t,run,cur,by rw [r.gpr,h.g,g],r.sp.trans h.sp⟩

theorem Front.orr (h : Front C e i s) (x : Orr.Fields)
    (hi : i+1 < 57) (hw : Continues (word i)) (st : LineCert.WordStatic (word (i+1)))
    (cf : classifyForm (word i) = some Orr.form)
    (enc : Orr.data.encode x = word i) (good : bad (Orr.operands x) = false)
    (nr : CardNoRetry.NonRaiserWord (word i) = true)
    (g : (e.gAt i).setIfInBounds (Orr.operands x).Rd.toNat (orrV x (e.gAt i)) = e.gAt (i+1)) :
    ∃ t, C.Read 1 s t ∧ Front C e (i+1) t := by
  obtain ⟨t,_,_,r⟩ := SealWitness.Path.orr h.cur.ready (h.cur.guard hw nr) x cf enc good
  obtain ⟨run,cur⟩ := Context.readStep h.cur (by omega) hi hw st r.cycle r.extra r.vec
    (by rw [r.out.1,h.cur.ready.atPC,C.next]) (fun q _ => r.frame q)
  refine ⟨t,run,cur,?_,r.out.2.2.2.1.trans h.sp⟩
  rw [r.out.2.1,orrValue,KitL1.gprVec_projRegs,h.g]
  exact g

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
