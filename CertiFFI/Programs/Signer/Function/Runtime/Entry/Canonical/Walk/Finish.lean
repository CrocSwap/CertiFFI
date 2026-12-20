/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.High
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Result
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Frame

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

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open KitMem
variable {r : LaunchRecord} {a : IscRt} {e : IscE Scalar} {s t : State}

open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Programs.Signer.Spec.Secp256k1.Words (scalarModulus)
open CertiFFI.Card.OS.Standard (abiView)
open IsaWitness.Std.UserView.Abi (read64 addr)
variable {k : LinuxK} {xi : XI r e k s} {z u : State}
variable {y f : State}

variable {v : State}

theorem Freed.finish (h : Freed xi a u t z y f v) (w : Warm a r e s)
    (pass : passes (args e.a r.base s) = true) :
    progress r.main 140 e.ret (iscWrites r e a) (fun b =>
      b.regs.gpr[0].setWidth 8 = iscRes e.a ∧
      CertiFFI.Card.CardFrame r.os.space (iscFv r e.pa e.sp0) (fun _ => False) iscDepth
        k (userSide s) k (userSide b)) k s := by
  have start : Leaving (caller xi) (tailArgs r e s v) 0 v := ⟨h.cur,rfl,h.stack⟩
  obtain ⟨b,last,_,back,regs,sp⟩ := leave start (h.restores w) (by rw [h.saved];apply decisionBit)
    xi.entry.1.x30 xi.entry.1.retLow
  have front := h.cmp.stores.append (widenRead (h.cmp.call.append h.rc))
  have suffix := (front.append (widen h.call (fun _ => freeStores h.entry.obj))).append (widenRead last)
  have run := (h.cmp.alloc.run w).append suffix
  refine h.cmp.alloc.finish suffix (by decide) back ⟨by rw [regs];exact h.result pass,
    frameOfRun w run (preserved xi.env.level back.1 ?_ ?_ run.extra)⟩
  · rw [regs];exact h.tailRegs
  · rw [sp]
    change e.sp0 - 64#64 + 64#64 = s.regs.SP_EL0
    rw [BitVec.sub_add_cancel]
    exact xi.entry.2.symm

theorem complete (alloc : Callees.AllocProgress) (free : Callees.FreeObjProgress) :
    IscProgress := by
  intro r e k s xi a w
  cases pass : passes (args e.a r.base s) with
  | false =>
    obtain ⟨xs,ks,os,b,path,len,out⟩ := fast (r := r) (k := k) (s := s) (e := e)
      xi.entry xi.system.1.1 (iscBodyImage xi.image) xi.env.pending xi.quiet.ls64 pass (iscWrites r e a)
    exact ⟨xs,ks,os,b,path,by omega,out⟩
  | true =>
    obtain ⟨u,t,z,y,h⟩ := throughCompare xi w alloc pass
    obtain ⟨f,rc,_,call⟩ := toFree h w
    obtain ⟨v,run,cur,post,_⟩ := returnFree h w rc call free
    exact Freed.finish ⟨h,rc,call,run,cur,post⟩ w pass

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
