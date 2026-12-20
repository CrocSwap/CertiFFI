/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.PageCarry
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeObj
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.BindLocalText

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

def freeArgs (r : LaunchRecord) (a : IscRt) (f : State) : FreeObj.Ent :=
  ⟨r.base,f.regs.gpr,f.regs.SP_EL0,40#32,a.l1,a.l2,a.pg,a.tls,a.tls,a.freed,
    a.used + 1#32,userMem f⟩

theorem freeStores (obj : f.regs.gpr[0] = a.blk) {q : VA} (hit : (freeArgs r a f).foot q) :
    reserve a e q := by
  obtain ⟨x,hx,h⟩ := hit
  have pg : (a.pg + 8#64,24) ∈ a.stores e.sp0 := by simp [IscRt.stores]
  have mem : (a.blk,40) ∈ a.stores e.sp0 := by simp [IscRt.stores]
  simp only [FreeObj.Ent.stores,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact Hit.inside h pg 16 (by simp) (by rw [BitVec.add_assoc];rfl)
  · exact Hit.inside h mem 0 (by simp) (by simp [FreeObj.Ent.a,freeArgs,obj])
  · exact Hit.inside h pg 8 (by simp) (by rw [BitVec.add_assoc];rfl)

theorem freeLoads (obj : f.regs.gpr[0] = a.blk) {q : VA} (hit : Hit (freeArgs r a f).loads q) :
    Hit (a.stores e.sp0 ++ a.words r e.pa) q := by
  obtain ⟨x,hx,h⟩ := hit
  simp only [FreeObj.Ent.loads,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Hit.inside h (d := a.blk) (n := 40) (by simp [IscRt.stores]) 4 (by simp)
      (by simp [FreeObj.Ent.a,freeArgs,obj])
  · exact ⟨(r.base + BitVec.ofNat 64 Facts.miPageMapOff,8),by simp [IscRt.words],h⟩
  · simp only [FreeObj.Ent.l1Slot,FreeObj.Ent.a,freeArgs,obj] at h
    exact ⟨(a.l1Slot,8),by simp [IscRt.words],h⟩
  · simp only [FreeObj.Ent.l2Slot,FreeObj.Ent.a,freeArgs,obj] at h
    exact ⟨(a.l2Slot,8),by simp [IscRt.words],h⟩
  · exact ⟨(a.pg,8),by simp [IscRt.words],h⟩
  all_goals
    apply Hit.left
    apply freeStores (r := r) obj
    exact ⟨(_,_),by simp [FreeObj.Ent.stores],h⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
