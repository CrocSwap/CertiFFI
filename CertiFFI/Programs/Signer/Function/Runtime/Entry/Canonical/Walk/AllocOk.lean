/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Kept
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.AllocEntry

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

variable {C : Context} {m : Main.Ent} {v : BitVec 32} {k : LinuxK}

theorem allocOk (xi : XI r e k s) (w : Warm a r e s) (sp : m.sp = e.sp0)
    (run : C.Run m.foot 24 s t) (call : AtAlloc C m v t) :
    (allocArgs r a t).Ok := by
  have st := call.sp.trans (congrArg (· - 64#64) sp)
  have g := geometry w w.low.1
  have p := g.placement r call.live.1 st
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8⟩ := allocReads p (allocInput g w call.live.1 sp run.frame)
  have al := xi.entry.1.spAlign
  rw [xi.entry.2] at al
  refine ⟨w.warm,xi.image.aligned,?_,?_,?_,?_,p.tls,?_,p.slot,?_,p.page,?_,p.block,?_,
    r1,r2,r3,r4,r5,r6,r7,r8⟩
  · have hi : Alloc.entryV2.toNat + Alloc.warmBytes ≤ Facts.load2Vaddr + Facts.load2Memsz := by decide
    change r.base.toNat + _ + _ ≤ _
    have bound := xi.image.bound
    omega
  · have := g.sp
    simp only [allocArgs,st,BitVec.toNat_sub,BitVec.toNat_ofNat]; omega
  · have := g.sp
    simp only [allocArgs,st,BitVec.toNat_sub,BitVec.toNat_ofNat]; omega
  · have h : (a.tls + 32#64).toNat % 8 = 0 :=
      w.aligned (a.tls + 32#64,8) (by simp [IscRt.stores])
    change a.tls.toNat % 8 = 0
    rw [BitVec.toNat_add,BitVec.toNat_ofNat] at h
    have := g.tls
    omega
  · rw [slotEq r a call.live.1]
    exact w.aligned (a.slot,8) (by simp [IscRt.words])
  · exact w.aligned (a.pg,8) (by simp [IscRt.words])
  · exact w.aligned (a.blk,40) (by simp [IscRt.stores])
  · intro i hi h
    exact textKeep w (off := Alloc.entryV2) (n := Alloc.warmBytes) (by decide) (by decide)
      i hi ⟨_,allocStores st h,rfl⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
