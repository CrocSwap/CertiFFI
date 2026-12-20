/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.FreeData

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

theorem freeOk (h : Compared xi a u t z y) (w : Warm a r e s)
    (rc : (caller xi).Read 6 y f) (call : AtFree xi a y f) : (freeArgs r a f).Ok := by
  have run := (h.run w).append (widenRead rc)
  have root := (keptRead w run (b := r.base + BitVec.ofNat 64 Facts.miPageMapOff)
    (by simp [IscRt.words]) w.root).bytes
  have one := keptRead w run (b := a.l1Slot) (by simp [IscRt.words]) w.level1
  have two := keptRead w run (b := a.l2Slot) (by simp [IscRt.words]) w.level2
  have own := keptRead w run (b := a.pg) (by simp [IscRt.words]) w.owner
  have hi := h.tag w rc
  obtain ⟨head,cnt⟩ := h.page w rc
  have g := geometry w w.low.1
  refine ⟨?_,w.page,rfl,?_,xi.image.aligned,?_,?_,?_,own.al,g.page,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · change (40#32 >>> 24).toNat < 0xf5
    decide
  · change 2 ≤ (a.used + 1#32).toNat
    have := w.occupied
    rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  · change r.base.toNat + _ ≤ _
    have map : (r.base + FreeObj.mapSlot).toNat + 8 ≤ 2^55 :=
      w.bound (r.base + BitVec.ofNat 64 Facts.miPageMapOff,8) (by simp [IscRt.words])
    have := xi.image.bound
    rw [BitVec.toNat_add,FreeObj.mapSlot,BitVec.toNat_ofNat] at map
    omega
  · change f.regs.gpr[0].toNat % 8 = 0
    rw [call.obj]
    exact w.aligned (a.blk,40) (by simp [IscRt.stores])
  · change f.regs.gpr[0].toNat + 8 ≤ 2^55
    rw [call.obj];have := g.block;omega
  · simp only [FreeObj.Ent.l1Slot,FreeObj.Ent.a,freeArgs,call.obj]; exact one.al
  · simp only [FreeObj.Ent.l1Slot,FreeObj.Ent.a,freeArgs,call.obj]; exact one.low
  · simp only [FreeObj.Ent.l2Slot,FreeObj.Ent.a,freeArgs,call.obj]; exact two.al
  · simp only [FreeObj.Ent.l2Slot,FreeObj.Ent.a,freeArgs,call.obj]; exact two.low
  · intro j hj hit
    exact textKeep w (off := FreeObj.foEntry) (n := FreeObj.foLen) (by decide) (by decide)
      j hj ⟨_,freeStores call.obj hit,rfl⟩
  · intro j hj hit
    exact textKeep w (off := FreeObj.mfEntry) (n := FreeObj.mfLen) (by decide) (by decide)
      j hj ⟨_,freeStores call.obj hit,rfl⟩
  all_goals simp only [FreeObj.Ent.Reads,FreeObj.Ent.viewAt,FreeObj.Ent.stepV,
    FreeObj.Ent.l1Slot,FreeObj.Ent.l2Slot,FreeObj.Ent.a,freeArgs,call.obj]
  · exact hi
  · exact root
  · exact one.bytes
  · exact two.bytes
  · exact own.bytes
  · exact head
  · exact cnt

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
