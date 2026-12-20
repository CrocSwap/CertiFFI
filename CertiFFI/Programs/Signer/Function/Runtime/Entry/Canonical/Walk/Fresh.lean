/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.BlockLoad
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.BlockReg
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Pairs
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Header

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

variable {k : LinuxK} {u : State} {xi : XI r e k s}

def blockArgs (r : LaunchRecord) (t : State) : SegB.Ent :=
  ⟨t.regs.gpr,t.regs.SP_EL0,userMem t,r.base,40#16,Seal.addr r Facts.dataSlot,
    Seal.addr r Facts.dataSlot.value⟩

theorem Allocated.block (h : Allocated xi a u t) : (blockArgs r t).blk = a.blk := h.post.1

theorem Allocated.space (h : Allocated xi a u t) (w : Warm a r e s) :
    BlockSpace (blockArgs r t) t := by
  apply BlockSpace.keep _ (h.run w).walk
  have mem : (a.blk,40) ∈ a.stores e.sp0 := by simp [IscRt.stores]
  have inc : (a.blk,40) ∈ a.stores e.sp0 ++ a.words r e.pa := List.mem_append_left _ mem
  constructor <;> rw [h.block]
  · exact w.aligned _ inc
  · exact (geometry w w.low.1).block
  · rintro _ ⟨j,hj,rfl⟩; exact w.alias _ mem j hj
  · rintro _ ⟨j,hj,rfl⟩; exact w.writable _ mem j hj
  · rintro _ ⟨j,hj,rfl⟩; exact w.normal _ inc j hj

theorem Allocated.header (h : Allocated xi a u t) (w : Warm a r e s) :
    BytesAt (userMem t) ((blockArgs r t).blk + 4#64) (blockArgs r t).h := by
  rw [h.block]
  have low := (geometry w w.low.1).block
  have req : (allocArgs r a u).req.setWidth 16 = 40#16 := by
    change (((u.regs.gpr[0]).setWidth 32).setWidth 64).setWidth 16 = _
    rw [h.entry.live.1];rfl
  intro i hi
  have lo : (a.blk + 4#64).toNat + 2 ≤ 2^55 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  have v := h.post.2.1 _ (lowAdd lo i hi)
  rw [el0ReadByte_seeReset] at v
  refine v.trans ?_
  simp only [Alloc.Ent.viewAt,Alloc.Ent.stepV,req]
  exact writeHit (m := _) 40#16 (by decide) i hi

theorem Allocated.beginBlock (h : Allocated xi a u t) :
    Building (caller xi) (blockArgs r t) 0 t :=
  ⟨h.cur,rfl,rfl,fun q _ => el0ReadByte_seeReset t q⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
