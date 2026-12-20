/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.GotSite
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.MemorySites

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

open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
variable {real : Type} [Sail.SailReal real] {p : RunStep} {m a₀ : State}
    {Rel : State → State → Prop} {Stop : State → State → State → exception → State → Prop}
    {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}
    (w : Warm a r e s) (h : SiteInputs (SignerFootprint r) p m a₀ Rel Stop R @okCall)

include w h

theorem memory26 (alloc : Allocated xi a u t)
    (row : Building (caller xi) (blockArgs r t) 0 p.pre) :
    Replay.SiteAt real Rel Stop R @okCall m a₀ (word 26) := by
  have whole := warmSpan w (b := a.blk) (n := 40) (by simp [IscRt.stores])
  have sp : SpanAt (SignerFootprint r) (a.blk + 8#64) 16 8 :=
    whole.narrow 8 (by decide) rfl (by have := whole.aligned; bv_omega)
  memory_site h, sp, _
  change m.regs.gpr[0] + 8#64 = _
  rw [h.gpr,row.g,SegB.Ent.g0_0,← alloc.block]

theorem memory28 (alloc : Allocated xi a u t)
    (row : Building (caller xi) (blockArgs r t) 2 p.pre) (clean : Unchanged p) :
    Replay.SiteAt real Rel Stop R @okCall m a₀ (word 28) := by
  have whole := warmSpan w (b := a.blk) (n := 40) (by simp [IscRt.stores])
  have sp : SpanAt (SignerFootprint r) (a.blk + 4#64) 2 2 :=
    whole.narrow 4 (by decide) rfl (by have := whole.aligned; bv_omega)
  memory_site h, sp, clean.span sp
  change m.regs.gpr[0] + 4#64 = _
  rw [h.gpr,row.g,SegB.Ent.g2_0,← alloc.block]

theorem memory32 (alloc : Allocated xi a u t)
    (row : Building (caller xi) (blockArgs r t) 6 p.pre) :
    Replay.SiteAt real Rel Stop R @okCall m a₀ (word 32) := by
  have whole := warmSpan w (b := a.blk) (n := 40) (by simp [IscRt.stores])
  have sp : SpanAt (SignerFootprint r) (a.blk + 0#64) 8 8 :=
    whole.narrow 0 (by decide) rfl (by have := whole.aligned; bv_omega)
  memory_site h, sp, _
  change m.regs.gpr[0] + 0#64 = _
  rw [h.gpr,row.g,SegB.Ent.g6_0,← alloc.block]

theorem memory34 (alloc : Allocated xi a u t)
    (row : Building (caller xi) (blockArgs r t) 8 p.pre) :
    Replay.SiteAt real Rel Stop R @okCall m a₀ (word 34) := by
  have whole := warmSpan w (b := a.blk) (n := 40) (by simp [IscRt.stores])
  have sp : SpanAt (SignerFootprint r) (a.blk + 24#64) 16 8 :=
    whole.narrow 24 (by decide) rfl (by have := whole.aligned; bv_omega)
  memory_site h, sp, _
  change m.regs.gpr[0] + 24#64 = _
  rw [h.gpr,row.g,SegB.Ent.g8_0,← alloc.block]

theorem memory33 (row : Building (caller xi) (blockArgs r t) 7 p.pre) (clean : Unchanged p) :
    Replay.SiteAt real Rel Stop R @okCall m a₀ (word 33) := by
  have sp := warmSpan w (b := Seal.addr r Facts.dataSlot) (n := 8) (by simp [IscRt.words])
  memory_site h, sp, clean.span sp
  change m.regs.gpr[10] + 0#64 = _
  rw [h.gpr,row.g,SegB.Ent.g7_10,BitVec.add_zero]
  rfl

theorem memory36 (cmp : Compared xi a u t z y)
    (row : Releasing (caller xi) (releaseArgs r y) 0 p.pre) (clean : Unchanged p) :
    Replay.SiteAt real Rel Stop R @okCall m a₀ (word 36) := by
  have whole := warmSpan w (b := a.blk) (n := 40) (by simp [IscRt.stores])
  have sp : SpanAt (SignerFootprint r) a.blk 4 4 :=
    whole.narrow 0 (by decide) (by exact (BitVec.add_zero _).symm)
      (by have := whole.aligned; omega)
  memory_site h, sp, clean.span sp
  change m.regs.gpr[19] + 0#64 = _
  rw [BitVec.add_zero,h.gpr,row.g]
  exact cmp.blk

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
