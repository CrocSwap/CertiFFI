/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.Dit.End
public import CertiFFI.Card.Rules.Release.TwoRun.RetFrameKeep
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.AluWord
public import CertiFFI.Card.Rules.Release.Export.KitStoreFrame
public import CertiFFI.Card.Rules.Release.Export.KitLoadFrame
public import CertiFFI.Card.Rules.Release.Export.KitBranchFrame
/-! D2507. DIT restrictions for CT0 and its wrapper. These are the actual form write
sets and the frame rules used by the word kits. Memory calls need their own frame,
as in the LDP invariant, in addition to the form's explicit writes. -/
@[expose] public noncomputable section
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
open IsaWitness.Forms IsaWitness.Release.TwoRun.RetWord
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.TwoRun.Dit
open IsaWitness.Release.TwoRun
set_option autoImplicit false
set_option maxRecDepth 12000

theorem ct0_writes :
    ∀ fp ∈ [Impl.Forms.AddSubShift.Add.data.writes, Impl.Forms.AddSubShift.Sub.data.writes,
      Impl.Forms.LogicalShift.And.data.writes, Impl.Forms.LogicalShift.Bic.data.writes,
      Impl.Forms.LogicalShift.Orn.data.writes, Impl.Forms.LogicalShift.Orr.data.writes,
      Impl.Forms.Bitfield.Ubfm.data.writes, Impl.Forms.LoadStore.LdpOffset.data.writes,
      Impl.Forms.Branch.RET.data.writes, retFp],
      ∀ l ∈ fp, l.overlaps (.pstate .DIT) = false := by decide +kernel

theorem wrapper_writes :
    ∀ fp ∈ [Impl.Forms.LoadStore.StpPre.data.writes, Impl.Forms.LoadStore.LdpPost.data.writes,
      Impl.Forms.LoadStore.StpOffset.data.writes, Impl.Forms.AddSubImm.Add.data.writes,
      Impl.Forms.LogicalShift.Orr.data.writes, Impl.Forms.Branch.BL.data.writes,
      Impl.Forms.Branch.RET.data.writes, Cycle.InstrFrame.endFp],
      ∀ l ∈ fp, l.overlaps (.pstate .DIT) = false := by decide +kernel

theorem xFp_safe (d : BitVec 5) :
    ∀ l ∈ Impl.LdstKit.xFp d, l.overlaps (.pstate .DIT) = false := by
  revert d
  decide

theorem write_keeps (d : BitVec 5) (x : BitVec 64) (r : Regs) :
    (Impl.Forms.AddSubShift.writeX64 d x r).PSTATE.DIT = r.PSTATE.DIT :=
  (extraKept_writeX64 d x r).2.1

theorem see_keeps (n : Int) (r : Regs) :
    (Register.SEE.set n r).PSTATE.DIT = r.PSTATE.DIT := rfl

private theorem ret_keeps {s t : State} (h : RetFrame s t) :
    t.regs.PSTATE.DIT = s.regs.PSTATE.DIT :=
  congrArg (fun p => p.DIT) (CertiFFI.Card.Rules.Release.TwoRun.RetWord.retFrame_pstate h)

/-- Add a fixed DIT value to the invariant of any CT0 ALU or UBFM word. -/
theorem alu_inv (b : BitVec 1) {I : State → Prop} {d : BitVec 5}
    (h : AluWord.AluStepInv I d) :
    AluWord.AluStepInv (fun s => I s ∧ s.regs.PSTATE.DIT = b) d :=
  h.and (J := fun s => s.regs.PSTATE.DIT = b) (fun _ _ a => a) (fun _ _ a => a)
    (fun x s a => (write_keeps d x s.regs).trans a)

theorem ret_inv (b : BitVec 1) {I : State → Prop} (h : RetStepInv I) :
    RetStepInv (fun s => I s ∧ s.regs.PSTATE.DIT = b) :=
  CertiFFI.Card.Rules.Release.TwoRun.RetWord.RetStepInv.and h (J := fun s => s.regs.PSTATE.DIT = b)
    (fun s t a (f : RetFrame s t) => (ret_keeps f).trans a)

end CertiFFI.Card.Rules.Release.TwoRun.Dit
