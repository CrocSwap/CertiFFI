/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Defs
public import CertiFFI.Card.Walk.Return
public import CertiFFI.Card.Walk.System
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitFrame

/-! D2712. From a returned walk of the warm allocation's table and its last row to the
contract's conclusion. -/
open IsaWitness.Release.Export.SvebM1b (ExtraKept)
public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.CalleeSummary (AbiFrame SysFrame Resumes)
open IsaWitness.Release.Export.SvebM1b (ExtraKept)
open CertiFFI.Card.Walk
open CertiFFI.Card (CardFrame PreservedV1)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealStep
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch

/-- The ABI frame and the extra kept registers preserve the user side's saved registers. -/
theorem preserved {s t : State} (hs : s.regs.PSTATE.EL = 0#2) (abi : AbiFrame s t)
    (ex : ExtraKept s.regs t.regs) : PreservedV1 (userSide s) (userSide t) := by
  obtain ⟨hG, hsp, ht⟩ := abi
  obtain ⟨hfc, hdit, hss, htr, htro⟩ := ex
  refine ⟨fun i h1 _ => hG i.val i.isLt h1, hsp, hfc, ?_, ?_, htr, htro⟩
  · show (if (t.regs.PSTATE.EL == 0#2) = true then t.regs.PSTATE.DIT else _) =
      (if (s.regs.PSTATE.EL == 0#2) = true then s.regs.PSTATE.DIT else _)
    rw [ht, hs]
    exact hdit
  · show (if (t.regs.PSTATE.EL == 0#2) = true then t.regs.PSTATE.SSBS else _) =
      (if (s.regs.PSTATE.EL == 0#2) = true then s.regs.PSTATE.SSBS else _)
    rw [ht, hs]
    exact hss

/-- An unchanged kernel and a low-byte frame give the card frame. -/
theorem cardFrame {r : LaunchRecord} {k : LinuxK} {s t : State} {W : VA → Prop}
    (hs : s.regs.PSTATE.EL = 0#2) (abi : AbiFrame s t) (ex : ExtraKept s.regs t.regs)
    (frame : IsaWitness.Release.Export.KitMem.OwnWritesView s t W) :
    CardFrame r.os.space Low W 0 k (userSide s) k (userSide t) := by
  refine ⟨preserved hs abi ex, fun va lo out _ => ?_⟩
  have e : (userSide t).mem va = (userSide s).mem va := frame va lo out
  simp only [AddrSpaceSpec.content, e]

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
