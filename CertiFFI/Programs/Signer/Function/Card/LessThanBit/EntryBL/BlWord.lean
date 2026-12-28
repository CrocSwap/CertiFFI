/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Complete
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferSail
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.AvoidBl

open IsaWitness.Release.Export.CardNoRetry (NonRaiserWord)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs eretTop)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.SvebM1b (writesOkL)
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
open CertiFFI.Card.Rules.Release.Export
open S3RebuildCfg S3Rebuild SvebM1b CycleKeepsUserSplitPL CycleKeepsUserSplitPT
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Release.Export.CardNoRetry
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl.Forms.Branch
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
open CertiFFI.Abi.A64Refs
set_option autoImplicit false

def word (r : Row) := BitVec.ofNat 32 r.2
def imm (r : Row) := (word r).extractLsb' 0 26

private noncomputable def checkBl (r : Row) : Bool :=
  let w := word r
  decide (BL.encode (imm r) = w) &&
    decide (classifyForm w = some BL.form) &&
    decide (BitVec.ofNat 64 r.1 + sign_extend (imm r +++ 0#2) 64 =
      BitVec.ofNat 64 Facts.lessThanBitOff) &&
    NonRaiserWord w && decide (w.extractLsb' 12 20 ≠ eretTop) &&
    writesOkL (rebuildAvoid ++ btLocs) w &&
    ((allForms.filter (matchesForm · w)).all fun f =>
      match IsaWitness.Release.Export.FormInventory.fullInventory f with
      | none => true
      | some W => W.effects.calls.all fun key =>
        decide (key = .branchTargetException) || decide (key = .gcsPop) ||
          decide (key = .profile) || decide (key = .gcsPush))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem all_bl : calls.all checkBl = true := by decide +kernel

theorem call_word {r : Row} (m : r ∈ calls) :
    BL.encode (imm r) = word r ∧ classifyForm (word r) = some BL.form ∧
    NonRaiserWord (word r) = true ∧ (word r).extractLsb' 12 20 ≠ eretTop ∧
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.FormInventory.fullInventory
      (rebuildAvoid ++ btLocs) (word r) ∧
    ∀ (lb : BitVec 64) (regs : Regs), regs._PC = lb + BitVec.ofNat 64 r.1 →
      BL.target (imm r) regs = lb + BitVec.ofNat 64 Facts.lessThanBitOff := by
  have t := List.all_eq_true.mp all_bl _ m
  simp only [checkBl, Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨enc, form⟩, target⟩, nr⟩, ordinary⟩, writes⟩, effects⟩ := t
  refine ⟨enc, form, nr, ordinary, formAvoidsOkPL_bl writes effects (by decide +kernel), ?_⟩
  intro lb regs pc
  unfold BL.target
  rw [pc, BitVec.add_assoc, target]
end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
