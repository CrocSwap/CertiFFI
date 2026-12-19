/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
import IsaWitness.ModelIface.Core.Export.ModelFacts
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Base
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.B.Fold
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.B.Mask
public import IsaWitness.ModelIface.Step.Interface.SveV1.BFields
public import CertiFFI.Card.Execution.Release.Export.SveTerminal
public import CertiFFI.Card.Execution.Release.Export.SveMemoryRelease
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3Undef

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Std.SimdLength IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 16000
open IsaWitness.Std.Cycle

open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.ModelIface.Model Bytes IsaWitness.Std.Mem IsaWitness.Std.LdstKit

theorem spBadTerminal (p : Prog) (s : State) (phase : CycleExecReady s)
    (matched : MatchesChipFull gb10 s.regs) (bad : spBad s.regs = true) :
    let m := (spCheckProg p).run
    (NoME m s ∧ Decode.NoSee (m s)) ∧ KeepsBtt m s := by
  obtain ⟨u, frame, branch⟩ := spEntry p s
  have regs : u.regs = s.regs := congrArg (·.regs) frame
  rcases branch with ⟨ok, _⟩ | ⟨_, run⟩
  · rw [bad] at ok; cases ok
  have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs regs phase
  obtain ⟨z, err, _⟩ := spSavedLog u live (regs ▸ matched)
  have user := live.1.user
  obtain ⟨_, v, ⟨rec, _, _, rfl⟩, same, lead⟩ :=
    IsaWitness.ModelIface.Step.S3CallSub.spAlign_handoff u user.el0 user.noAArch32Above user.aa64el0
  have taken := Decode.takeException_user_eq _ rec _ 0 v _ z
    (same.1 ▸ live.1.btt) (same.1 ▸ user.aarch64) (lead.symm.trans err)
  have eq := run.trans err
  dsimp only
  refine ⟨⟨noME_iff.2 ?_, ?_⟩, ?_⟩
  · intro e t h; rw [eq] at h; cases h; exact ⟨_, rfl⟩
  · rw [eq]; rfl
  · intro _; rw [eq]; exact taken.2

end CertiFFI.Card.Execution.Std.SveV1
