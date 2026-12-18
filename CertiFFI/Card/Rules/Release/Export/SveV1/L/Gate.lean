/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveAccess
public import CertiFFI.Card.Execution.Release.Export.SveGateFrame
public import CertiFFI.Card.Execution.Release.Export.SveEntryRuns
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S4

@[expose] public noncomputable section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.Regime
open IsaWitness.Std.UserView Exception
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open IsaWitness.ModelIface.Step.S3CallSub CertiFFI.Card.Execution.Release.Export.Faults
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1200000
attribute [local instance] stepSupplier

def ByteStopL (s : State) (result : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  (∃ t, GateFrame s t ∧ result = .error (.User (.Error_Undefined ())) t) ∨
  ∃ (before : State) (el : BitVec 2) (rec : ExceptionRecord),
    GateFrame s before ∧ Iesb.EntryCtx el before ∧ CatchQuiet before ∧
    result = AArch64_TakeException el rec before.regs._PC 0 before

theorem ByteStopL.prepend {s t : State} {result} (a : GateFrame s t)
    (b : ByteStopL t result) : ByteStopL s result := by
  rcases b with ⟨u, h, run⟩ | ⟨u, el, rec, h, rest⟩
  · exact .inl ⟨u, a.trans h, run⟩
  · exact .inr ⟨u, el, rec, a.trans h, rest⟩

private theorem directStopL {s t : State} (el : BitVec 2) (rec : ExceptionRecord)
    (phase : CycleExecReady s) (noTme : featureAt s.regs .FEAT_TME = false)
    (same : Drive.Same s t) (possible : SupportsEl s el) :
    ByteStopL s (AArch64_TakeException el rec s.regs._PC 0 t) := by
  have usr := phase.1.user
  have nz : el ≠ EL0 := by rcases possible with rfl | ⟨rfl, _⟩ | rfl <;> decide
  have avail : haveEL s.regs el = true := by
    rcases possible with rfl | ⟨rfl, en⟩ | rfl
    · rfl
    · exact availableEL2 en
    · exact phase.2.2.1
  have enabled : el = EL2 → (el2Enabled s).1 = true := by
    rw [el2Enabled_eq_el2At' s usr.noAArch32Above usr.aa64el0]
    rcases possible with rfl | ⟨rfl, en⟩ | rfl
    · intro h; cases h
    · exact fun _ => en
    · intro h; cases h
  have ctx := Decode.exceptionEntry_ctx_of_available s t same usr
    (S4Proofs.HaltedOff.haltedAt_of_off phase.1.off) phase.2.1 noTme el nz avail enabled
  have quiet := Decode.catchQuiet_of_off s t phase.1.off same
  exact .inr ⟨t, el, rec, same, ctx, quiet, by rw [same.1]⟩

private theorem vecStopL (s : State) (el : BitVec 2) (phase : CycleExecReady s)
    (noTme : featureAt s.regs .FEAT_TME = false) (supported : SupportsEl s el) :
    ByteStopL s ((SveAccess.enterTrap .Exception_SVEAccessTrap 0#25 el).run s) := by
  let rec0 : ExceptionRecord :=
    { (SimdAccess.syndrome s).1 with exceptype := .Exception_SVEAccessTrap, syndrome := 0#25 }
  let mid := (SimdAccess.syndrome s).2
  have frame : Drive.Same s mid := ⟨rfl, rfl, rfl, rfl⟩
  rw [IsaWitness.ModelIface.ModelFacts.Kit.SveAccess.Trap.Facts.enterTrap_run]
  simp only [bind, EStateM.bind,
    IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.exceptionSyndrome_run,
    IsaWitness.Std.thisInstrAddr_run]
  exact directStopL el rec0 phase noTme frame supported

private theorem sveStopL (s : State) (el : BitVec 2) (phase : CycleExecReady s)
    (noTme : featureAt s.regs .FEAT_TME = false) (supported : SupportsEl s el) :
    ByteStopL s ((sveTrap el).run s) := by
  unfold sveTrap routeTrap
  split
  · subst el
    let t := BtiStep.bumpsState (el2Sites s.regs) s
    have frame : GateFrame s t := GateFrame.bumps _ _
    have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs frame.1 phase
    have off : featureAt t.regs .FEAT_TME = false := by rw [frame.1, noTme]
    rw [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.askEL2_run]
    apply ByteStopL.prepend frame
    by_cases h : el2At s.regs = true
    · simp only [h, ite_true, testRegs,
        IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1.run_test]
      split
      · exact vecStopL t EL2 live off (.inr (.inl ⟨rfl, by rw [frame.1]; exact h⟩))
      · exact vecStopL t EL1 live off (.inl rfl)
    · simp only [h]
      exact vecStopL t EL1 live off (.inl rfl)
  · exact vecStopL s el phase noTme supported

private theorem fpStopL (s : State) (el : BitVec 2) (phase : CycleExecReady s)
    (noTme : featureAt s.regs .FEAT_TME = false) (possible : SupportsEl s el) :
    ByteStopL s ((fpTrap el).run s) := by
  have usr := phase.1.user
  obtain ⟨_, mid, ⟨rec, level, route, _, rfl⟩, same, eq⟩ :=
    fpTrap_handoff el s usr.noAArch32Above usr.aa64el0 usr.aarch64
  rw [fpEntry, eq]
  apply directStopL _ _ phase noTme same
  rcases route with ⟨rfl, en, _⟩ | ⟨rfl, _⟩
  · exact .inr (.inl ⟨rfl, en⟩)
  · exact possible

open IsaWitness.Std.BtiStep

theorem byteGateL (k : Nat → Prog) (invalid bti : Bool) (s : State)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs) :
    let result := (withVL fun vl => gate bti (EodCases.eodW bti
      (if invalid then undefinedBody else checkSVE (k vl)))).run s
    ByteStopL s result ∨ (invalid = false ∧ ∃ u, GateFrame s u ∧
      result = (k (lengthAt s.regs).toNat).run u) := by
  let v := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
  let p := k (lengthAt s.regs).toNat
  have frame : GateFrame s v := GateFrame.bumps _ _
  have chip : MatchesChipFull gb10 v.regs := frame.1.symm ▸ matched
  have off : featureAt s.regs .FEAT_TME = false := by
    obtain ⟨i, m, _⟩ := matched
    exact m.2.2 .FEAT_TME false (by
      change (core i).implemented _ = _
      unfold core
      split <;> rfl)
  have live (t : State) (h : GateFrame s t) : CycleExecReady t :=
    IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs h.1 phase
  have run : (withVL fun vl => gate bti (EodCases.eodW bti
      (if invalid then undefinedBody else checkSVE (k vl)))).run s =
      (gate bti (EodCases.eodW bti (if invalid then undefinedBody else checkSVE p))).run v := by
    cases hs : streaming s.regs <;>
      simp only [withVL, testRegs, IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1.run_test,
        hs, Bool.false_eq_true, ite_false, ite_true,
        IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts.lengthSetup_run,
        IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1.run_peek,
        IsaWitness.Std.BtiStep.bumpsState_regs, v, p]
  dsimp only
  rw [run]
  rcases gateCases (checkSVE p) invalid bti v chip with ⟨ok, eq⟩ | undef | ⟨_, bad⟩
  · rw [eq]
    cases framedAccessPath p v (gb10_noSME chip) with
    | normal t same go => exact .inr ⟨ok, t, frame.trans same, go⟩
    | undef t same go => exact .inl (.inl ⟨t, frame.trans same, go⟩)
    | vector t same el pos go =>
      rw [go]
      have fr := frame.trans same
      exact .inl (ByteStopL.prepend fr (sveStopL t el (live t fr) (fr.1 ▸ off) pos))
    | fp t same el pos go =>
      rw [go]
      have fr := frame.trans same
      exact .inl (ByteStopL.prepend fr (fpStopL t el (live t fr) (fr.1 ▸ off) pos))
  · exact .inl (.inl ⟨v, frame, undef⟩)
  · have ready := live v frame
    obtain ⟨_, before, ⟨record, _, _, _, rfl⟩, same, eq⟩ :=
      IsaWitness.Std.Exception.branchTargetException_handoff_with_record (pcBits v) v
        ready.1.user.el0 ready.1.user.noAArch32Above.2.2
    have ctx := Decode.branchTargetEntry_ctx v before same ready.1.user ready.1.off
      ready.2.1 (frame.1 ▸ off)
    have quiet := Decode.catchQuiet_of_off v before ready.1.off same
    exact .inl (.inr ⟨before, _, record, frame.trans same, ctx, quiet,
      by rw [same.1]; exact bad.trans eq⟩)

end CertiFFI.Card.Rules.Std.SveV1
