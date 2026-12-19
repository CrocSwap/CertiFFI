/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveTerminalPath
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

theorem memoryExecutionSplit {real : Type} [SailReal real] {key : DeltaKey}
    {w : BitVec 32} {x : State} (ready : Ready key x) (phase : CycleExecReady x)
    (enc : ThisInstrA64 x.regs) (matched : MatchesChipFull gb10 x.regs)
    {invalid bti : Bool} {k : Nat → Prog}
    (dispatch : (__DecodeA64 (real := real) x.regs._PC.toNat w : SailM Unit) x =
      (withVL fun vl => gate bti (EodCases.eodW bti
        (if invalid then undefinedBody else checkSVE (k vl)))).run
        {x with regs := Register.SEE.set key.desc.see x.regs})
    (safe : invalid = false → ∀ u,
      GateFrame {x with regs := Register.SEE.set key.desc.see x.regs} u → CycleExecReady u →
      Decode.NoSee ((k (lengthAt x.regs).toNat).run u)) :
    let m := __DecodeExecute (real := real) .__A64 w
    RegisterRelease x key.desc.see m ∨
      (invalid = false ∧ ∃ u, GateFrame {x with regs := Register.SEE.set key.desc.see x.regs} u ∧
        CycleExecReady u ∧ m x = (k (lengthAt x.regs).toNat).run u) := by
  dsimp only
  rcases memoryDispatchSplit ready phase enc matched dispatch with post | ⟨ok, u, same, live, eq⟩
  · have run := Decode.decodeExecute_eq_of_noSee (real := real) w x phase.1.off post.noSee
    refine .inl ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [run]; exact post.outcome
    · rw [run]; exact post.terminal
    · unfold NoME; rw [run]; exact post.noME
    · rw [run]; exact post.noSee
    · intro start; rw [run]; exact post.keeps start
  · refine .inr ⟨ok, u, same, live, Eq.trans ?_ eq⟩
    apply Decode.decodeExecute_eq_of_noSee w x phase.1.off
    rw [eq]
    exact safe ok u same live

theorem memoryFaultRelease {real : Type} [SailReal real] {key : DeltaKey}
    {w : BitVec 32} {x : State} (ready : Ready key x) (phase : CycleExecReady x)
    (enc : ThisInstrA64 x.regs) (matched : MatchesChipFull gb10 x.regs)
    {invalid bti : Bool} {k : Nat → Prog}
    (dispatch : (__DecodeA64 (real := real) x.regs._PC.toNat w : SailM Unit) x =
      (withVL fun vl => gate bti (EodCases.eodW bti
        (if invalid then undefinedBody else checkSVE (k vl)))).run
        {x with regs := Register.SEE.set key.desc.see x.regs})
    (normal : invalid = false → ∀ u : State, u.regs = Register.SEE.set key.desc.see x.regs →
      CycleExecReady u → let m := (k (lengthAt x.regs).toNat).run
      (NoME m u ∧ Decode.NoSee (m u)) ∧ KeepsBtt m u) :
    let m := __DecodeExecute (real := real) .__A64 w
    (NoME m x ∧ Decode.NoSee (m x)) ∧ KeepsBtt m x := by
  dsimp only
  rcases memoryExecutionSplit ready phase enc matched dispatch
    (fun ok u same live => (normal ok u same.1 live).1.2) with post | ⟨ok, u, same, live, eq⟩
  · exact post.terminal.release
  obtain ⟨⟨safe, see⟩, kept⟩ := normal ok u same.1 live
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold NoME; rw [eq]; exact safe
  · rw [eq]; exact see
  · intro btt
    rw [eq]
    apply kept
    rw [same.1]
    exact btt

theorem memoryNormalRelease {real : Type} [SailReal real] {key : DeltaKey}
    {w : BitVec 32} {x : State} (ready : Ready key x) (phase : CycleExecReady x)
    (enc : ThisInstrA64 x.regs) (matched : MatchesChipFull gb10 x.regs)
    {invalid bti : Bool} {k : Nat → Prog}
    (dispatch : (__DecodeA64 (real := real) x.regs._PC.toNat w : SailM Unit) x =
      (withVL fun vl => gate bti (EodCases.eodW bti
        (if invalid then undefinedBody else checkSVE (k vl)))).run
        {x with regs := Register.SEE.set key.desc.see x.regs})
    (normal : invalid = false → ∀ u : State, u.regs = Register.SEE.set key.desc.see x.regs →
      CycleExecReady u → ∃ t, (k (lengthAt x.regs).toNat).run u = .ok () t ∧ CycleExecReady t) :
    let m := __DecodeExecute (real := real) .__A64 w
    (NoME m x ∧ Decode.NoSee (m x)) ∧ KeepsBtt m x := by
  apply memoryFaultRelease ready phase enc matched dispatch
  intro ok u same live
  obtain ⟨t, eq, doneReady⟩ := normal ok u same live
  exact (TerminalExit.normal (s := u) (idx := key.desc.see) t eq
    (fun _ => doneReady.1.btt)).release

end CertiFFI.Card.Execution.Std.SveV1
