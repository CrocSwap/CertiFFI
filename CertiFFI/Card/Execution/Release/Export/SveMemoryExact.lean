/- SPDX-License-Identifier: Apache-2.0 -/
module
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

theorem memoryExact {real : Type} [SailReal real] {key : DeltaKey}
    {w : BitVec 32} {x : State} (ready : Ready key x) (phase : CycleExecReady x)
    (enc : ThisInstrA64 x.regs) (matched : MatchesChipFull gb10 x.regs)
    {invalid bti : Bool} {k : Nat → Prog}
    (dispatch : (__DecodeA64 (real := real) x.regs._PC.toNat w : SailM Unit) x =
      (withVL fun vl => gate bti (EodCases.eodW bti
        (if invalid then undefinedBody else checkSVE (k vl)))).run
        {x with regs := Register.SEE.set key.desc.see x.regs})
    (normal : invalid = false → ∀ u : State, u.regs = Register.SEE.set key.desc.see x.regs →
      u.mem = x.mem → u.events = x.events → u.tags = x.tags → CycleExecReady u →
      let m := (k (lengthAt x.regs).toNat).run
      (AvoidsSErrorAt m u ∧ Decode.NoSee (m u) ∧
        CycleOutcomeReady CycleExecReady CycleEpilogueReady (m u)) ∧
        (NoME m u ∧ Decode.NoSee (m u)) ∧ KeepsBtt m u) :
    let m := __DecodeExecute (real := real) .__A64 w
    (AvoidsSErrorAt m x ∧ Decode.NoSee (m x) ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady (m x)) ∧
      (NoME m x ∧ Decode.NoSee (m x)) ∧ KeepsBtt m x := by
  dsimp only
  rcases memoryExecutionSplit ready phase enc matched dispatch
    (fun ok u h live => (normal ok u h.1 h.2.1 h.2.2.2 h.2.2.1 live).1.2.1) with
    post | ⟨ok, u, h, live, eq⟩
  · refine ⟨⟨?_, post.noSee, ?_⟩, post.terminal.release⟩
    · intro b t err
      cases post.outcome with
      | normal _ h _ | undef _ h _ | taken _ h _ => rw [h] at err; cases err
    · cases post.outcome with
      | normal _ h r | undef _ h r | taken _ h r => rw [h]; exact r
  · obtain ⟨⟨noErr, see, outcome⟩, ⟨safe, _⟩, kept⟩ :=
      normal ok u h.1 h.2.1 h.2.2.2 h.2.2.1 live
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro b t; rw [eq]; exact noErr b t
    · rw [eq]; exact see
    · rw [eq]; exact outcome
    · unfold NoME; rw [eq]; exact safe
    · rw [eq]; exact see
    · intro btt; rw [eq]; apply kept; rw [h.1]; exact btt

end CertiFFI.Card.Execution.Std.SveV1
