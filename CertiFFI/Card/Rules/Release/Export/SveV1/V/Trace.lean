/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.V.Trace
public import IsaWitness.Release.Export.SveV1.V.Events
public import IsaWitness.Release.Export.UserSvePhase
public import IsaWitness.Release.Export.UserSveReady
public import IsaWitness.Release.Export.UserSveMatched
public import IsaWitness.Release.Export.UserSveFetch

open IsaWitness.Std.SveV1 (reachedRegisterEvents)
public section
open IsaWitness.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Leak
open IsaWitness.ModelIface.Step.Leak.L3A
set_option autoImplicit false
set_option maxRecDepth 16000
variable {real : Type} [SailReal real] {w : BitVec 32} {s f x : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}

theorem nonemptyIsByte (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (k : DeltaKey) (hit : w &&& k.desc.mask = k.desc.value)
    (nonempty : dataVATraceV3 (eventDelta x
      (resultState ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x))) ≠ []) :
    k = .ld1bBr ∨ k = .ld1bBi ∨ k = .st1bBr ∨ k = .st1bBi := by
  haveI := stepSupplier
  have deny (key : RegisterKey k) : False := by
    have frame := reachedRegisterEvents (real := real) H matched reach k key hit
    obtain ⟨_, _, quiet⟩ := noDataV3_of_events_eq frame.1
    exact nonempty quiet
  cases k <;> first | exact (deny trivial).elim | simp

end CertiFFI.Card.Rules.Std.SveV1
