/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveSelectedOutcome
public import CertiFFI.Card.Execution.Release.Export.SveActualEvents
import IsaWitness.Release.Export.SveV1.Step

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 Exception.SvcDecode Leak
set_option autoImplicit false
set_option maxRecDepth 18000
attribute [local instance] stepSupplier

variable {real : Type} [SailReal real] {s f x z t : State} {w : BitVec 32} {k : DeltaKey}
  {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}

theorem lateAbove (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (matched : MatchesChipFull gb10 s.regs) (hit : w &&& k.desc.mask = k.desc.value)
    {ex : exception}
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .error (.User ex) z)
    (taken : IsExceptionTaken ex = true) (done : userEnd z = .ok () t) :
    t.regs.PSTATE.EL ≠ EL0 := by
  have top := topOfOutcome (real := real) reach H.ready.cfg.debugOff
    (t := t) (.inr ⟨ex, z, bad, .inl ⟨taken, done⟩⟩)
  obtain ⟨u, eq, _, _, level⟩ := reachedOutcome (real := real) H matched reach hit
  rw [top] at eq
  cases eq
  intro user
  obtain ⟨_, ran⟩ := level.mp user
  rw [bad] at ran
  cases ran

theorem observedData (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& k.desc.mask = k.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (data : dataVATraceV3 (eventDelta s t) ≠ []) :
    cycleA64Word s = some w ∧ EventsPrefix s t ∧
    (k = .ld1bBr ∨ k = .ld1bBi ∨ k = .st1bBr ∨ k = .st1bBi) ∧
    ∃ drawn f x, ReachExec s f x drawn w ∧
      dataVATraceV3 (eventDelta s t) = dataVATraceV3 (eventDelta x
        (resultState ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x))) := by
  obtain ⟨y, eq, _, pre, path⟩ := actualCycleEvents (real := real) H matched host aligned view k hit
  rw [ok] at eq
  cases eq
  rcases path with ⟨_, nil⟩ | ⟨seen, drawn, f, x, reach, _, _, trace⟩
  · exact (data nil).elim
  refine ⟨seen, pre, ?_, drawn, f, x, reach, trace⟩
  by_cases reg : RegisterKey k
  · exact (data (registerCycleLog H matched host aligned view reg hit ok).2.1).elim
  cases k <;> first | exact False.elim (reg trivial) | simp

end CertiFFI.Card.Execution.Std.SveV1
