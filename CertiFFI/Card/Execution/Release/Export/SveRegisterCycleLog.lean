/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveRegisterCuts
public import CertiFFI.Card.Execution.Release.Export.SveRegisterCycle

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView Leak IsaWitness.Std.Leak
open IsaWitness.Chip IsaWitness.Chip.GB10 Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 18000

variable {real : Type} [SailReal real] {s t : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {k : DeltaKey}

theorem registerCycleLog (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (reg : RegisterKey k) (hit : w &&& k.desc.mask = k.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
      ((cycleA64Word s = none ∧ t.regs.PSTATE.EL ≠ EL0) ∨ cycleA64Word s = some w) := by
  apply registerCycleLogOf H matched host aligned view reg hit ok
    (registerCycle H matched aligned view reg hit)
  intro f x drawn reach
  exact (registerAtReach H matched reach reg hit).toRegisterRelease

theorem countCycleEvents (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& DeltaKey.cntb.desc.mask = DeltaKey.cntb.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (path : cycleA64Word s = none ∨ t.regs.PSTATE.EL = EL0) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
      ((cycleA64Word s = none ∧ t.regs.PSTATE.EL ≠ EL0) ∨
       (cycleA64Word s = some w ∧ t.regs.PSTATE.EL = EL0)) := by
  obtain ⟨pre, nil, cases⟩ :=
    registerCycleLog (k := .cntb) H matched host aligned view trivial hit ok
  refine ⟨pre, nil, cases.imp_right fun seen => ⟨seen, ?_⟩⟩
  rw [seen] at path
  exact path.resolve_left (by intro bad; cases bad)

theorem countUserEvents (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& DeltaKey.cntb.desc.mask = DeltaKey.cntb.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  obtain ⟨pre, nil, h⟩ := countCycleEvents H matched host aligned view hit ok (.inr user)
  exact ⟨(h.resolve_left fun bad => bad.2 user).1, pre, nil⟩

theorem registerQuiet (reg : RegisterKey k) (start : TransferStart k s w)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    Quiet dataVATraceV3 s t := by
  obtain ⟨c, acc, H⟩ := start.fetch
  obtain ⟨⟨δ, log⟩, nil, _⟩ := registerCycleLog H start.matched start.host start.aligned
    start.view reg start.hit ok
  exact ⟨δ, log, by rw [← eventDelta_of_append log]; exact nil⟩

end CertiFFI.Card.Execution.Std.SveV1
