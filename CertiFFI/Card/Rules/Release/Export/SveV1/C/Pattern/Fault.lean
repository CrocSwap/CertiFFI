/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.C.Pattern.Byte
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Exception
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle
public import CertiFFI.Card.Execution.Release.Export.SveUndefined
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Export.ArchFacts

public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1.Pattern
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
namespace CertiFFI.Card.Rules.Std.SveV1.Pattern
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Cycle IsaWitness.Std.UserView Exception.SvcDecode
open IsaWitness.Std.Translate
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 18000
variable {real : Type} [SailReal real] {s f x z t : State} {w : BitVec 32} {k : DeltaKey}
  {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}

theorem takenAt (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (hit : w &&& k.desc.mask = k.desc.value)
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_ExceptionTaken ())) z) :
    Taken {x with regs := Register.SEE.set k.desc.see x.regs} z := by
  by_cases reg : RegisterKey k
  · obtain ⟨gate, br⟩ := registerGate H matched reach reg hit bad
    have mem := (reachedRegisterEvents (real := real) H matched reach k reg hit).2.1
    rw [bad] at mem
    obtain ⟨g, _⟩ := trapBanks (.inl gate)
    obtain ⟨addr, n, zero, c, v⟩ := trapControls (.inl gate)
    exact ⟨br, g, addr, n, zero, c, v, fun h => (h mem).elim⟩
  · exact (byteAt (real := real) H matched reach hit reg).2.2 z bad

theorem undefinedMem (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (hit : w &&& k.desc.mask = k.desc.value)
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_Undefined ())) z) : z.mem = x.mem := by
  by_cases reg : RegisterKey k
  · have mem := (reachedRegisterEvents (real := real) H matched reach k reg hit).2.1
    rw [bad] at mem
    exact mem
  · exact (byteAt (real := real) H matched reach hit reg).2.1 z bad

theorem abortOfChange {ex : exception} (H : FetchHyp s c acc)
    (matched : MatchesChipFull gb10 s.regs) (reach : ReachExec s f x drawn w)
    (hit : w &&& k.desc.mask = k.desc.value)
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .error (.User ex) z)
    (changed : z.mem ≠ x.mem) :
    ex = .Error_ExceptionTaken () ∧
      ∃ va a, SveAbortTrace va a (Register.SEE.set k.desc.see x.regs) z := by
  cases (selectedAtReach (real := real) H matched reach hit).1.outcome with
  | normal _ ok _ => rw [bad] at ok; cases ok
  | undef _ eq _ =>
    rw [bad] at eq
    cases eq
    exact (changed (undefinedMem H matched reach hit bad)).elim
  | taken _ eq _ =>
    rw [bad] at eq
    cases eq
    obtain ⟨_, _, _, _, _, _, _, trace⟩ := takenAt H matched reach hit bad
    exact ⟨rfl, trace changed⟩

theorem undefinedMemory (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (hit : w &&& k.desc.mask = k.desc.value)
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_Undefined ())) z)
    (entry : execHandler drawn.1 drawn.2 (.Error_Undefined ()) z =
      .error (.User (.Error_ExceptionTaken ())) t) :
    t.mem = z.mem ∧ z.mem = x.mem ∧ ∃ pa u,
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, u) ∧
      t.mem = applyUpdate c.ee s.mem u := by
  obtain ⟨_, cfg, _⟩ := selectedHandler H matched reach hit bad rfl
  have live : CycleExecReady z := by
    cases (selectedAtReach (real := real) H matched reach hit).1.outcome with
    | normal _ eq _ => rw [bad] at eq; cases eq
    | undef _ eq phase => rw [bad] at eq; cases eq; exact phase
    | taken _ eq _ => rw [bad] at eq; cases eq
  obtain ⟨u, el, rec, same, ctx, quiet, take⟩ := undefinedRun live cfg entry
  obtain ⟨_, _, _, _, _, _, _, _, _, mem, _⟩ :=
    ((_root_.IsaWitness.Std.Exception.Iesb.takeException_observed
      el rec z.regs._PC 0 u ctx quiet).2 _ _ take).2
  have before := undefinedMem H matched reach hit bad
  have after := mem.trans same.2.1
  obtain ⟨pa, write, tr, eq⟩ := reachUpdate H reach
  exact ⟨after, before, pa, write, tr, after.trans (before.trans eq)⟩

end CertiFFI.Card.Rules.Std.SveV1.Pattern
