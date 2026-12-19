/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveCycleTrace
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle
public import IsaWitness.Release.Export.SveV1.V.Controls
public import IsaWitness.Release.Export.SveV1.V.Retire
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.HalfA4

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Exception.SvcDecode
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 18000
attribute [local instance] stepSupplier

variable {s f x t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
  {w : BitVec 32} {k : DeltaKey} {drawn : __InstrEnc × BitVec 32}

theorem stageEntry (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w) :
    (∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) ∧
      x.mem = applyUpdate c.ee s.mem u) ∧
    x.regs.gpr = s.regs.gpr ∧ x.regs._P = s.regs._P ∧ x.regs._Z = s.regs._Z := by
  obtain ⟨_, _, g, _, z, p, _⟩ := fetchView H reach
  exact ⟨reachUpdate H reach, g, p, z⟩

theorem registerReadOnly {real : Type} [SailReal real] (H : FetchHyp s c acc)
    (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (reg : RegisterKey k) (hit : w &&& k.desc.mask = k.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    ∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) ∧
      t.mem = applyUpdate c.ee s.mem u := by
  obtain ⟨_, _, drawn, f, x, a, b, reach, _, ran, pmu, done⟩ :=
    selectedRetire H matched aligned view hit ok user
  obtain ⟨chip, enc⟩ := reachedMatch H matched reach
  obtain ⟨pa, u, trans, update⟩ := reachUpdate H reach
  have post := (selectedAtReach (real := real) H matched reach hit).1
  have log := (registerFrameLog (real := real) reg hit ((reachedReady H reach).1 k)
    (reachedPhase H reach).1 enc chip).2.1
  rw [ran] at log
  cases post.outcome with
  | undef _ eq _ | taken _ eq _ => rw [ran] at eq; cases eq
  | normal _ eq live =>
    rw [ran] at eq
    cases eq
    obtain ⟨_, _, _, mem, _⟩ := retireBanks live pmu done
    exact ⟨pa, u, trans, mem.trans (Eq.trans log update)⟩

end CertiFFI.Card.Execution.Std.SveV1
