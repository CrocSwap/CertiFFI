/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveCycleTrace
public import IsaWitness.Release.Export.SveV1.V.Retire
public import IsaWitness.Release.Export.SveV1.V.Controls
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Frame
import IsaWitness.Release.Export.SveV1.Step

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Exception.SvcDecode
open IsaWitness.Forms.Impl.Forms.Sve (bytePrograms)
set_option autoImplicit false
set_option maxRecDepth 16000
variable {real : Type} [SailReal real] {s f x final : State} {w : BitVec 32} {k : DeltaKey}
  {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}

theorem fetchFlags (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w) :
    (x.regs.PSTATE.N = s.regs.PSTATE.N ∧ x.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
         x.regs.PSTATE.C = s.regs.PSTATE.C ∧ x.regs.PSTATE.V = s.regs.PSTATE.V) := by
  rw [(fetchView H reach).1]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem selectedFrame (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& k.desc.mask = k.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ final.regs._PC = s.regs._PC + 4#64 ∧
    ∃ drawn f x, ReachExec s f x drawn w ∧ WordResult (inventory bytePrograms k) w x ∧
      ∃ t u, (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .ok () t ∧
        retireEvent t = .ok () u ∧ userEnd u = .ok () final ∧ CycleExecReady t ∧
        final.regs.gpr = t.regs.gpr ∧ final.regs._P = t.regs._P ∧ final.regs._Z = t.regs._Z ∧
        final.mem = t.mem ∧ final.tags = t.tags ∧ final.regs._FFR = t.regs._FFR ∧
        final.regs.SP_EL0 = t.regs.SP_EL0 ∧
        (x.regs.PSTATE.N = s.regs.PSTATE.N ∧ x.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
         x.regs.PSTATE.C = s.regs.PSTATE.C ∧ x.regs.PSTATE.V = s.regs.PSTATE.V) ∧
        (final.regs.PSTATE.N = t.regs.PSTATE.N ∧ final.regs.PSTATE.Z = t.regs.PSTATE.Z ∧
         final.regs.PSTATE.C = t.regs.PSTATE.C ∧ final.regs.PSTATE.V = t.regs.PSTATE.V) := by
  haveI := stepSupplier
  obtain ⟨obs, pc, drawn, f, x, t, u, reach, word, dec, pmu, done⟩ :=
    selectedRetire H matched aligned view hit ok user
  have live : CycleExecReady t := by
    cases (selectedAtReach (real := real) H matched reach hit).1.outcome with
    | normal _ eq ready => rw [dec] at eq; cases eq; exact ready
    | undef _ eq _ => rw [dec] at eq; cases eq
    | taken _ eq _ => rw [dec] at eq; cases eq
  obtain ⟨g, p, z, m, tags, ffr, sp, nzcv⟩ := retireBanks live pmu done
  exact ⟨obs, pc, drawn, f, x, reach, word, t, u, dec, pmu, done, live, g, p, z, m, tags,
    ffr, sp, fetchFlags H reach, nzcv⟩

end CertiFFI.Card.Rules.Std.SveV1
