/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.C.Pattern.Memory
public import IsaWitness.ModelIface.Step.Export.SveV1.M
import IsaWitness.Release.Export.SveV1.Step

open IsaWitness.Std.SveV1 (reachUpdate selectedException takenIdle)
open IsaWitness.Std.SveV1.Pattern (takenAt undefinedMemory)
public section
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1 IsaWitness.Std.SveV1.Pattern
namespace CertiFFI.Card.Rules.Std.SveV1.Pattern
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Cycle IsaWitness.Std.UserView Exception.SvcDecode
open IsaWitness.Std.Translate Exception
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 18000
variable {real : Type} [SailReal real] {s t : State} {w : BitVec 32} {k : DeltaKey}
  {c : Translate.Cfg} {acc : AccessDescriptor}

theorem syndrome (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (hit : w &&& k.desc.mask = k.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (obs : cycleA64Word s = some w) (above : t.regs.PSTATE.EL ≠ EL0)
    {pa : Nat} {u : Option LeafUpdate}
    (translated : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, u))
    (changed : t.mem ≠ applyUpdate c.ee s.mem u) :
    let el := t.regs.PSTATE.EL
    (el = EL1 ∨ el = EL2) ∧ t.regs.bank_BitVec_64 (elrOf el) = s.regs._PC ∧
    ∃ drawn f x z va a, ReachExec s f x drawn w ∧ x.mem = applyUpdate c.ee s.mem u ∧
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User (.Error_ExceptionTaken ())) z ∧ userEnd z = .ok () t ∧
      SveAbortTrace va a (Register.SEE.set k.desc.see x.regs) z ∧ t.mem = z.mem ∧
      ∃ (before : State) (rec : ExceptionRecord) (q : EntryQ) (d : EntryDraws),
        rec.exceptype = .Exception_DataAbort ∧
        AArch64_TakeException el rec s.regs._PC 0 before =
          .error (.User (.Error_ExceptionTaken ())) z ∧
        q.Reads el rec 0 before ∧ t.regs._PC = q.pc ∧
        t.regs.bank_BitVec_64 (esrOf el) = esrValue q rec ∧
        t.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d := by
  obtain ⟨drawn, f, x, z, reach, paths⟩ := selectedException H matched hit ok obs above
  obtain ⟨_, _, tr, update⟩ := reachUpdate H reach
  rw [translated] at tr
  cases tr
  rcases paths with ⟨bad, entry⟩ | ⟨bad, done⟩
  · obtain ⟨mem, same, _⟩ := undefinedMemory H matched reach hit bad entry
    exact (changed (mem.trans (same.trans update))).elim
  have idle := takenIdle H matched reach hit bad
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, mem, _⟩ := endControls idle done
  obtain ⟨branch, _, _, _, _, _, _, fault⟩ := takenAt H matched reach hit bad
  obtain ⟨va, a, trace⟩ := fault (fun eq => changed (mem.trans (eq.trans update)))
  have hook : AbortEntry (Register.SEE.set k.desc.see x.regs) z := by
    obtain ⟨fault, _, hook, before, rec, el, _, _, _, _, rest⟩ := trace
    exact ⟨fault, hook, before, rec, el, rest⟩
  obtain ⟨level, _, addr, before, rec, q, d, kind, _, take, rest⟩ :=
    abortEndSyndrome hook idle branch done
  have pc : (Register.SEE.set k.desc.see x.regs)._PC = s.regs._PC := (fetchView H reach).2.1
  rw [pc] at addr take
  exact ⟨level, addr, drawn, f, x, z, va, a, reach, update, bad, done, trace, mem,
    before, rec, q, d, kind, take, rest⟩

end CertiFFI.Card.Rules.Std.SveV1.Pattern
