/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRun

/-!
# `Cycle.Export.EntryToReturn`: the M1b entry-to-return theorem (Doug D1746)

Proves the statement `Cycle.EntryToReturn` (`Cycle/Interface/ProgramRun.lean`): per-PC step facts
over a code region, with a rank of (PC, state) that every in-region step decreases, chain from an
invariant state in the region into a run of `.instr` cycles ending at `ret` with the return
invariant. Strong induction on the rank; no cycle facts beyond `StepFacts` are used.
-/

public section
open IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Std.Cycle.InstrRun
open IsaWitness.Std
namespace CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

theorem entryToReturn : EntryToReturn := by
  intro real _ inv I inRegion rank ret s hsf
  suffices h : ∀ n (s : State), rank s.regs._PC s = n → inRegion s.regs._PC → I s.regs._PC s →
      ∃ k t, InstrRun real inv k s t ∧ t.regs._PC = ret ∧ I ret t from
    fun hreg hI => h _ s rfl hreg hI
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro s hn hreg hI
    obtain ⟨t, hc, hIt, hor⟩ := hsf _ s hreg rfl hI
    rcases hor with hret | ⟨hreg', hlt⟩
    · exact ⟨1, t, .step hc (.zero t), hret, hret ▸ hIt⟩
    · obtain ⟨k, t', hrun, hpc, hI'⟩ := ih _ (hn ▸ hlt) t rfl hreg' hIt
      exact ⟨k + 1, t', .step hc hrun, hpc, hI'⟩

end CertiFFI.Card.Rules.Std.Cycle
