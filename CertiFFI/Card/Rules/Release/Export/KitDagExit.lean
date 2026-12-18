/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitDagLine

/-!
# `Release.Export.KitDagExit`: forward-branch bodies with several exits (Cards 2 gap 8)

Doug D2034, Cards 2 Plan 1 (example slice 1 leaves at `ret` and, by a taken `b.cond`, at the
next segment's first word). `KitDagLine.dag_entryToReturn` lets a body leave only to `ret` with
`Fin`. Here the card gives a FIXED, FINITE exit list `exits` of pairs (exit PC, state predicate)
(reviewer-3 (a), (b): never "any PC outside the region"; every exit carries a state predicate,
e.g. `ret` with `Fin` and `base + 4 n` with the fall-through facts the next segment assumes).
Each body step from index `k` lands at a later index `j` (`k < j < n`) with `Inv j`, or at an
exit's PC with that exit's predicate (reviewer-2: `Exit p t`). The per-step obligations are
otherwise those of `dag_entryToReturn` (reviewer-3 (c)).

* `ExitAt exits p t`: `t` is at exit PC `p` with that exit's predicate.
* `dag_entryToExit`: from index 0 with `Inv 0` and the oracle `Q`, a run reaches some exit PC
  `p` with `ExitAt exits p t` and `Q t`.
* `dag_entryToExit_single`: the case `exits = [(ret, Fin)]` (reviewer-3 (d)).
-/

@[expose] public section
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Std.Cycle.RunG
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false

/-- `t` is at the exit PC `p` with the predicate the card gives that exit. -/
def ExitAt (exits : List (BitVec 64 × (State → Prop))) (p : BitVec 64) (t : State) : Prop :=
  ∃ e ∈ exits, e.1 = p ∧ e.2 t

/-- **Forward-branch entry to an exit.** Each body step from index `k` (with `Inv k` and the
oracle `Q`) exists (`hprog`) and lands at a later index `j < n` with `Inv j`, or at an exit with
its predicate (`hstep`); steps keep `Q`. From index 0 with `Inv 0` and `Q`, a run reaches an exit
PC `p` with `ExitAt exits p t` and `Q t`. -/
theorem dag_entryToExit (step : State → State → Prop) (base : BitVec 64) (n : Nat)
    (exits : List (BitVec 64 × (State → Prop))) (Inv : Nat → State → Prop) (Q : State → Prop)
    (hn0 : 0 < n)
    (hstep : ∀ k s t, k < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t →
        (∃ j, k < j ∧ j < n ∧ t.regs._PC = base + BitVec.ofNat 64 (4 * j) ∧ Inv j t) ∨
          ExitAt exits t.regs._PC t)
    (hprog : ∀ k s, k < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s → Q s →
      ∃ t, step s t)
    (hkeep : OracleKeptG step Q)
    (s : State) (hpc : s.regs._PC = base) (h0 : Inv 0 s) (hq : Q s) :
    ∃ m t p, RunG step m s t ∧ t.regs._PC = p ∧ ExitAt exits p t ∧ Q t := by
  have key : ∀ r k s, n - k = r → k < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) →
      Inv k s → Q s → ∃ m t p, RunG step m s t ∧ t.regs._PC = p ∧ ExitAt exits p t ∧ Q t := by
    intro r
    induction r using Nat.strongRecOn with
    | _ r ih =>
      intro k s hr hk hpk hik hqs
      obtain ⟨t, hst⟩ := hprog k s hk hpk hik hqs
      have hqt := hkeep s t hst hqs
      rcases hstep k s t hk hpk hik hst with ⟨j, hkj, hj, hpj, hij⟩ | hx
      · obtain ⟨m, u, p, hrun, hpu, hxu, hqu⟩ := ih (n - j) (by omega) j t rfl hj hpj hij hqt
        exact ⟨m + 1, u, p, RunG.succ hst hrun, hpu, hxu, hqu⟩
      · exact ⟨1, t, t.regs._PC, RunG.succ hst (RunG.zero t), rfl, hx, hqt⟩
  exact key (n - 0) 0 s rfl hn0 (by simp [hpc]) h0 hq

/-- **One exit** (`exits = [(ret, Fin)]`): `dag_entryToExit` gives `dag_entryToReturn`'s
conclusion from its forward premise. -/
theorem dag_entryToExit_single (step : State → State → Prop) (base ret : BitVec 64) (n : Nat)
    (Inv : Nat → State → Prop) (Fin : State → Prop) (Q : State → Prop) (hn0 : 0 < n)
    (hstep : ∀ k s t, k < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t →
        (∃ j, k < j ∧ j < n ∧ t.regs._PC = base + BitVec.ofNat 64 (4 * j) ∧ Inv j t) ∨
          (t.regs._PC = ret ∧ Fin t))
    (hprog : ∀ k s, k < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s → Q s →
      ∃ t, step s t)
    (hkeep : OracleKeptG step Q)
    (s : State) (hpc : s.regs._PC = base) (h0 : Inv 0 s) (hq : Q s) :
    ∃ m t, RunG step m s t ∧ t.regs._PC = ret ∧ Fin t ∧ Q t := by
  obtain ⟨m, t, p, hrun, hp, ⟨e, he, hep, het⟩, hqt⟩ :=
    dag_entryToExit step base n [(ret, Fin)] Inv Q hn0
      (fun k s t hk hpk hik hst => (hstep k s t hk hpk hik hst).imp id
        (fun ⟨hr, hf⟩ => ⟨(ret, Fin), List.mem_singleton_self _, hr.symm, hf⟩))
      hprog hkeep s hpc h0 hq
  rw [List.mem_singleton] at he
  subst he
  exact ⟨m, t, hrun, hp.trans hep.symm, het, hqt⟩

end CertiFFI.Card.Rules.Release.Export.SvebM1b
