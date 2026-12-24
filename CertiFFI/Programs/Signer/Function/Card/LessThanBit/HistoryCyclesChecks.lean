/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryCycles

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open CertiFFI.Card.Interrupt.Entry (CardReturned)
open OSWitness.Deploy OSWitness.Deploy.MemLink OSWitness.Linux
open OSWitness.Contract OSWitness.Machine OSWitness.Standard
open IsaWitness.Std (State)
set_option autoImplicit false

/-- A leading environment action has the same ordinal as the cycle.
A subsequent own atomic action breaks coverage only once included. -/
example (s : State) :
    let kind := StepKind.atomic (fun _ => False) (fun _ => False) (fun _ => False) none
    let env : RunStep := ⟨0, true, kind, s, s⟩
    let act : RunStep := ⟨0, false, .cycle, s, s⟩
    let stop : RunStep := ⟨0, false, kind, s, s⟩
    let seq := [env, act, stop]
    ownIdx 0 seq 0 = ownIdx 0 seq 1 ∧ OnlyCycles 0 seq 0 1 ∧ ¬ OnlyCycles 0 seq 0 2 := by
  intro kind env act stop seq
  refine ⟨rfl, ?_, fun h => ?_⟩
  · intro j st hj hn he lo hi
    match j with
    | 0 => cases hj; cases he
    | 1 => cases hj; rfl
    | 2 => exact absurd hi (Nat.lt_irrefl 1)
    | _ + 3 => contradiction
  · have bad := h 2 stop rfl rfl rfl (Nat.zero_le _) (Nat.lt_succ_self 1)
    cases bad

/-- The final instruction address is excluded by the actual entry guard. -/
example {a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb : BitVec 64}
    {img : CertiFFI.Card.Rules.Std.UserView.Abi.Image} {s : State}
    (entry : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s)) :
    ret ≠ base + 136#64 :=
  fun eq => entry.retLine ⟨34, by decide, eq⟩

/-- The return itself is within scope. Any later index is outside. -/
example {seq : List RunStep} {main i0 i m : Nat} {ret : BitVec 64} {s0 t : State}
    (win : InWindowS main s0 seq i0 ret i) (pos : sufPrev main s0 seq i = some t)
    (done : CardReturned ret t) (lt : i < m) : ¬ InWindowS main s0 seq i0 ret m :=
  fun later => later.2 i t win.1 lt pos done

section
variable {O : OSContract} {real : Type} [Sail.SailReal real]
    {tid : O.Tid} {k l : O.K} {st : RunStep}

/-- A wake cannot substitute for a direct restore. -/
example (wake : st.pre.regs.PSTATE.EL ≠ 0#2) : ¬ DirectResume O real tid k l st := by
  rintro ⟨_, _, enter, _⟩
  exact wake enter.2.1

example (bad : ∀ t, EntryStep real st.pre t →
      ¬ O.Event st.pre t k tid (.resume st.post tid l)) :
    ¬ DirectResume O real tid k l st := by
  rintro ⟨_, t, enter, event⟩
  exact bad t enter event

/-- A wake returning to EL0 cannot erase a preceding blocked state. -/
example {seq : List RunStep} {main i0 i m : Nat} {s0 t : State}
    (lo : i0 ≤ m) (hi : m < i) (pos : sufPrev main s0 seq m = some t)
    (blocked : t.regs.PSTATE.EL ≠ 0#2) : ¬ EL0Prefix main s0 seq i0 i :=
  fun prefixOK => blocked (prefixOK m t lo hi pos)
end

/-- Every former cycle-only prefix satisfies the EL0 guard. -/
example {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {real : Type} [Sail.SailReal real] {D : DeploymentConstraints (linuxOS vvar vdso fa)}
    {tidOf : Nat → Nat} {main i0 : Nat} {x : RealRun} {s0 e : State} {kS : LinuxK}
    {seq : List RunStep} {raw vs : List LinuxK} {cyc : List RunStep → Nat → RunStep → Prop}
    {i : Nat}
    (run : SeqRunKFromWith (linuxOS vvar vdso fa) real D tidOf cyc main s0 kS seq raw)
    (view : SuffixViewAt (linuxOS vvar vdso fa) real D tidOf main x s0 kS seq raw vs)
    (prev : sufPrev main s0 seq i0 = some e)
    (el : e.regs.PSTATE.EL = 0#2) (cycles : OnlyCycles main seq i0 i) :
    EL0Prefix main s0 seq i0 i := by
  intro m s lo hi pos
  rcases Nat.eq_or_lt_of_le lo with eq | lt
  · subst m
    cases Option.some.inj (prev.symm.trans pos)
    exact el
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨j, st, hj, hn, he, rfl, idx, _⟩ := view.2.2.2.2.1 m s pos
    exact (run.2.2.2.2.2.2.2 j st hj (cycles j st hj hn he (by omega) (by omega))).2

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
