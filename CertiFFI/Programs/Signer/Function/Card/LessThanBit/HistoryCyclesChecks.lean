/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryCycles

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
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

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
