/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryIndex

/-! Cut a recorded run at an actual cycle, retaining all later raw actions. -/
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Deploy.MemLink
set_option autoImplicit false

variable {O : OSContract} {real : Type} [SailReal real] {D : DeploymentConstraints O}
  {tidOf : Nat → O.Tid} {main : Nat} {seq : List RunStep} {ks : List O.K}
  {P : CycleProj} {x : RealRun} {k0 kS kf : O.K} {j n : Nat} {t : RunStep} {c : CycleObs}

theorem suffixRun (run : SeqRunKWith O real D tidOf (Recorded P x) main x k0 seq ks)
    (hj : seq[j]? = some t) (kind : t.kind = .cycle) (idx : cycleIdx seq j = n)
    (pre : t.pre = c.start) (hk : ks[j]? = some kS) :
    SeqRunKFromWith O real D tidOf (RecordedFrom P x n) main c.start kS
      (seq.drop j) (ks.drop j) := by
  obtain ⟨len, _, ⟨step, _, mem, regs⟩, _, thread, spawn, cycle, el⟩ := run
  have lt := (List.getElem?_eq_some_iff.mp hj).choose
  have first : (seq.drop j)[0]? = some t := by simpa only [List.getElem?_drop, Nat.add_zero] using hj
  have atRaw {i : Nat} {u : RunStep} (h : (seq.drop j)[i]? = some u) :
      seq[j + i]? = some u := by rwa [List.getElem?_drop] at h
  refine ⟨by rw [List.length_drop, List.length_drop]; omega,
    (records_cut hk).2.1, ⟨?_, ?_, ?_, ?_⟩,
    ⟨t, first, kind, congrArg (·.regs) pre⟩, fun _ _ h => thread _ _ (atRaw h),
    fun _ _ _ _ _ _ h => spawn _ _ _ _ _ _ (atRaw h), ?_, fun _ _ h => el _ _ (atRaw h)⟩
  · intro i u hu
    have act := step _ _ (atRaw hu)
    cases h : u.kind with
    | cycle =>
      rw [h] at act
      exact ⟨act.1, recorded_drop idx act.2⟩
    | atomic r w y sp =>
      rw [h] at act
      obtain ⟨⟨a, b, ha, hb, ev⟩, frame⟩ := act
      exact ⟨⟨a, b, by rwa [List.getElem?_drop],
        by rwa [List.getElem?_drop, ← Nat.add_assoc], ev⟩, frame⟩
  · intro u hu
    cases Option.some.inj (first.symm.trans hu)
    exact congrArg (·.mem) pre
  · intro i a b ha hb
    exact mem _ _ _ (atRaw ha) (atRaw hb)
  · intro i l a b ha hb il same gap
    refine regs _ _ _ _ (atRaw ha) (atRaw hb) (Nat.add_lt_add_left il _) same ?_
    intro m u lo hi h
    refine gap (m - j) u (by omega) (by omega) ?_
    rwa [List.getElem?_drop, Nat.add_sub_of_le (by omega)]
  · intro i u k hu hc ha
    rw [List.getElem?_drop] at ha ⊢
    exact cycle _ _ _ (atRaw hu) hc ha

/-- The cut selects a suffix of the original observations. Keep the last
raw record even if the last action is an environment update. -/
theorem suffixOutput (states : (threadStates seq main).map userSide = (x.states main).map userSide)
    (hk : ks[j]? = some kS) (last : ks.getLast? = some kf) (out : O.Output kf = x.output) :
    (threadStates (seq.drop j) main).map userSide <:+ (x.states main).map userSide ∧
    (ks.drop j).getLast? = some kf ∧ O.Output kf = x.output := by
  refine ⟨⟨(threadStates (seq.take j) main).map userSide, ?_⟩,
    (records_cut hk).2.2.trans last, out⟩
  rw [← List.map_append, states_split, states]

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
end
