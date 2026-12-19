/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryPrefix
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryRun
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistorySuffix

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Deploy.MemLink
open OSWitness.Standard
set_option autoImplicit false

variable {O : OSContract} {real : Type} [SailReal real] {D : DeploymentConstraints O}
  {tidOf : Nat → O.Tid} {main j n : Nat} {seq : List RunStep} {ks : List O.K}
  {x : RealRun} {k0 kS kf : O.K} {t : RunStep} {c : CycleObs} {P : CycleProj}

/-- Project both sides of the same observed cycle before any card-body
reasoning. The raw kernel and state joins are independent checks. -/
theorem views_at_cycle
    (launch : LaunchK O tidOf main x k0)
    (run : SeqRunKWith O real D tidOf (Recorded P x) main x k0 seq ks)
    (sail : ∀ i st, Recorded P x seq i st → SailCycleV42 real st.pre st.post)
    (states : (threadStates seq main).map userSide = (x.states main).map userSide)
    (last : ks.getLast? = some kf) (out : O.Output kf = x.output)
    (hj : seq[j]? = some t) (kind : t.kind = .cycle) (idx : cycleIdx seq j = n)
    (obs : P.obs x n = some c) (hk : ks[j]? = some kS)
    (cut : SegStart main (seq.take j) (ks.take (j + 1)) (ownIdx main seq j) kS)
    (endpoint : prevState x main (threadStates (seq.take j) main)
      (threadStates (seq.take j) main).length = some c.start) :
    ∃ kp vs,
      PrefixView O real D tidOf main x c.start k0 (threadStates (seq.take j) main) kp ∧
      kp.getLast? = some kS ∧
      (threadStates (seq.take j) main).length + (threadStates (seq.drop j) main).length =
        (x.states main).length ∧
      SeqRunKFromWith O real D tidOf (RecordedFrom P x n) main c.start kS
        (seq.drop j) (ks.drop j) ∧
      SuffixViewAt O real D tidOf main x c.start kS (seq.drop j) (ks.drop j) vs ∧
      (ks.drop j).getLast? = some kf ∧ O.Output kf = x.output := by
  have action := run.2.2.1.1 _ _ hj
  rw [kind] at action
  obtain ⟨d, hd, pre, _⟩ := action.2
  rw [idx, obs] at hd
  cases hd
  obtain ⟨ws, view, pos⟩ := wholeView launch run sail states last out
  obtain ⟨hp, join, len⟩ := prefixView view run.2.1 pos cut endpoint
  have suffix := suffixRun run hj kind idx (c := c) pre hk
  obtain ⟨proj, final, output⟩ := suffixOutput (O := O) states hk last out
  have after : ∀ i st, RecordedFrom P x n (seq.drop j) i st → SailCycleV42 real st.pre st.post := by
    rintro i st ⟨d, hd, a, b⟩
    exact sail (j + i) st ⟨d, by rwa [cycleIdx_add, idx], a, b⟩
  obtain ⟨vs, hv⟩ := suffixView suffix after proj final output
  exact ⟨_, vs, hp, join, len, suffix, hv, final, output⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
end
