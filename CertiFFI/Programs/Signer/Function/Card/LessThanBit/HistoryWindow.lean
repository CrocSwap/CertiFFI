/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryIndex
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SuffixViewAt

/-! Exact own-step and kernel positions of the signer's suffix windows. -/
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open OSWitness.Contract OSWitness.Deploy OSWitness.Machine OSWitness.Standard
open IsaWitness.Std (State)
set_option autoImplicit false

variable {main i j : Nat} {seq : List RunStep} {st : RunStep}
  {K : Type} {ks : List K} {ka kb : K}

theorem ownIdx_next (h : seq[j]? = some st) (hn : st.n = main) (he : st.env = false) :
    ownIdx main seq (j + 1) = ownIdx main seq j + 1 := by
  simp only [ownIdx, List.take_add_one, h, List.filter_append, List.length_append]
  simp [hn, he]

private theorem ownIdx_lt (h : seq[j]? = some st) (hn : st.n = main) (he : st.env = false)
    (lt : j < i) : ownIdx main seq j < ownIdx main seq i := by
  have t := ownIdx_add main seq (j + 1) (i - (j + 1))
  rw [Nat.add_sub_of_le lt, ownIdx_next h hn he] at t
  omega

/-- An own step is determined by its ordinal, including when its state
is indistinguishable from that of another step. -/
theorem ownIdx_unique {u : RunStep}
    (h : seq[j]? = some st) (hn : st.n = main) (he : st.env = false)
    (g : seq[i]? = some u) (gn : u.n = main) (ge : u.env = false)
    (eq : ownIdx main seq j = ownIdx main seq i) : j = i :=
  Nat.le_antisymm (Nat.le_of_not_lt fun lt => Nat.ne_of_lt (ownIdx_lt g gn ge lt) eq.symm)
    (Nat.le_of_not_lt fun lt => Nat.ne_of_lt (ownIdx_lt h hn he lt) eq)

theorem segStart_unique (ha : SegStart main seq ks i ka) (hb : SegStart main seq ks i kb) :
    ka = kb := by
  rcases ha with ⟨rfl, a⟩ | ⟨j, st, h, hn, he, rfl, a⟩
  · rcases hb with ⟨_, b⟩ | ⟨_, _, _, _, _, eq, _⟩
    · exact Option.some.inj (a.symm.trans b)
    · omega
  · rcases hb with ⟨eq, _⟩ | ⟨m, u, g, gn, ge, eq, b⟩
    · omega
    · have := ownIdx_unique g gn ge h hn he (Nat.succ.inj eq)
      subst m
      exact Option.some.inj (a.symm.trans b)

theorem post_at_ownIdx (h : seq[j]? = some st) (hn : st.n = main) (he : st.env = false) :
    (threadStates seq main)[ownIdx main seq j]? = some st.post := by
  have hd : seq.drop j = st :: seq.drop (j + 1) := by
    rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp h).choose]
    rw [(List.getElem?_eq_some_iff.mp h).choose_spec]
  have len : (threadStates (seq.take j) main).length = ownIdx main seq j := by
    simp only [threadStates, ownIdx, List.length_map]
  rw [← states_split main seq j, List.getElem?_append_right (Nat.le_of_eq len), len, Nat.sub_self, hd]
  simp [threadStates, hn, he]

private theorem ownIdx_env {m : Nat} (h : EnvSeg seq m j) :
    ownIdx main seq j = ownIdx main seq m := by
  have le := h.1
  have he : EnvSeg (seq.drop m) 0 (j - m) := by
    refine ⟨Nat.zero_le _, ?_⟩
    intro l u _ lt hu
    rw [List.getElem?_drop] at hu
    exact h.2 (m + l) u (by omega) (by omega) hu
  have t := ownIdx_add main seq m (j - m)
  rwa [Nat.add_sub_of_le le, ownIdx_of_envSeg main _ _ he, Nat.add_zero] at t

variable {s0 a b : State}

/-- Both alternatives of SegEnds have the same meaning at the projected
index. The state before the environment is the previous own post (or
the initial state). The other endpoint is the next own pre-state. -/
theorem segEnds_positions (hn : ∀ (m : Nat) (t : RunStep), seq[m]? = some t → t.n = main)
    (ends : SegEnds main s0 seq ks i ka a kb b) :
    SegStart main seq ks i ka ∧ sufPrev main s0 seq i = some a ∧
    ∃ m t, seq[m]? = some t ∧ t.env = false ∧ ownIdx main seq m = i ∧
      ks[m]? = some kb ∧ b = t.pre := by
  rcases ends with ⟨rfl, hk, rfl, m, t, env, h, he, hk', rfl⟩ |
      ⟨p, m, u, t, env, g, ge, h, he, rfl, hk, rfl, hk', rfl⟩
  · exact ⟨.inl ⟨rfl, hk⟩, rfl, m, t, h, he, ownIdx_of_envSeg main _ _ env, hk', rfl⟩
  · have eq : ownIdx main seq m = ownIdx main seq p + 1 :=
      (ownIdx_env env).trans (ownIdx_next g (hn _ _ g) ge)
    refine ⟨.inr ⟨p, u, g, hn _ _ g, ge, eq.symm, hk⟩, ?_, m, t, h, he, rfl, hk', rfl⟩
    rw [eq, sufPrev]
    exact post_at_ownIdx g (hn _ _ g) ge

variable {O : OSContract} {real : Type} [Sail.SailReal real]
  {D : DeploymentConstraints O} {tidOf : Nat → O.Tid} {x : RealRun}
  {kS k k' : O.K} {raw vs : List O.K}

/-- Every raw segment start agrees with the projected record, including
at index zero. -/
theorem segStart_record (hv : SuffixViewAt O real D tidOf main x s0 kS seq raw vs)
    (start : SegStart main seq raw i k) : vs[i]? = some k := by
  obtain ⟨_, h0, _, first, atView, _⟩ := hv
  rcases start with ⟨rfl, h⟩ | ⟨m, u, h, hn, he, rfl, hk⟩
  · exact first.trans (h0.symm.trans h)
  · obtain ⟨j, t, g, gn, ge, _, eq, hr⟩ := atView _ _ (post_at_ownIdx h hn he)
    have := ownIdx_unique g gn ge h hn he eq
    subst j
    exact hr.trans hk

/-- Recover the chain for *any* raw segment satisfying SegEnds. The
existential decomposition returned by the view must end at the same
own step and therefore at exactly the same pre-state and record. -/
theorem segEnds_chain (hn : ∀ (m : Nat) (t : RunStep), seq[m]? = some t → t.n = main)
    (hv : SuffixViewAt O real D tidOf main x s0 kS seq raw vs)
    (ends : SegEnds main s0 seq raw i k a k' b) :
    EnvChain O D (tidOf main) k a k' b := by
  obtain ⟨hs, ha, m, t, h, he, rfl, hk, rfl⟩ := segEnds_positions hn ends
  have hb := post_at_ownIdx h (hn _ _ h) he
  have hka := segStart_record hv hs
  obtain ⟨_, _, hl, _, _, step, _⟩ := hv
  have hp : ∀ i, sufPrev main s0 seq i = (s0 :: threadStates seq main)[i]? := by
    intro i
    cases i <;> rfl
  rw [hp] at ha
  have lt := (List.getElem?_eq_some_iff.mp hb).choose
  have hnext : ownIdx main seq m + 1 < vs.length := by omega
  obtain ⟨kp, p, chain, seg, _⟩ :=
    step _ _ _ _ _ ha hb hka (List.getElem?_eq_some_iff.mpr ⟨hnext, rfl⟩)
  obtain ⟨_, _, j, u, g, ge, eq, hg, rfl⟩ := segEnds_positions hn seg
  have := ownIdx_unique g (hn _ _ g) ge h (hn _ _ h) he eq
  subst j
  cases Option.some.inj (g.symm.trans h)
  cases Option.some.inj (hg.symm.trans hk)
  exact chain

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
end
