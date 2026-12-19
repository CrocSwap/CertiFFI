/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferRaw
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EnvJoin

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open IsaWitness.Std (State)
open OSWitness.Standard OSWitness.Contract OSWitness.Machine OSWitness.Linux
open OSWitness.Deploy OSWitness.Deploy.MemLink
set_option autoImplicit false

/-- Only own actions count. Environment actions can occur anywhere. -/
@[expose] def OnlyCycles (main : Nat) (seq : List RunStep) (i0 i : Nat) : Prop :=
  ∀ j st, seq[j]? = some st → st.n = main → st.env = false →
    i0 ≤ ownIdx main seq j → ownIdx main seq j < i → st.kind = .cycle

/-- A resume carries the saved user view from the actual interrupt
state to the post-state. Both records are pinned to this raw action. -/
@[expose] def RestoredAt (O : OSContract) (real : Type) [Sail.SailReal real]
    (tid : O.Tid) (raw : List O.K) (F : VA → Prop) (j : Nat) (st : RunStep) : Prop :=
  st.kind ≠ .cycle ∧ ∃ k l t, raw[j]? = some k ∧ raw[j+1]? = some l ∧
    EntryStep real st.pre t ∧ O.Event st.pre t k tid (.resume st.post tid l) ∧
    ViewKept O F k (userSide t) l (userSide st.post)

/-- A prefix of cycles and direct restores. A block and later wake are
distinct raw actions and are outside this reduction. -/
@[expose] def RestoredPrefix (O : OSContract) (real : Type) [Sail.SailReal real]
    (tid : O.Tid) (raw : List O.K) (F : VA → Prop)
    (main : Nat) (seq : List RunStep) (i0 i : Nat) : Prop :=
  ∀ j st, seq[j]? = some st → st.n = main → st.env = false →
    i0 ≤ ownIdx main seq j → ownIdx main seq j < i →
    st.kind = .cycle ∨ RestoredAt O real tid raw F j st

/-- No cycle can be substituted for the own atomic action. -/
theorem no_cycle_at {main j : Nat} {seq : List RunStep} {st : RunStep}
    (hj : seq[j]? = some st) (hn : st.n = main) (he : st.env = false)
    (other : st.kind ≠ .cycle) :
    ∀ m u, seq[m]? = some u → u.n = main → u.env = false →
      ownIdx main seq m = ownIdx main seq j → u.kind ≠ .cycle := by
  intro m u hm n e idx
  have eq := ownIdx_unique hm n e hj hn he idx
  subst m
  cases Option.some.inj (hj.symm.trans hm)
  exact other

/-- Carry an instruction invariant across the own cycles and restores of a window.
The return state still needs the system and residency facts. Only the
instruction invariant can be dropped there. -/
theorem cycle_prefix {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {real : Type} [Sail.SailReal real] {D : DeploymentConstraints (linuxOS vvar vdso fa)}
    {tidOf : Nat → Nat} {main i0 : Nat} {x : RealRun} {s0 e : State} {kS : LinuxK}
    {seq : List RunStep} {raw vs : List LinuxK} {cyc : List RunStep → Nat → RunStep → Prop}
    {base pa pb ret : BitVec 64} {live : State → Prop} {F : VA → Prop}
    (run : SeqRunKFromWith (linuxOS vvar vdso fa) real D tidOf cyc main s0 kS seq raw)
    (view : SuffixViewAt (linuxOS vvar vdso fa) real D tidOf main x s0 kS seq raw vs)
    (prev : sufPrev main s0 seq i0 = some e)
    (initial : (CardEntryS base pa pb e ∧ ResidentX base pa pb e) ∧ live e)
    (step : ∀ i k a l j (st : RunStep), i0 ≤ i → InWindowS main s0 seq i0 ret (i+1) →
      sufPrev main s0 seq i = some a → SegEnds main s0 seq raw i k a l st.pre →
      EnvChain (linuxOS vvar vdso fa) D (tidOf main) k a l st.pre →
      seq[j]? = some st → st.n = main → st.env = false → ownIdx main seq j = i →
      (cyc seq j st ∨ RestoredAt (linuxOS vvar vdso fa) real (tidOf main) raw F j st) →
      st.pre.regs.PSTATE.EL = 0#2 → st.post.regs.PSTATE.EL = 0#2 →
      (CardEntryS base pa pb a ∧ ResidentX base pa pb a) → live a →
      (CardEntryS base pa pb st.post ∧ ResidentX base pa pb st.post) ∧
        (live st.post ∨ CardReturned ret st.post)) :
    ∀ i s, InWindowS main s0 seq i0 ret i → RestoredPrefix (linuxOS vvar vdso fa) real (tidOf main) raw F main seq i0 i →
      sufPrev main s0 seq i = some s → s.regs.PSTATE.EL = 0#2 →
      (CardEntryS base pa pb s ∧ ResidentX base pa pb s) ∧ (live s ∨ CardReturned ret s) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro s win cycles pos el
    rcases Nat.eq_or_lt_of_le win.1 with eq | lt
    · subst i
      cases Option.some.inj (prev.symm.trans pos)
      exact ⟨initial.1, .inl initial.2⟩
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨j, st, a, k, l, _, hj, hn, he, idx, post, ha, _, _, _, _, ends, chain, _⟩ :=
        EntryTransfer.prior_action run view pos el
      subst s
      have evidence : st.pre.regs.PSTATE.EL = 0#2 ∧
          (cyc seq j st ∨ RestoredAt (linuxOS vvar vdso fa) real (tidOf main) raw F j st) := by
        rcases cycles j st hj hn he (by omega) (by omega) with kind | restore
        · have act := run.2.2.1.1 j st hj
          rw [kind] at act
          exact ⟨(run.2.2.2.2.2.2.2 j st hj kind).1, .inl act.2⟩
        · refine ⟨?_, .inr restore⟩
          obtain ⟨_, _, _, _, _, _, enter, _⟩ := restore
          exact enter.2.1
      have pre := evidence.1
      have old : a.regs.PSTATE.EL = 0#2 := by rwa [envChain_regs chain] at pre
      have earlier : InWindowS main s0 seq i0 ret i :=
        ⟨by omega, fun m t lo hi => win.2 m t lo (by omega)⟩
      have shorter : RestoredPrefix (linuxOS vvar vdso fa) real (tidOf main) raw F main seq i0 i :=
        fun m t hm n o lo hi => cycles m t hm n o lo (by omega)
      obtain ⟨sys, body⟩ := ih i (by omega) a earlier shorter ha old
      exact step i k a l j st earlier.1 win ha ends chain hj hn he idx evidence.2 pre el sys
        (body.resolve_right (win.2 i a earlier.1 (by omega) ha))

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
end
