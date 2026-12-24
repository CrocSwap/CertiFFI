/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferRaw
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EnvJoin

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open CertiFFI.Card.Interrupt.Entry (CardReturned)
open IsaWitness.Std (State)
open OSWitness.Standard OSWitness.Contract OSWitness.Machine OSWitness.Linux
open OSWitness.Deploy OSWitness.Deploy.MemLink
set_option autoImplicit false

/-- Only own actions count. Environment actions can occur anywhere. -/
@[expose] def OnlyCycles (main : Nat) (seq : List RunStep) (i0 i : Nat) : Prop :=
  ∀ j st, seq[j]? = some st → st.n = main → st.env = false →
    i0 ≤ ownIdx main seq j → ownIdx main seq j < i → st.kind = .cycle

/-- Each projected state before the current one is EL0. An intermediate
block breaks this condition even if a later wake returns to EL0. -/
@[expose] def EL0Prefix (main : Nat) (s0 : State) (seq : List RunStep) (i0 i : Nat) : Prop :=
  ∀ m s, i0 ≤ m → m < i → sufPrev main s0 seq m = some s → s.regs.PSTATE.EL = 0#2

/-- Keep the interrupt and its resume event together. The caller instantiates
both kernel records from the actual positions j and j+1. -/
@[expose] def DirectResume (O : OSContract) (real : Type) [Sail.SailReal real]
    (tid : O.Tid) (k l : O.K) (st : RunStep) : Prop :=
  st.kind ≠ .cycle ∧ ∃ t, EntryStep real st.pre t ∧ O.Event st.pre t k tid (.resume st.post tid l)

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
    {base pa pb ret : BitVec 64} {live : LinuxK → State → Prop}
    (run : SeqRunKFromWith (linuxOS vvar vdso fa) real D tidOf cyc main s0 kS seq raw)
    (view : SuffixViewAt (linuxOS vvar vdso fa) real D tidOf main x s0 kS seq raw vs)
    (prev : sufPrev main s0 seq i0 = some e)
    (initial : (CardEntryS base pa pb e ∧ ResidentX base pa pb e) ∧
      ∀ k, SegStart main seq raw i0 k → live k e)
    (step : ∀ i k a l b j (st : RunStep), i0 ≤ i → InWindowS main s0 seq i0 ret (i+1) →
      sufPrev main s0 seq i = some a → SegEnds main s0 seq raw i k a l st.pre →
      EnvChain (linuxOS vvar vdso fa) D (tidOf main) k a l st.pre →
      seq[j]? = some st → st.n = main → st.env = false → ownIdx main seq j = i →
      raw[j]? = some l → raw[j+1]? = some b →
      ((cyc seq j st ∧ b = l) ∨ DirectResume (linuxOS vvar vdso fa) real (tidOf main) l b st) →
      st.pre.regs.PSTATE.EL = 0#2 → st.post.regs.PSTATE.EL = 0#2 →
      (CardEntryS base pa pb a ∧ ResidentX base pa pb a) → live k a →
      (CardEntryS base pa pb st.post ∧ ResidentX base pa pb st.post) ∧
        (live b st.post ∨ CardReturned ret st.post)) :
    ∀ i s, InWindowS main s0 seq i0 ret i → EL0Prefix main s0 seq i0 i →
      sufPrev main s0 seq i = some s → s.regs.PSTATE.EL = 0#2 →
      (CardEntryS base pa pb s ∧ ResidentX base pa pb s) ∧
        (∀ k, SegStart main seq raw i k → live k s ∨ CardReturned ret s) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro s win levels pos el
    rcases Nat.eq_or_lt_of_le win.1 with eq | lt
    · subst i
      cases Option.some.inj (prev.symm.trans pos)
      exact ⟨initial.1, fun k hk => .inl (initial.2 k hk)⟩
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨j, st, a, k, l, b, hj, hn, he, idx, post, ha, _, hl, hb, _, ends, chain, act⟩ :=
        EntryTransfer.prior_action run view pos el
      subst s
      have old := levels i a (by omega) (by omega) ha
      have pre : st.pre.regs.PSTATE.EL = 0#2 := by
        obtain ⟨_, regs⟩ := envChain_regs chain
        rw [regs]; exact old
      have action : (cyc seq j st ∧ b = l) ∨
          DirectResume (linuxOS vvar vdso fa) real (tidOf main) l b st := by
        rcases act with ⟨_, cycle, _, same⟩ | ⟨kernel | ⟨wake, _⟩, _⟩
        · exact .inl ⟨cycle, same⟩
        · obtain ⟨_, _, _, _, _, atomic, t, enter, result, _⟩ := kernel
          rcases result with event | ⟨_, same⟩
          · rw [hn] at event
            exact .inr ⟨(by rw [atomic]; intro bad; cases bad), t, enter, event⟩
          · exact absurd (same ▸ el) enter.2.2
        · obtain ⟨_, _, _, _, _, above, _⟩ := wake
          exact absurd pre above
      have earlier : InWindowS main s0 seq i0 ret i :=
        ⟨by omega, fun m t lo hi => win.2 m t lo (by omega)⟩
      have shorter : EL0Prefix main s0 seq i0 i :=
        fun m t lo hi hm => levels m t lo (by omega) hm
      obtain ⟨sys, body⟩ := ih i (by omega) a earlier shorter ha old
      have active := (body k (segEnds_positions run.2.2.2.2.1 ends).1).resolve_right
        (win.2 i a earlier.1 (by omega) ha)
      have next := step i k a l b j st earlier.1 win ha ends chain hj hn he idx hl hb action pre el sys active
      have atPost : SegStart main seq raw (i+1) b := .inr ⟨j, st, hj, hn, he, by rw [idx], hb⟩
      refine ⟨next.1, ?_⟩
      intro c hc
      rw [segStart_unique hc atPost]
      exact next.2

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
end
