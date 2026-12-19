/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Controls
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SignerV2FilterProofs
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.FilterFacts
public import OSWitness.Linux.OSDefs
import CertiFFI.Programs.Signer.Function.Card.T3N.KernelDefs

/- D2629. Dispatch and the process fields of completed syscall rows.
Block, restart, delivery and wake are separate OS transitions. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.SignerProcessFrame
open OSWitness.Linux OSWitness.Contract OSWitness.Machine
open CertiFFI.Deploy SignerV1Filter
set_option autoImplicit false

private def Frame (k l : LinuxK) : Prop :=
  l.threads = k.threads ∧ l.seccompFilters = k.seccompFilters ∧
  l.seccompStrict = k.seccompStrict

private theorem write {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u : UserSide}
    (h : writeRow i (.done e u)) : Frame i.k e.k' := by
  rcases h with ⟨_, _, eq, _, _, _, post⟩ | ⟨_, eq⟩ | ⟨_, _, eq⟩ <;> cases eq
  split at post
  · obtain ⟨d, _, _, _, _, w⟩ := post
    split at w
    · rw [w.2]
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, _, _, eq⟩ := w
      rw [eq]
      exact ⟨rfl, rfl, rfl⟩
  · rcases post.2 with eq | ⟨_, _, eq, _⟩ <;> rw [eq] <;> exact ⟨rfl, rfl, rfl⟩

private theorem futex {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u : UserSide}
    (h : futexRow i (.done e u)) : Frame i.k e.k' := by
  unfold futexRow at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, eq, quiet, _⟩ := h
    cases eq
    rw [quiet.2.2.1]
    exact ⟨rfl, rfl, rfl⟩
  split at h
  · rcases h with ⟨eq, _⟩ | ⟨_, _, eq⟩ | ⟨_, _, eq, quiet, _⟩ <;> cases eq
    rw [quiet.2.2.1]
    exact ⟨rfl, rfl, rfl⟩
  split at h
  · obtain ⟨_, _, eq, _, _, _, ⟨_, hw, _⟩, _⟩ := h
    cases eq
    rw [hw]
    exact ⟨rfl, rfl, rfl⟩
  rcases h with ⟨_, eq⟩ | ⟨_, _, eq⟩ | ⟨_, _, eq, _, _, _, _, hw⟩ <;> cases eq
  rw [hw]
  exact ⟨rfl, rfl, rfl⟩

private theorem epoll {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u : UserSide}
    (h : epollPwaitRow i (.done e u)) : Frame i.k e.k' := by
  rcases h with ⟨_, _, eq, kept, _⟩ | ⟨_, eq⟩ | ⟨_, _, eq⟩ <;> cases eq
  rw [kept]
  exact ⟨rfl, rfl, rfl⟩

private theorem rows {n : Nat} (hn : n ∈ Facts.filterAllow) :
    n ≠ nrRtSigreturn ∧
      ∀ row, linuxRow n = some row → ∀ i e u, row i (.done e u) → Frame i.k e.k' := by
  simp only [Facts.filterAllow, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> refine ⟨by decide, ?_⟩ <;>
    intro row h i e u hrow
  · have h' : linuxRow 94 = some exitGroupRow := rfl
    rw [h'] at h
    cases h
    cases hrow
  · have h' : linuxRow 64 = some writeRow := rfl
    rw [h'] at h
    cases h
    exact write hrow
  · have h' : linuxRow 98 = some futexRow := rfl
    rw [h'] at h
    cases h
    exact futex hrow
  · have h' : linuxRow 22 = some epollPwaitRow := rfl
    rw [h'] at h
    cases h
    exact epoll hrow

private theorem dispatch (k : LinuxK) (installed : k.seccompFilters = [SealFacts.filterWords])
    (mode : k.seccompStrict = false) (n : Nat) (args : Fin 6 → BitVec 64) :
    linuxSeccomp Seccomp.seccompFa k n args = v2Act n args := by
  simp only [linuxSeccomp, installed, mode, Bool.false_eq_true, ↓reduceIte,
    List.cons_ne_nil, T3.Control.pins.2.1, seccompFa_v2]

/-- Only the four filter-selected numbers can dispatch to a row. Every
completed result preserves the thread list and the effective filter. -/
theorem policy (k : LinuxK) (installed : k.seccompFilters = [SealFacts.filterWords])
    (mode : k.seccompStrict = false) (n : Nat) (bound : n < 2^32) (args : Fin 6 → BitVec 64)
    (allowed : linuxSeccomp Seccomp.seccompFa k n args = .allow ∨
               linuxSeccomp Seccomp.seccompFa k n args = .log) :
    n ≠ nrRtSigreturn ∧ ∀ row, linuxRow n = some row → ∀ i e u, row i (.done e u) →
      e.k'.threads = i.k.threads ∧ e.k'.seccompFilters = i.k.seccompFilters ∧
        e.k'.seccompStrict = i.k.seccompStrict := by
  rw [dispatch k installed mode] at allowed
  have live : v2Act n args ≠ .killProcess := by
    rcases allowed with h | h <;> rw [h] <;> intro impossible <;> cases impossible
  have hn := FilterFacts.filterAllow_sound n args live
  rw [Nat.mod_eq_of_lt bound] at hn
  exact rows hn

/-- Both ways to create a thread are denied, even for arbitrary arguments.
Strict mode has its own kill action and does not use the BPF decision. -/
theorem denied (k : LinuxK) (installed : k.seccompFilters = [SealFacts.filterWords])
    (args : Fin 6 → BitVec 64) (n : Nat) (clone : n = nrClone ∨ n = nrClone3) :
    linuxSeccomp Seccomp.seccompFa k n args =
      if k.seccompStrict then .killThread else .killProcess := by
  cases mode : k.seccompStrict with
  | false =>
    rw [dispatch k installed mode]
    rcases clone with rfl | rfl <;> rfl
  | true =>
    rcases clone with rfl | rfl <;> simp only [linuxSeccomp, mode, ↓reduceIte] <;> rfl

/-- Positive dispatch and an empty-list control at the same kernel record. -/
theorem controls (k : LinuxK) (installed : k.seccompFilters = [SealFacts.filterWords])
    (mode : k.seccompStrict = false) :
    linuxSeccomp Seccomp.seccompFa k 64 (fun i => BitVec.ofNat 64
      ([1, 0, 1, 0, 0, 0].getD i.val 0)) = .allow ∧
    linuxSeccomp Seccomp.seccompFa {k with seccompFilters := []} nrClone (fun _ => 0) =
      .allow := by
  rw [dispatch k installed mode]
  exact ⟨FilterFacts.filterAllow_allows_64, by simp [linuxSeccomp, mode]⟩

/-- The actual SVC dispatch cannot reach a clone row, even in strict mode. -/
theorem cloneTerminal (vvar vdso : VA) (k : LinuxK) (u : UserSide) (tid : Nat)
    (o : EventOutcome LinuxK Nat) (installed : k.seccompFilters = [SealFacts.filterWords])
    (clone : callNr u = nrClone ∨ callNr u = nrClone3)
    (h : (linuxOS vvar vdso Seccomp.seccompFa).SvcEvent u k tid o) :
    o = .terminal (.killed (linuxOS vvar vdso Seccomp.seccompFa).calls.sigsys true) := by
  have eq := denied k installed (callArgs u) (callNr u) clone
  change (linuxOS vvar vdso Seccomp.seccompFa).calls.seccomp k (callNr u) (callArgs u) = _ at eq
  unfold OSContract.SvcEvent at h
  rw [eq] at h
  cases mode : k.seccompStrict <;> rw [mode] at h <;> exact h

/-- Occupancy of the filter checks only. This record is not a seal witness. -/
theorem occupied :
    ∃ k : LinuxK, k.seccompFilters = [SealFacts.filterWords] ∧ k.seccompStrict = false ∧
      linuxSeccomp Seccomp.seccompFa k 64 (fun i => BitVec.ofNat 64
        ([1, 0, 1, 0, 0, 0].getD i.val 0)) = .allow ∧
      (∀ args, linuxSeccomp Seccomp.seccompFa k nrClone args = .killProcess ∧
        linuxSeccomp Seccomp.seccompFa k nrClone3 args = .killProcess) ∧
      linuxSeccomp Seccomp.seccompFa {k with seccompFilters := []} nrClone (fun _ => 0) =
        .allow := by
  let k := { Function.Card.T3N.k0 (fun _ => none) 0 with
    seccompFilters := [SealFacts.filterWords], seccompStrict := false }
  have h := controls k rfl rfl
  exact ⟨k, rfl, rfl, h.1, fun args =>
    ⟨denied k rfl args nrClone (.inl rfl), denied k rfl args nrClone3 (.inr rfl)⟩, h.2⟩

@[expose] def input (u : UserSide) (n : BitVec 64) : UserSide :=
  {u with regs := {u.regs with gpr := fun i =>
    if i.val = 8 then n else BitVec.ofNat 64 ([1,0,1,0,0,0].getD i.val 0)}}
/-- Occupancy at the SVC boundary for any user side with the indicated
registers installed. A blocked write keeps the process frame. Both clone
calls terminate. This exercises dispatch, not reachability from a seal. -/
theorem svcControls (vvar vdso : VA) (k : LinuxK) (tid : Nat) (u : UserSide)
    (installed : k.seccompFilters = [SealFacts.filterWords]) (mode : k.seccompStrict = false) :
    let O := linuxOS vvar vdso Seccomp.seccompFa
    (∃ k', O.SvcEvent (input u 64) k tid (.block k') ∧ k'.threads = k.threads ∧
      k'.seccompFilters = k.seccompFilters ∧ k'.seccompStrict = false) ∧
    O.SvcEvent (input u 220) k tid (.terminal (.killed O.calls.sigsys true)) ∧
    O.SvcEvent (input u 435) k tid (.terminal (.killed O.calls.sigsys true)) := by
  intro O
  have yes : O.calls.seccomp k (callNr (input u 64)) (callArgs (input u 64)) = .allow :=
    by
      have args : callArgs (input u 64) = fun i => BitVec.ofNat 64 ([1,0,1,0,0,0].getD i.val 0) := by
        funext i
        simp only [callArgs, input, ite_eq_right (show i.val ≠ 8 by omega)]
      rw [args]
      exact (controls k installed mode).1
  have no (n : BitVec 64) (h : callNr (input u n) = nrClone ∨ callNr (input u n) = nrClone3) :
      O.SvcEvent (input u n) k tid (.terminal (.killed O.calls.sigsys true)) := by
    have d := denied k installed (callArgs (input u n)) _ h
    rw [mode] at d
    change O.calls.seccomp k (callNr (input u n)) (callArgs (input u n)) = _ at d
    unfold OSContract.SvcEvent
    rw [d]
    rfl
  refine ⟨?_, no _ (.inl rfl), no _ (.inr rfl)⟩
  let key := 0
  refine ⟨O.threads.save (O.threads.park k tid key) tid (input u 64).regs, ?_, rfl, rfl, mode⟩
  unfold OSContract.SvcEvent
  rw [yes]
  change ∃ r, writeRow ⟨callArgs (input u 64), input u 64, k, tid⟩ r ∧ O.CallOutcome _ _ _ r _
  exact ⟨.block key, .inr (.inl ⟨key, rfl⟩), .inl rfl⟩

end CertiFFI.Programs.Signer.Runtime.SignerProcessFrame
