/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SealLauncher
public import OSWitness.Linux.OSLaws

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Deploy
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Linux

/-- Unpack the public fprog format with explicit interface types. -/
theorem fprog_words (i : CallInput LinuxK Nat) (prog : List Nat) :
    FprogAt i prog ↔
      readLE (space.content i.k i.user) (i.args 2) 2 = some prog.length ∧
      ∃ p, readLE (space.content i.k i.user) (i.args 2 + 8#64) 8 = some p ∧
        ∀ j (h : j < prog.length), readLE (space.content i.k i.user)
          (BitVec.ofNat 64 p + BitVec.ofNat 64 (8 * j)) 8 = some prog[j] := Iff.rfl

/-- Two reads of the same fprog in the same pre-call view identify the same list. -/
theorem filter_unique {i : CallInput LinuxK Nat} {xs ys : List Nat}
    (a : FprogAt i xs) (b : FprogAt i ys) : xs = ys := by
  rw [fprog_words] at a b
  obtain ⟨hx, p, hp, wx⟩ := a
  obtain ⟨hy, q, hq, wy⟩ := b
  have h := Option.some.inj (hp.symm.trans hq)
  subst q
  apply List.ext_getElem (Option.some.inj (hx.symm.trans hy))
  intro j hj hj'
  exact Option.some.inj ((wx j hj).symm.trans (wy j hj'))

/-- K2. A zero result on SET_MODE_FILTER rules out the notification-only branch.
The exact readback also exposes any previous filters. -/
theorem filter_install {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u : UserSide}
    (row : seccompRow i (.done e u)) (op : fdArg (i.args 0) = seccompSetModeFilter)
    (ok : e.ret = .ok 0) (image : FprogAt i SignerV1Filter.v2Prog) :
    ∃ fds, e.k' = { i.k with seccompFilters := SignerV1Filter.v2Prog :: i.k.seccompFilters,
                             fds := fds } := by
  -- Expose the return split locally, without citing an internal Linux match helper.
  change ∃ e' u', .done e u = @CallResult.done LinuxK e' u' ∧ e'.mapEdits = [] ∧
    e'.Framed i.user u' ∧ (∀ b ∈ e'.writes, b ∈ seccompWrites i.args) ∧
    (match e'.ret with
    | .ok v =>
        if fdArg (i.args 0) = seccompSetModeFilter then
          (∃ prog fds, 1 ≤ prog.length ∧ prog.length ≤ bpfMaxInsns ∧ FprogAt i prog ∧
            e'.k' = { i.k with seccompFilters := prog :: i.k.seccompFilters, fds := fds }) ∨
          (v ≠ 0 ∧ e'.k' = i.k)
        else if fdArg (i.args 0) = seccompSetModeStrict then
          v = 0 ∧ e'.k' = { i.k with seccompStrict := true }
        else e'.k' = i.k ∧ e'.writes = seccompWrites i.args
    | .err n => n ∈ seccompErrnos ∧ e'.k' = i.k) at row
  obtain ⟨e', u', eq, _, _, _, result⟩ := row
  cases eq
  simp only [ok, op, ite_true] at result
  rcases result with ⟨prog, fds, _, _, atProg, hk⟩ | ⟨bad, _⟩
  · rw [filter_unique atProg image] at hk
    exact ⟨fds, hk⟩
  · exact (bad rfl).elim

/-- The block mask alone does not establish a fatal default. The handler census
restricts the check to the two signal numbers used by the v1 dispositions. -/
theorem handled_7_11 {k : LinuxK} {tid : Nat} (mask : AllBlockableBlocked k tid)
    (actions : ∀ n, (k.sig.action n).handler ≠ sigDfl →
      (k.sig.action n).handler ≠ sigIgn → n = 7 ∨ n = 11) :
    HandledBlocked k tid := by
  intro n hd hi
  rw [show k.sig.blocked tid = _ from mask]
  rcases actions n hd hi with rfl | rfl <;> refine ⟨by decide, .inr (by simp [linuxDefault])⟩

/-- B20 at the installation post-state, conditional on the actual pre-state.
The caller still has to carry this to the prefix/suffix cut. -/
theorem seal_install {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u : UserSide}
    (row : seccompRow i (.done e u)) (op : fdArg (i.args 0) = seccompSetModeFilter)
    (ok : e.ret = .ok 0) (image : FprogAt i SignerV1Filter.v2Prog)
    (nnp : i.k.noNewPrivs = true) (dump : i.k.dumpable = false)
    (single : i.k.threads = [i.tid]) (handled : HandledBlocked i.k i.tid)
    (lock : i.k.mlockedAll = true) :
    SealedK sealLauncher i.tid e.k' ↔ i.k.seccompFilters = [] := by
  obtain ⟨fds, hk⟩ := filter_install row op ok image
  rw [hk]
  constructor
  · intro h
    exact (List.cons.inj h.filter).2
  · intro empty
    exact ⟨congrArg (SignerV1Filter.v2Prog :: ·) empty, nnp, dump, single, handled, lock⟩

/-- The two obligations missing from the older seal predicate are explicit. -/
theorem seal_of_record {r : LaunchRecord} {k : LinuxK}
    (h : sealedK r k) (nnp : k.noNewPrivs = true)
    (actions : ∀ n, (k.sig.action n).handler ≠ sigDfl →
      (k.sig.action n).handler ≠ sigIgn → n = 7 ∨ n = 11) :
    SealedK sealLauncher (r.tidOf r.main) k := by
  obtain ⟨single, dump, lock, mask, filters⟩ := h
  exact ⟨filters, nnp, dump, single, handled_7_11 mask actions, lock⟩

end CertiFFI.Programs.Signer.Runtime.T3
