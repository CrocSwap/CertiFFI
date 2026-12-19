/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Joint

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.UserView
open IsaWitness.Std (State)

namespace Pair
variable {p : Pair}

private theorem edge {α : Type} (f : α → Bool) {ks : List α} {a b : α} {n : Nat}
    (head : ks[0]? = some a) (first : f a = true)
    (last : ks[n]? = some b) (final : f b = false) :
    ∃ i k k', i < n ∧ ks[i]? = some k ∧ ks[i+1]? = some k' ∧ f k = true ∧ f k' = false := by
  induction n generalizing b with
  | zero =>
    cases Option.some.inj (last.symm.trans head)
    rw [first] at final
    contradiction
  | succ n ih =>
    have hn : n < ks.length := Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp last).choose
    have hp := List.getElem?_eq_getElem hn
    cases h : f ks[n] with
    | true => exact ⟨n, _, _, Nat.lt_succ_self _, hp, last, h, final⟩
    | false =>
      obtain ⟨i, k, k', hi, rest⟩ := ih hp h
      exact ⟨i, k, k', Nat.lt_succ_of_lt hi, rest⟩

/-- Any Boolean property lost between launch and the seal changes on an
actual own step of the selected prefix. -/
theorem Component.transition (w : p.Component) (f : LinuxK → Bool)
    (initial : f p.h.k0 = true) (final : f p.h.kS = false) :
    ∃ i k k' s t, i < p.h.ys.length ∧ p.h.kp[i]? = some k ∧ p.h.kp[i+1]? = some k' ∧
      prevState p.h.x p.a.r.main p.h.ys i = some s ∧ p.h.ys[i]? = some t ∧
      OwnStep p.a.r.os Rat p.D (p.a.r.tidOf p.a.r.main) k s k' t ∧
      f k = true ∧ f k' = false := by
  obtain ⟨pin, pre, _, last, _⟩ := w.2.1.2.1
  obtain ⟨_, _, length, head, steps, _⟩ := pre
  change List.length (α := LinuxK) p.h.kp = p.h.ys.length + 1 at length
  change (p.h.kp[0]? : Option LinuxK) = some p.h.k0 at head
  rw [List.getLast?_eq_getElem?, length, Nat.add_sub_cancel] at last
  obtain ⟨i, k, k', hi, hk, hk', ha, hb⟩ := edge f head initial last final
  have hs : ∃ s, prevState p.h.x p.a.r.main p.h.ys i = some s := by
    cases i with
    | zero => exact ⟨_, pin.1⟩
    | succ j => exact ⟨_, List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi)⟩
  obtain ⟨s, hp⟩ := hs
  have ht := List.getElem?_eq_getElem hi
  exact ⟨i, k, k', s, _, hi, hk, hk', hp, ht, steps i s _ k k' hp ht hk hk', ha, hb⟩

/-- A cycle-only prefix keeping the launch record fails even for the
non-launched component. The first return needs a real dumpability change. -/
theorem Component.dumpStep (w : p.Component) :
    ∃ i k k' s t, i < p.h.ys.length ∧ p.h.kp[i]? = some k ∧ p.h.kp[i+1]? = some k' ∧
      prevState p.h.x p.a.r.main p.h.ys i = some s ∧ p.h.ys[i]? = some t ∧
      OwnStep p.a.r.os Rat p.D (p.a.r.tidOf p.a.r.main) k s k' t ∧
      k.dumpable = true ∧ k'.dumpable = false := by
  obtain ⟨_, ⟨⟨_, cfg, _⟩, _⟩, ⟨kernel, _⟩, _⟩ := w.2.1
  exact w.transition LinuxK.dumpable cfg.1 kernel.2.1

theorem Component.changed (w : p.Component) : p.h.k0 ≠ p.h.kS := by
  obtain ⟨_, ⟨⟨_, cfg, _⟩, _⟩, ⟨kernel, _⟩, _⟩ := w.2.1
  have before : p.h.k0.dumpable = true := cfg.1
  intro eq
  rw [eq, kernel.2.1] at before
  contradiction
end Pair

end CertiFFI.Programs.Signer.Runtime.T3
