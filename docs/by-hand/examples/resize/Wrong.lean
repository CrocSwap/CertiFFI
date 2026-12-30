/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.resize.Proof
/-! Three things that no proof about `resize` can do, whatever the program looks like: read the old block after it was moved, give it back after it was moved, and ask `renew` for a block of size 0. -/
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
noncomputable section
namespace OpenDoor.resize
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 16000
variable {E : Env} {s t u v : State} {m : header.Held} {own : Own} {h : History}
/-- After an answer that is not NULL a byte of the old block that is not in the new one is no memory that our steps may touch: a load from there can't be proved. -/
theorem reads_old (x1 : arg 64 v 1 = old m) (x2 : arg 64 v 2 = size s) (new : arg 64 t 0 ≠ 0#64) {q : BitVec 64} (hit : InBlocks (block m) q)
    (out : ¬ bytes (arg 64 t 0) (size s).toNat q) : ¬ touch s m (one 1 v t) q := by
  have took : header.took (one 1 v t) = gone m := (tookRenew t x1).trans (ite_eq_right new)
  have news : header.news (one 1 v t) = [(arg 64 t 0, (size s).toNat)] := (newsRenew x2).trans (ite_eq_right new)
  rintro (⟨_, no⟩ | ⟨b, mem, inside⟩)
  · exact no hit
  · rcases List.mem_append.mp mem with mem | mem
    · rw [news] at mem
      cases List.mem_singleton.mp mem
      exact out inside
    · rw [stillNone took] at mem; cases mem
/-- After an answer at another address the old block can't be given back once more: `release` asks for a block that is given out. -/
theorem gives_old_back (g : own.GoesOn [] ⟨1, v, t, .none⟩ renew.outside) (x1 : arg 64 v 1 = old m) (some_ : old m ≠ 0#64) (new : arg 64 t 0 ≠ 0#64) (other : arg 64 t 0 ≠ old m)
    (y : arg 64 u 1 = old m) : ¬ own.OwesBlock (one 1 v t) u release.outside := by
  rintro (null | ours)
  · exact some_ (y.symm.trans null)
  · rcases g with ⟨null, _⟩ | ⟨⟨n, fresh⟩, _⟩
    · exact new null
    · obtain ⟨k, given, _⟩ := ours
      rw [y] at given
      rcases (fresh.given _ _).mp given with ⟨_, no⟩ | ⟨e, _⟩
      · exact no x1.symm
      · exact other e.symm
/-- `renew` is never called with size 0: that is what our function owes. -/
theorem asks_for_nothing (zero : arg 64 v 2 = 0#64) : ¬ own.OwesBlock h v renew.outside := by
  rintro ⟨some_, _⟩
  refine some_ ?_
  change (arg 64 v 2).toNat = 0
  rw [zero]; rfl
end OpenDoor.resize
end
