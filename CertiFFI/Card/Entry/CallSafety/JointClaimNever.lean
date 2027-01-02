/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimNeverKept
import CertiFFI.Card.Entry.CallSafety.JointClaimNeverWritten
/-! # A described function does not contradict itself
`never_contradicts`: if the description passes the check of the header and is `Fair`, then at each call that keeps its premises there is a state behind the return that keeps every promise of the description.
It holds with and without system calls, and for a function that takes a block back. `never_contradicts_quiet` is the sentence `NeverContradicts` of `JointClaim`, a special case.
WHAT IT DOES NOT SAY
1. That the real function keeps its description. That stays an assumption, and Lean does not know the function.
2. That a run of some code comes to that state. It shows a STATE that fits, not a run; "at least one return comes" stays an assumption, too.
Two halves: `JointClaimNeverState` and `JointClaimNeverKept` (some state shows any allowed memory and registers), `JointClaimNeverFixed` and `JointClaimNeverWritten` (which ones the description asks for). -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem (Untagged)
set_option autoImplicit false

theorem QuietView.writable {c : Library.Contract} {E : Env} {v : State} {g : Vector (BitVec 64) 31} {z : BitVec 64} {W : Bytes}
    (h : QuietView c E v g z W) : Writable E v W := by
  intro q low ne
  obtain ⟨here, store, leaf, inside⟩ := h.change q low ne
  refine ⟨here, q, 1, ?_, ⟨0, by decide, by simp⟩⟩
  refine { toNormal := ?_, byte := ?_, inW := ?_ }
  · refine ⟨?_, ?_⟩
    · have : q.toNat < 2 ^ 55 := low
      omega
    · intro j hj
      obtain rfl : j = 0 := by omega
      simpa using leaf
  · intro j hj
    obtain rfl : j = 0 := by omega
    simpa using store
  · intro x hx
    obtain ⟨j, hj, e⟩ := hx
    obtain rfl : j = 0 := by omega
    obtain ⟨y, hy, e'⟩ := inside
    have e2 : IsaWitness.Release.Export.KitMem.TagEq x q := by simpa using e
    exact ⟨y, hy, Eq.trans e2 e'⟩

/-- What a quiet function keeps is more than what is asked of a function with system calls: the page tables are the same, so everything can still be used. -/
theorem Kept.of_quiet {c : Library.Contract} {E : Env} {room : Nat} {v t : State} {own : Own} {h : History} {signs : Bool} {how : How} (o : Outside)
    (returned : Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t) (key : IsaWitness.Std.Agree Pac.kernelLocs (seeReset v).regs (seeReset t).regs)
    (k : Kept .quiet signs how c E room v t own h) : Kept o signs how c E room v t own h := by
  cases o with
  | quiet => exact k
  | system b =>
    cases how with
    | last =>
      have k : Through.BackHome c E room v t := k
      exact ⟨.ofWalks k.walk, returned.2, k.saved, k.float, fun q low _ => k.same q low, k.gives⟩
    | call | inner =>
      have k : Library.Back c E room v t ∧ (signs = true → Pac.SameKey v t) := k
      exact ⟨k.1.ready, ⟨.ofWalks k.1.walk, k.1.sp, k.1.saved, k.1.float, fun q low _ => k.1.same q low, k.1.gives⟩, fun _ => key⟩

/-- The word "or it does not come back" stands only beside system calls. -/
theorem comes_back_quiet {H : Header} {a : Assumption} (sound : Assumption.sound H a = true) (quiet : a.outside = .quiet) : a.says.mayEnd = false := by
  unfold Assumption.sound at sound
  rw [quiet] at sound
  cases e : a.says.mayEnd with
  | false => rfl
  | true => rw [e] at sound; simp at sound

theorem never_contradicts_record (H : Header) (a : Assumption) (value : a.says.Model) (base : BitVec 64) (own : Own) (E : Env) (s v : State) (how : How) (h : History)
    (member : a ∈ H.assumed) (sound : Assumption.sound H a = true) (desc : a.says.described? = true) (fair : a.says.Fair value) (safe : E.Safe)
    (owed : Owed E s a.entry how (a.entry.start base s) a.room v) (owes : (a.contract value H.caller base own h).Owes a.room E v) (stays : a.says.mayEnd = false) :
    ∃ t r, NoNew a.says r ∧ a.says.Fits base own h v t r value ∧ Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧ Kept a.outside H.signs how (a.contract value H.caller base own h) E a.room v t own h := by
  obtain ⟨g, z, W, recd, empty, fits, view⟩ := quiet_views_record H a value base own E v member sound desc fair owes stays
  obtain ⟨t, r⟩ := state_can safe owed view.writable (g := g) view.saved (some z)
  have low : t.regs._Z[0].extractLsb' 0 64 = z := by
    have e := r.v0
    simpa [lane] using e
  exact ⟨t, recd, empty, fits t r.regs low r.mem, r.returned, .of_quiet a.outside r.returned r.kernel
    (view.kept r.returned r.atHome r.walk r.regs low r.fpcr r.enabled r.thread r.float (fun _ _ => r.key) r.mem)⟩

/-- A state that keeps the description, including the case with system calls. -/
theorem never_contradicts (H : Header) (a : Assumption) (value : a.says.Model) (base : BitVec 64) (own : Own) (E : Env) (s v : State) (how : How) (h : History)
    (member : a ∈ H.assumed) (sound : Assumption.sound H a = true) (desc : a.says.described? = true) (fair : a.says.Fair value) (safe : E.Safe)
    (owed : Owed E s a.entry how (a.entry.start base s) a.room v) (owes : (a.contract value H.caller base own h).Owes a.room E v) (stays : a.says.mayEnd = false) :
    ∃ t, Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧ Kept a.outside H.signs how (a.contract value H.caller base own h) E a.room v t own h := by
  obtain ⟨t,_,_,_,ret,kept⟩ := never_contradicts_record H a value base own E s v how h member sound desc fair safe owed owes stays
  exact ⟨t,ret,kept⟩

theorem never_contradicts_quiet : NeverContradicts :=
  fun H a value base own E s v how h member _ quiet sound desc fair _ safe owed owes => never_contradicts H a value base own E s v how h member sound desc fair safe owed owes (comes_back_quiet sound quiet)
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
