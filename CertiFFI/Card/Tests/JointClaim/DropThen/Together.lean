/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.DropThen.Example
import CertiFFI.Card.Entry.CallSafety.JointClaimOwnAll
/-! `drop_then` calls `free`, which may make system calls, and then jumps to a landing place. All that its statement assumes can hold together: in the start state of the example, where the page of the landing place is not guarded, there is a memory of the library with which the assumption about `free` holds, the promise about this page in it. This doesn't say that a real `free` keeps it. -/
noncomputable section
namespace CertiFFI.Card.Tests.DropThen.Together
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Tests.DropThen.Example
set_option autoImplicit false
set_option maxRecDepth 20000

theorem together : ∃ lib : Own, lib.errno = own.errno ∧ (∀ q, lib.whole q ↔ own.whole q) ∧ (∀ p m, lib.given [] p m ↔ own.given [] p m) ∧
    ∀ touch, free.Holds () header.caller 0 lib machine start (header.code 0 :: header.reaches 0) (header.fars 0 lib start) touch 0 := by
  obtain ⟨lib, errno, whole, _, given_, _, _, holds⟩ := own_exists header ((), ()) 0 own machine start
    (by intro a ma; obtain rfl := List.mem_singleton.mp ma; decide +kernel) ⟨trivial, trivial⟩ ⟨by decide, by decide⟩ safe
    (by intro a ma _ _; obtain rfl := List.mem_singleton.mp ma; exact ⟨called, nofun⟩)
    (by intro a ma told; obtain rfl := List.mem_singleton.mp ma; cases told)
    (by unfold Header.Distinct; decide) (fun _ => heap_.1) (fun i hi => ⟨i, hi, rfl⟩)
  exact ⟨lib, errno, whole, given_, fun touch => (holds touch).1 nofun⟩

/-- What the statement asks for besides: the landing place is in the header, `free` may make system calls, and the page is not guarded at the start. -/
theorem with_a_landing_place : header.caller.lands = [0x100000f0] ∧ free.outside = .system (.takes 0) ∧
    UserView.el0FetchGuarded? (seeReset start) (0 + BitVec.ofNat 64 0x100000f0) = some false := ⟨rfl, rfl, open_page⟩
/-- So the assumption about `free` holds the promise: at every return that its contract describes the page is still not guarded, if it was so at the call. -/
theorem promise_inside (lib : Own) (h : History) (v t : State) (g : (free.contract () header.caller 0 lib h).Gives v t) :
    UserView.el0FetchGuarded? (seeReset v) (0 + BitVec.ofNat 64 0x100000f0) = some false → UserView.el0FetchGuarded? (seeReset t) (0 + BitVec.ofNat 64 0x100000f0) = some false := by
  have pages : PagesStay (.system (.takes 0)) 0 [0x100000f0] v t True := g.2.2
  exact pages.2 _ (List.mem_cons_self ..)
end CertiFFI.Card.Tests.DropThen.Together
end
