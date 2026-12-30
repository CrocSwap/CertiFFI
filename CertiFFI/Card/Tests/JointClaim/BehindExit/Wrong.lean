/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.BehindExit.Code
import CertiFFI.Card.Entry.CallSafety.JointClaimGives
import CertiFFI.Card.Entry.CallSafety.JointHeapExit
/-! `late` calls `malloc` only behind the call of `stop`, which the header names as an exit. The code behind an exit may come back, and nothing is known of it.
So no way of `late` may count that goes through `stop` and then comes to `malloc`: the example that a new block is possible can't be given for it. -/
noncomputable section
namespace CertiFFI.Card.Tests.BehindExit
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open OSWitness.Linux (LinuxK)
set_option autoImplicit false

def malloc : Assumption := { entry := .at_ 0x1000000c, room := 4608, calls := [0x10000004], outside := .system (.gives (.reg 0)), says := .library .malloc }
abbrev header : Header := { code := fun _ => code, assumed := [malloc], listed := [0], exits := [⟨0x10000014, .void⟩], free18 := true, kept := 18, answer := .bits 0 0 64 }
theorem sound : header.exitsTold = true := by decide
/-- Without the list of calls, and with a list that names another function, the header is refused. -/
theorem unlisted : { header with listed := [] }.exitsTold = false := by decide
theorem other : { header with assumed := [malloc, { malloc with entry := .at_ 0x20, calls := [0x24] }], listed := [0] }.exitsTold = false := by decide
/-- `free` hands out nothing, so nobody has to list it. -/
theorem free : { header with assumed := [malloc, { entry := .at_ 0x20, room := 4608, calls := [0x24], outside := .system (.takes 0), says := .library .free }] }.exitsTold = true := by decide

/-- Where a way of `late` can be: at its start, or at the exit. -/
theorem stops {plan : AccessPlan} {E : Env} {s u : State} {h : History} {fars : List Far} (inside : ∀ x : State, x.regs._PC = 0x10000014#64 → Inside fars x)
    (places : ∀ f ∈ fars, ∀ how, ∀ p ∈ f.places how, p = 0x10000004#64) (placed : Layout.Placed plan E code.pc code.text code.width) (good : E.Safe) (det : CodeDet E.code)
    (there : ∃ w, E.code 0x10000014#64 w) (here : At E (Layout.pc code.pc code.text 0) s) (p : Passed fars E s h u) : u = s ∨ u.regs._PC = 0x10000014#64 := by
  have first : s.regs._PC = 0x10000000#64 := here.1.trans (by decide +kernel)
  obtain ⟨k⟩ : Nonempty LinuxK := ⟨OSWitness.Standard.v1QuietK 0 0⟩
  induction p with
  | start => exact .inl rfl
  | back _ hit _ place _ _ ih =>
    have at_ := places _ (List.mem_of_getElem? hit) _ _ place
    rcases ih with rfl | out
    · exact absurd (first.symm.trans at_) (by decide)
    · exact absurd (out.symm.trans at_) (by decide)
  | on _ w ih =>
    obtain ⟨xs, ks, os, path, _, each⟩ := w 0 k
    rcases ih with rfl | out
    · cases path with
      | nil => exact .inl rfl
      | cons pre edge tail =>
        obtain ⟨v, moved, _, atV, _⟩ := callOut (scope := fun _ => True) (i := 0) (target := 0x10000014#64) placed there good det (by decide +kernel) here (out := ⟨_, _, none, _⟩) ⟨.refl _, rfl, rfl, trivial, fun _ _ => rfl⟩
        obtain ⟨ys, ls, ps, own, len, _⟩ := moved.path 0 k
        cases own with
        | nil => cases len
        | cons pre' edge' tail' =>
          cases Library.step_unique edge edge' (pre.trans pre'.symm)
          cases tail' with
          | cons => simp at len
          | nil =>
            cases tail with
            | nil => exact .inr atV.1
            | cons next _ _ => exact absurd (.inr (inside _ (by rw [next]; exact atV.1))) (each _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · cases path with
      | nil => exact .inr out
      | cons pre _ _ => exact absurd (.inr (inside _ (by rw [pre]; exact out))) (each _ List.mem_cons_self)

/-- `late` never comes to its call of `malloc`: so `Header.ExampleGives` has no call for it at the address at which the program stands. -/
theorem never {models : Models header.assumed} {allowed : header.Seen → header.Held → Prop} {stack : header.Seen → header.Held → Nat} {handed : List (BitVec 64 × Nat)} {plan : AccessPlan} {E : Env} {s v : State} {own own' : Own}
    {hid : Hidden header.guard} {m : header.Held} {a : Assumption} {x : a.says.Model} {how : How} {h : History} (ready : header.Ready allowed stack handed 0 plan E s own hid m) :
    ¬ header.ComesTo models 0 E s own' 0 a x how h v := by
  rintro ⟨pick, _, ⟨d, md, u, passed, here, _⟩, _⟩
  obtain rfl : malloc = a := Option.some.inj pick.get
  have calls : ∀ how, ∀ d ∈ malloc.places how, d = 0x10000004 := by
    intro how d md
    cases how with
    | call => exact List.mem_singleton.mp md
    | inner | last => cases md
  obtain rfl := calls how d md
  have := stops (fars := header.fars 0 own' s) (fun x e => ⟨rfl, _, List.mem_cons_of_mem _ List.mem_cons_self, e⟩) (by
    intro f mf how p mp
    have mf : f ∈ [malloc.far 0 own' s, { own := own', outside := .quiet, entry := .at_ 0x10000014, target := 0x10000014#64, places := fun _ => [], mayEnd := false }] := mf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mf
    rcases mf with rfl | rfl
    · obtain ⟨d, md, rfl⟩ := List.mem_map.mp mp
      rw [calls how d md]
      rfl
    · cases mp) ready.loaded ready.safe ready.det (ready.exits _ List.mem_cons_self) ready.here passed
  have second : u.regs._PC = 0x10000004#64 := here.1
  rcases this with rfl | out
  · exact absurd (second.symm.trans (ready.here.1.trans (by decide +kernel : _ = 0x10000000#64))) (by decide)
  · exact absurd (second.symm.trans out) (by decide)
end CertiFFI.Card.Tests.BehindExit
end
