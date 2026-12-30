/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.TwoWays.Example
/-! WRONG HEADERS for one function that is assumed twice. Each differs from the right one in one point and is refused by `entriesSound`, or by the line on places. -/
noncomputable section
namespace CertiFFI.Card.Tests.TwoWays.Wrong
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region IsaWitness.Release.Export IsaWitness.Release.Export.Entry.CallSafety
set_option autoImplicit false
set_option maxRecDepth 16000

theorem right : header.sound 528 = true := result.sound
/-- (a) Both descriptions for ONE place. Each entry alone is allowed; the line on places refuses them together. This is `shared_way` in two_ways.c. -/
def onePlace : Header := { header with assumed := [tenfold 1 0x100007fc, tenfold 2 0x100007fc] }
theorem one_place : onePlace.sound 528 = false := by rfl
theorem one_place_entries : entriesSound onePlace.assumed = true := by rfl
/-- (b) The second entry is JUMPED to, not called. Alone it would be allowed (`jump_alone`). -/
def jumped : Assumption := { tenfold 2 0x10000804 with calls := [], jumps := [0x10000804] }
theorem jump : entriesSound [tenfold 1 0x100007fc, jumped] = false := by rfl
theorem jump_alone : entriesSound [jumped] = true := by rfl
/-- (c) The second entry is a jump of a helper that we have called. -/
theorem inner : entriesSound [tenfold 1 0x100007fc, { tenfold 2 0x10000804 with calls := [], inner := [0x10000804] }] = false := by rfl
/-- (d) One pointer, two entries. -/
theorem pointer : entriesSound [{ tenfold 1 0x100007fc with entry := .behind (.reg 1) }, { tenfold 2 0x10000804 with entry := .behind (.reg 1) }] = false := by rfl
/-- (e) `strlen` of the library, twice: it is not described there, so it stands once. -/
theorem library_twice : entriesSound [{ entry := .at_ 0x500, room := 512, calls := [0x100], says := .library .strlen }, { entry := .at_ 0x500, room := 512, calls := [0x200], says := .library .strlen }] = false := by rfl

/-- (f) An example call in which a pointer leads to a function that is named by its place, too: that is not ONE function assumed twice, and `Distinct` refuses it. -/
theorem pointer_to_named {H : Header} {base : BitVec 64} {s : IsaWitness.Std.State} {a b : Assumption} {p : Place} (two : H.assumed = [a, b]) (named : a.entry.pointer = false) (behind : b.entry = .behind p)
    (nz : a.entry.start base s ≠ 0#64) (same : a.entry.start base s = b.entry.start base s) : ¬ H.Distinct base s := by
  intro d
  unfold Header.Distinct at d
  rw [two] at d
  have e := (List.rel_of_pairwise_cons d (List.mem_singleton.mpr rfl) nz same).1
  rw [e, behind] at named
  cases named
/-- (g) The descriptions exchanged: at the first call w0 is 1, and the description there would allow only 2. What our function owes is false. -/
theorem exchanged {E : Env} {v : IsaWitness.Std.State} {own : Own} {h : History} (one : v.regs.gpr[0] = 1#64) :
    ¬ ((tenfold 2 0x100007fc).contract (model 2) header.caller 0 own h).Owes 512 E v := by
  rintro ⟨⟨_, _, _, finds, _⟩, _⟩
  have x : v.regs.gpr[0].extractLsb' 0 32 = 2#32 := finds.2.2.2.2.2
  rw [one] at x
  exact absurd x (by decide)
#print axioms pointer_to_named
#print axioms exchanged
end CertiFFI.Card.Tests.TwoWays.Wrong
end
