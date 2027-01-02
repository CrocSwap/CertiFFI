/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.TrapNext.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
/-! Two calls in a model machine: `next` with 41 in memory returns 42, and with 2^31 - 1 it arrives at the BRK. -/

noncomputable section
namespace CertiFFI.Card.Tests.TrapNext.Calls
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open Platform.Linked
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev home : BitVec 64 := 0x5000#64
abbrev dataAt : Nat := 0x100001000
/-- The function, and the number `n` at 0x100001000. -/
def page (n : BitVec 32) (i : Nat) : BitVec 8 :=
  if 0x4000b0 ≤ i ∧ i < 0x4000d4 then (listing.words ((i - 0x4000b0) / 4)).extractLsb' (8 * ((i - 0x4000b0) % 4)) 8 else
  if dataAt ≤ i ∧ i < dataAt + 4 then n.extractLsb' (8 * (i - dataAt)) 8 else 0
def sites : List Nat := (List.range 9).map (0x4000b0 + 4 * ·)
def pages : Mapping := mappingFor sites dataAt [0x100001]
abbrev machine (n : BitVec 32) : Env := outputEnv (page n) sites home dataAt 4
abbrev args (n : BitVec 32) : SynCore.Input := ⟨page n, ((Vector.replicate 31 0).setIfInBounds 0 0x100001000).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev first (n : BitVec 32) : State := @Platform.Linked.state (args n) pages 0x4000b0#64
abbrev largest : BitVec 32 := 0x7fffffff#32
section
variable {n : BitVec 32} (ok : valid pages (page n) sites home = true)
include ok
theorem safe : (machine n).Safe := by
  apply outputSafe ok (by decide)
  have out : (sites.all fun i => decide (i + 4 ≤ dataAt ∨ dataAt + 4 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using out
theorem entered : At (machine n) (Layout.pc code.pc code.text 0) (first n) := by
  rw [show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x4000b0 by decide +kernel]
  exact initialAt (d := args n) (m := pages) (i := 0x4000b0) rfl ok (by decide +kernel)
end
theorem x0 (n : BitVec 32) : arg 64 (first n) 0 = 0x100001000#64 := by
  change (((Vector.replicate 31 (0#64)).setIfInBounds 0 0x100001000).setIfInBounds 30 home)[0] = _
  simp
theorem window : pages.outputOK dataAt 4 = true := by decide +kernel
theorem writable (n : BitVec 32) : Access.WriteGrant (machine n) (first n) 0x100001000#64 4 := by
  have all := Mapping.outputWindow (d := args n) (bytes := page n) (sites := sites) (ret := home) 0x4000b0#64 window dataAt 4 (by decide) (by decide)
  refine ⟨⟨all.access.low, all.normal⟩, fun j hj => ?_, all.inW⟩
  show StoreAccess (first n) (BitVec.ofNat 64 dataAt + BitVec.ofNat 64 j) 1
  rw [← BitVec.ofNat_add]
  exact (Mapping.outputWindow (d := args n) (bytes := page n) (sites := sites) (ret := home) 0x4000b0#64 window (dataAt + j) 1 (by omega) (by omega)).access
def fields (n : BitVec 32) : Contents number.parts := (#v[n], ())
theorem there (n : BitVec 32) : number.base (first n) = BitVec.ofNat 64 0x100001000 := x0 n
theorem given {n : BitVec 32} (read : ReadOK (first n) (memory (first n)) 0x100001000#64 4 n) : BlockGiven number (machine n) (first n) (fields n) := by
  have holds0 : Versions.wordView (memory (first n)) (number.base (first n) + BitVec.ofNat 64 0) 4 n := by
    rw [there, ← BitVec.ofNat_add]
    exact read.bytes
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, Holds.field holds0 trivial, valid_free _ (by decide) _⟩, fun _ => by rw [there]; exact writable n⟩
  · rw [there]; decide
  · rw [there]; decide
  · rw [there]; decide
  · rw [there]; exact ⟨⟨read.low, read.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, read.bytes j hj⟩⟩
def held (n : BitVec 32) : header.Held := ⟨(fields n, ()), (), (), (), (), (), ()⟩
theorem apart (s : State) (a : Area) (meet : List (Nat × Nat × Meet)) : ApartAll meet [⟨true, below s 0, 0⟩, a] := by
  intro i j hi hj lt
  have two : j < 2 := hj
  obtain rfl : i = 0 := by omega
  exact .inr (.inl fun _ _ => Nat.zero_le _)

theorem witness (n : BitVec 32) (full : Bool) (e : Option (Fin header.exits.length)) (ok : valid pages (page n) sites home = true)
    (words : ∀ i < listing.count, (machine n).code (Layout.pc code.pc listing i) (listing.words i))
    (read : ReadOK (first n) (memory (first n)) 0x100001000#64 4 n) (outcome : (value (header.seen (first n)) (held n)).Is e) :
    Joint.Example header .fixed full none e () (fun _ _ => True) (fun _ _ => 0) 0 (exactly value) := by
  refine ⟨0, accessPlan, machine n, first n, Own.none, (), held n, ⟨rfl, by decide⟩, loaded words, safe ok, det ok, entered ok, by show home.toNat < 2^55; decide, ?_, ⟨[], _, fun _ => rfl, rfl, outcome⟩,
    nofun, nofun, ?_, trivial, nofun, nofun, ⟨nofun, nofun, trivial, trivial, nofun, ⟨given read, trivial⟩, trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial, by show (0x2000#64).toNat % 16 = 0; decide, fun h => absurd rfl h, rfl, apart _ _ _,
    nofun, nofun, apart _ _ _, nofun, nofun, nofun, fun _ => ⟨?_, ⟨?_, ?_, ?_⟩, trivial, trivial, nofun⟩, nofun, by unfold Header.Distinct; exact .nil⟩
  · change (((Vector.replicate 31 (0#64)).setIfInBounds 0 0x100001000).setIfInBounds 30 home)[30] = home
    simp
  · intro a ha
    cases List.mem_singleton.mp ha
    exact ⟨_, words 8 (by decide)⟩
  · intro a ha
    cases List.mem_singleton.mp ha
    show 0 < 4; decide
  · intro a ha
    cases List.mem_singleton.mp ha
    show 2^32 ≤ (arg 64 (first n) 0).toNat
    rw [x0]; decide
  · show 4 + 0 < 2^32; decide
  · simp [Long, held]

/-- 41 comes back as 42, and 42 stands in memory. -/
theorem answer41 : value (header.seen (first 41)) (held 41) = .returns ⟨42#32, (), holding 42#32, []⟩ := if_neg (by decide)
/-- The largest number: the function arrives at the BRK, and the number is unchanged. -/
theorem answerMax : value (header.seen (first largest)) (held largest) = .leaves ⟨0, by decide⟩ () (holding largest) := ite_eq_left rfl
theorem returns : Joint.Example header .fixed true none none () (fun _ _ => True) (fun _ _ => 0) 0 (exactly value) :=
  witness 41 true none (by decide +kernel) (links (bytes := page 41) (sites := sites) (pc := Layout.pc code.pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel))
    (readElement (d := args 41) pages 0x4000b0#64 0x100001000 4 41#32 rfl (by decide +kernel) (by decide +kernel)) (by rw [answer41]; trivial)
theorem arrives : Joint.Example header .fixed false none (some ⟨0, by decide⟩) () (fun _ _ => True) (fun _ _ => 0) 0 (exactly value) :=
  witness largest false _ (by decide +kernel) (links (bytes := page largest) (sites := sites) (pc := Layout.pc code.pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel))
    (readElement (d := args largest) pages 0x4000b0#64 0x100001000 4 largest rfl (by decide +kernel) (by decide +kernel)) (by rw [answerMax]; rfl)
end CertiFFI.Card.Tests.TrapNext.Calls

namespace CertiFFI.Card.Tests.TrapNext
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000
/-- The model allows one end for each call: so the trap comes exactly for the calls for which `value` says so. -/
theorem exact_ : header.TrapsExact (fun _ _ => True) (exactly value) := by
  intro x m _ i said left fresh gone _ e
  refine ⟨fun e' h => ?_, fun _ said' left' fresh' gone' h => ?_⟩
  · rw [show e' = _ from h, ← show _ = _ from e]; rfl
  · have eq : End.leaves i said' left' fresh' gone' = End.leaves i said left fresh gone := (show _ = _ from h).trans (show _ = _ from e).symm
    injection eq
theorem result : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 0) 0 none (fun _ => exactly value) where
  sound := header_sound
  settled := nofun
  fair _ := trivial
  outside := ⟨⟨nofun, nofun⟩, nofun, nofun⟩
  aligned := by
    show (alignedFor header.arrays (header.code 0) && (header.reaches 0).all Code.aligned) = true
    decide +kernel
  byArguments := by decide +kernel
  dataAligned := rfl
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  returns := ⟨(), Calls.returns⟩
  leaves i := ⟨(), by rw [show i = ⟨0, by decide⟩ from Fin.ext (Nat.lt_one_iff.mp i.isLt)]; exact Calls.arrives⟩
  pointers _ _ h := nomatch h
  exact _ := exact_
  works _ := works
/-- `check` asks for the example under this name. The certificate itself holds one call for each end. -/
theorem Example.runs : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 0) 0 none (fun _ => exactly value) := result
end CertiFFI.Card.Tests.TrapNext
end
