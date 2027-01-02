/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.ThreadEnter.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformThread
/-! Two calls in a model machine. The thread register holds 0x100001000; `depth` stands 16 bytes behind it, `errno` at 0x100001020. With 41 in `depth`, `enter` returns 42; with 2^32 - 1 it returns 0. `errno` stays 11. -/

noncomputable section
namespace CertiFFI.Card.Tests.ThreadEnter.Calls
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
/-- The value of the thread register. -/
abbrev tls : BitVec 64 := 0x100001000#64
abbrev depthAt : Nat := 0x100001010
abbrev errnoAt : Nat := 0x100001020
/-- The function, `depth` with the number `n`, and `errno` with 11. -/
def page (n : BitVec 32) (i : Nat) : BitVec 8 :=
  if 0x4000f0 ≤ i ∧ i < 0x40010c then (listing.words ((i - 0x4000f0) / 4)).extractLsb' (8 * ((i - 0x4000f0) % 4)) 8 else
  if depthAt ≤ i ∧ i < depthAt + 4 then n.extractLsb' (8 * (i - depthAt)) 8 else
  if errnoAt ≤ i ∧ i < errnoAt + 4 then (11#32).extractLsb' (8 * (i - errnoAt)) 8 else 0
def sites : List Nat := (List.range 7).map (0x4000f0 + 4 * ·)
def pages : Mapping := mappingFor sites depthAt [0x100001]
/-- `depth` and `errno` may be written, and what lies between them. -/
abbrev machine (n : BitVec 32) : Env := outputEnv (page n) sites home depthAt 20
abbrev args (n : BitVec 32) : SynCore.Input := ⟨page n, (Vector.replicate 31 0).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev first (n : BitVec 32) : State := @Platform.Linked.Tls.state (args n) tls pages 0x4000f0#64
/-- The memory of the C library: only `errno`. -/
def lib : Own where
  bytes _ q := bytes (BitVec.ofNat 64 errnoAt) 4 q
  errno := BitVec.ofNat 64 errnoAt
  given _ _ _ := False
  whole q := bytes (BitVec.ofNat 64 errnoAt) 4 q
  comes _ _ _ _ := False
theorem steady : lib.Steady := fun _ _ => ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
section
variable {n : BitVec 32} (ok : valid pages (page n) sites home = true)
include ok
theorem safe : (machine n).Safe := by
  apply outputSafe ok (by decide)
  have out : (sites.all fun i => decide (i + 4 ≤ depthAt ∨ depthAt + 20 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using out
theorem entered : At (machine n) (Layout.pc code.pc code.text 0) (first n) := by
  rw [show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x4000f0 by decide +kernel]
  exact Tls.initialAt (d := args n) (tls := tls) (m := pages) (i := 0x4000f0) rfl ok (by decide +kernel)
end
theorem window : pages.outputOK depthAt 20 = true := by decide +kernel
/-- Each of the two numbers may be written. -/
theorem writable (n : BitVec 32) (a : Nat) (lo : depthAt ≤ a) (hi : a + 4 ≤ depthAt + 20) : Access.WriteGrant (machine n) (first n) (BitVec.ofNat 64 a) 4 := by
  have all := Mapping.outputWindow (d := args n) (bytes := page n) (sites := sites) (ret := home) 0x4000f0#64 window a 4 lo hi
  refine Tls.writeGrant (d := args n) ⟨⟨all.access.low, all.normal⟩, fun j hj => ?_, all.inW⟩
  rw [← BitVec.ofNat_add]
  exact (Mapping.outputWindow (d := args n) (bytes := page n) (sites := sites) (ret := home) 0x4000f0#64 window (a + j) 1 (by omega) (by omega)).access
def fields (n : BitVec 32) : Contents depth.parts := (#v[n], ())
theorem there (n : BitVec 32) : depth.base (first n) = BitVec.ofNat 64 depthAt := by
  show ArmFull.Register.TPIDR_EL0.get (first n).regs + BitVec.ofNat 64 16 = _
  rw [Tls.thread (d := args n)]; decide
theorem given {n : BitVec 32} (read : ReadOK (first n) (memory (first n)) (BitVec.ofNat 64 depthAt) 4 n) : BlockGiven depth (machine n) (first n) (fields n) := by
  have holds0 : Versions.wordView (memory (first n)) (depth.base (first n) + BitVec.ofNat 64 0) 4 n := by
    rw [there, ← BitVec.ofNat_add]
    exact read.bytes
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, Holds.field holds0 trivial, valid_free _ (by decide) _⟩, fun _ => by rw [there]; exact writable n depthAt (by decide) (by decide)⟩
  · rw [there]; decide
  · rw [there]; decide
  · rw [there]; decide
  · rw [there]; exact ⟨⟨read.low, read.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, read.bytes j hj⟩⟩
def held (n : BitVec 32) : header.Held := ⟨(fields n, ()), (), (), 11#32, (), (), ()⟩
/-- The stack (0 bytes), `depth` and `errno` share no byte. -/
theorem apart {n : BitVec 32} (meet : List (Nat × Nat × Meet)) (w : Bool) : ApartAll meet [⟨true, below (first n) 0, 0⟩, ⟨w, depth.base (first n), 4⟩, ⟨true, BitVec.ofNat 64 errnoAt, 4⟩] := by
  intro i j hi hj lt
  have three : j < 3 := hj
  refine .inr (.inl ?_)
  rcases (show i = 0 ∨ (i = 1 ∧ j = 2) by omega) with rfl | ⟨rfl, rfl⟩
  · exact fun _ _ => Nat.zero_le _
  · show Versions.Apart (depth.base (first n)) 4 (BitVec.ofNat 64 errnoAt) 4
    rw [there]
    unfold Versions.Apart
    decide
/-- `depth` isn't the library's memory. -/
theorem away (n : BitVec 32) : ∀ q, bytes (depth.base (first n)) 4 q → ¬ bytes (BitVec.ofNat 64 errnoAt) 4 q := by
  rintro q ⟨i, hi, rfl⟩ ⟨j, hj, e⟩
  rw [there] at e
  have e := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, depthAt, errnoAt] at e
  omega

theorem witness (n : BitVec 32) (ok : valid pages (page n) sites home = true)
    (words : ∀ i < listing.count, (machine n).code (Layout.pc code.pc listing i) (listing.words i))
    (read : ReadOK (first n) (memory (first n)) (BitVec.ofNat 64 depthAt) 4 n) (readErrno : ReadOK (first n) (memory (first n)) (BitVec.ofNat 64 errnoAt) 4 (11#32)) :
    Joint.Example header .fixed true none none () (fun _ _ => True) (fun _ _ => 0) 0 (exactly value) := by
  have errno : ErrnoGiven lib [] (machine n) (first n) true (11#32) :=
    ⟨by decide, by decide, by decide, fun i hi => ⟨i, hi, rfl⟩,
      ⟨⟨readErrno.low, readErrno.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, readErrno.bytes j hj⟩⟩, writable n errnoAt (by decide) (by decide), readErrno.bytes⟩
  refine ⟨0, accessPlan, machine n, first n, lib, (), held n, ⟨rfl, by decide⟩, loaded words, safe ok, det ok, entered ok, by show home.toNat < 2^55; decide, ?_, ⟨[], _, fun _ => rfl, rfl, trivial⟩,
    nofun, nofun, nofun, trivial, nofun, nofun, ⟨nofun, nofun, trivial, trivial, nofun, ⟨given read, trivial⟩, trivial, trivial, trivial, errno, trivial, ⟨trivial, ?_⟩⟩, trivial, by show (0x2000#64).toNat % 16 = 0; decide, nofun, rfl,
    apart _ _, nofun, nofun, apart _ _, fun _ => ⟨fun _ => steady, fun _ => Iff.rfl⟩, nofun, nofun, fun _ => ⟨?_, ⟨?_, ?_, ?_⟩, trivial, trivial, nofun⟩, nofun, by unfold Header.Distinct; exact .nil⟩
  · change ((Vector.replicate 31 (0#64)).setIfInBounds 30 home)[30] = home
    simp
  · show CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FgtTpidrOff (IsaWitness.Std.Cycle.seeReset (first n)).regs
    unfold CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FgtTpidrOff
    rw [Tls.reset (d := args n)]
    right
    input_decide
  · intro a ha
    cases List.mem_singleton.mp ha
    show 0 < 4; decide
  · intro a ha
    cases List.mem_singleton.mp ha
    show 2^32 ≤ (depth.base (first n)).toNat
    rw [there]; decide
  · show 4 + 0 < 2^32; decide
  · simp [Long, held]

/-- 41 comes back as 42, and 42 stands in `depth`. -/
theorem answer41 : value (header.seen (first 41)) (held 41) = .returns ⟨42#32, (), holding 42#32 11#32, []⟩ := rfl
/-- The largest number: the function returns 0, as the C function does with unsigned numbers. -/
theorem answerMax : value (header.seen (first 0xffffffff#32)) (held 0xffffffff#32) = .returns ⟨0#32, (), holding 0#32 11#32, []⟩ := rfl
theorem runs (n : BitVec 32) (ok : valid pages (page n) sites home = true) (linked : linked (page n) sites (Layout.pc code.pc listing) listing.words listing.count = true)
    (d : ∀ j : Fin 4, page n (depthAt + j.val) = n.extractLsb' (8 * j.val) 8) (e : ∀ j : Fin 4, page n (errnoAt + j.val) = (11#32).extractLsb' (8 * j.val) 8) :
    Joint.Example header .fixed true none none () (fun _ _ => True) (fun _ _ => 0) 0 (exactly value) :=
  witness n ok (links (bytes := page n) (sites := sites) (pc := Layout.pc code.pc listing) (words := listing.words) (count := listing.count) (ret := home) linked)
    (Tls.readElement (d := args n) tls pages 0x4000f0#64 depthAt 4 n rfl (by decide +kernel) d) (Tls.readElement (d := args n) tls pages 0x4000f0#64 errnoAt 4 (11#32) rfl (by decide +kernel) e)
theorem returns : Joint.Example header .fixed true none none () (fun _ _ => True) (fun _ _ => 0) 0 (exactly value) :=
  runs 41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem wraps : Joint.Example header .fixed true none none () (fun _ _ => True) (fun _ _ => 0) 0 (exactly value) :=
  runs 0xffffffff#32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end CertiFFI.Card.Tests.ThreadEnter.Calls

namespace CertiFFI.Card.Tests.ThreadEnter
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000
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
  leaves i := i.elim0
  pointers _ _ h := nomatch h
  works _ := works
/-- `check` asks for the example under this name. -/
theorem Example.runs : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 0) 0 none (fun _ => exactly value) := result
end CertiFFI.Card.Tests.ThreadEnter
end
