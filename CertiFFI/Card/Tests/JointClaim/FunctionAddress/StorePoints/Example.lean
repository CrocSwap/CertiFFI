/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.FunctionAddress.StorePoints.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
noncomputable section
namespace CertiFFI.Card.Tests.FunctionAddress.StorePoints.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open Platform.Linked Steps.store
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev base : BitVec 64 := 0x80000000#64
abbrev home : BitVec 64 := 0x5000#64
abbrev dataAt : Nat := 0x100000ff0
abbrev stored : BitVec (16 * 8) := 0x00000000000000080000000000000007#(16 * 8)
def page (i : Nat) : BitVec 8 :=
  if 0x800005f0 ≤ i ∧ i < 0x80000600 then (listing.words ((i - 0x800005f0) / 4)).extractLsb' (8 * ((i - 0x800005f0) % 4)) 8 else
  if dataAt ≤ i ∧ i < dataAt + 16 then stored.extractLsb' (8 * (i - dataAt)) 8 else 0
def sites : List Nat := (List.range 4).map (0x800005f0 + 4 * ·)
def pages : Mapping := mappingFor sites dataAt [0x100000]
abbrev machine : Env := outputEnv page sites home dataAt 16
abbrev args : SynCore.Input := ⟨page, (((Vector.replicate 31 0).setIfInBounds 0 0x100000ff0).setIfInBounds 1 0x800005f0).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev first : State := @Platform.Linked.state args pages 0x800005f0#64
theorem checked : valid pages page sites home = true := by decide +kernel
#print axioms checked

theorem safe : machine.Safe := by
  apply outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ dataAt ∨ dataAt + 16 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
#print axioms safe

theorem loaded : Claim.Loaded (CertiFFI.Card.Tests.FunctionAddress.StorePoints.accessPlan base) machine [code base] :=
  CertiFFI.Card.Tests.FunctionAddress.StorePoints.loaded (by decide) (by decide) (links (bytes := page) (sites := sites) (pc := Layout.pc (code base).pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel))
#print axioms loaded

theorem entered : At machine (Layout.pc (code base).pc (code base).text 0) first := by
  have entry : Layout.pc (code base).pc (code base).text 0 = BitVec.ofNat 64 0x800005f0 := by decide +kernel
  rw [entry]
  exact initialAt (d := args) (m := pages) (i := 0x800005f0) rfl checked (by decide +kernel)
#print axioms entered

theorem x0 : arg 64 first 0 = 0x100000ff0#64 := by decide +kernel
#print axioms x0

/-! ## The struct -/
theorem window : pages.outputOK dataAt 16 = true := by decide +kernel
#print axioms window

theorem whole : ReadOK first (memory first) 0x100000ff0#64 16 stored :=
  readElement (d := args) pages 0x800005f0#64 0x100000ff0 16 stored rfl (by decide +kernel) (by decide +kernel)
#print axioms whole

theorem writable : Access.WriteGrant machine first 0x100000ff0#64 16 := by
  have all := Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := home) 0x800005f0#64 window dataAt 16 (by decide) (by decide)
  refine ⟨⟨all.access.low, all.normal⟩, fun j hj => ?_, all.inW⟩
  show StoreAccess first (BitVec.ofNat 64 dataAt + BitVec.ofNat 64 j) 1
  rw [← BitVec.ofNat_add]
  exact (Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := home) 0x800005f0#64 window (dataAt + j) 1 (by omega) (by omega)).access
#print axioms writable

def fields : Contents row.parts := (#v[7#64], #v[8#64], ())
theorem there : row.base first = BitVec.ofNat 64 0x100000ff0 := x0
#print axioms there

theorem holds0 : Versions.wordView (memory first) (row.base first + BitVec.ofNat 64 0) 8 7#64 := by
  rw [there, ← BitVec.ofNat_add]
  exact (readElement (d := args) pages 0x800005f0#64 0x100000ff0 8 7#64 rfl (by decide +kernel) (by decide +kernel)).bytes
#print axioms holds0

theorem holds1 : Versions.wordView (memory first) (row.base first + BitVec.ofNat 64 8) 8 8#64 := by
  rw [there, ← BitVec.ofNat_add]
  exact (readElement (d := args) pages 0x800005f0#64 0x100000ff8 8 8#64 rfl (by decide +kernel) (by decide +kernel)).bytes
#print axioms holds1

theorem given : BlockGiven row machine first fields := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, (Holds.field holds0 (Holds.field holds1 trivial)), valid_free _ (by decide) _⟩, fun _ => by rw [there]; exact writable⟩
  · rw [there]; decide
  · rw [there]; decide
  · rw [there]; decide
  · rw [there]; exact ⟨⟨whole.low, whole.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, whole.bytes j hj⟩⟩
#print axioms given

def held : header.Held := ⟨(fields, ()), (), (), (), (), (), ()⟩
theorem apart (s : State) (a : Area) (meet : List (Nat × Nat × Meet)) : ApartAll meet [⟨true, below s 0, 0⟩, a] := by
  intro i j hi hj lt
  have two : j < 2 := hj
  obtain rfl : i = 0 := by omega
  exact .inr (.inl fun _ _ => Nat.zero_le _)
#print axioms apart

theorem inputs (g : Vector (BitVec 64) 31) : ∀ w ∈ header.inputs, w.ok g := by
  intro w hw
  have ok : ∀ w ∈ header.inputs, w.valid = [] := by decide
  exact .inl (ok w hw)
#print axioms inputs

theorem x1 : arg 64 first 1 = base + 0x5f0 := by decide +kernel
#print axioms x1

theorem call : Joint.Example header .anywhere true none none ()
    (header.HoldsMoved .anywhere none allowed (fun _ _ => 0) value fun _ _ => [])
    (fun _ _ => 0) 0 value := by
  refine ⟨base, CertiFFI.Card.Tests.FunctionAddress.StorePoints.accessPlan base, machine, first, Own.none, (), held, ⟨by decide, by decide⟩, loaded, safe, det checked, entered, by decide, by decide +kernel, ⟨[], _, fun _ => rfl, rfl, trivial⟩,
    nofun, nofun, nofun, trivial, nofun, nofun, ⟨nofun, fun p hp => by cases List.mem_singleton.mp hp; exact x1, trivial, trivial, inputs _, ⟨given, trivial⟩, trivial, trivial, trivial, trivial, trivial, trivial⟩,
    .intro trivial fun _ _ _ _ _ => ⟨trivial, rfl, rfl, [], _, fun _ => rfl, rfl, trivial⟩,
    by decide +kernel, fun h => absurd rfl h, rfl, apart _ _ _,
    fun _ => ?_, nofun, apart _ _ _, nofun, nofun, nofun, fun _ => ⟨?_, ⟨?_, ?_, ?_⟩, trivial, trivial, nofun⟩, nofun, by unfold Header.Distinct; decide⟩
  · unfold Header.Small; decide +kernel
  · intro a ha
    cases List.mem_singleton.mp ha
    show 0 < 16; decide
  · intro a ha
    cases List.mem_singleton.mp ha
    show 2^32 ≤ (arg 64 first 0).toNat
    rw [x0]; decide
  · show 16 + 0 < 2^32; decide
  · simp [Long]
#print axioms call

end CertiFFI.Card.Tests.FunctionAddress.StorePoints.Example

namespace CertiFFI.Card.Tests.FunctionAddress.StorePoints
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000
/-- THE STATEMENT, for every load address with the incoming x1 pointing to store, and its certificate. -/
theorem result : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] allowed (fun _ _ => 0) 0 none (fun _ => value) where
  sound := sound
  settled := nofun
  fair _ := trivial
  outside _ _ _ := ⟨⟨nofun, nofun⟩, nofun, nofun⟩
  aligned _ _ _ := named
  byArguments := by decide +kernel
  dataAligned := by decide +kernel
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  returns := ⟨(), Example.call⟩
  leaves i := i.elim0
  pointers _ _ h := nomatch h
  works := works
#print axioms result

/-- One ordinary call meets every condition. -/
theorem Example.runs : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] allowed (fun _ _ => 0) 0 none (fun _ => value) := result
#print axioms Example.runs

end CertiFFI.Card.Tests.FunctionAddress.StorePoints
end
