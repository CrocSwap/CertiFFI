/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Stderr.Which.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.PlatformOutput

noncomputable section
namespace CertiFFI.Card.Tests.Stderr.Which
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open Platform.Linked
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Example
abbrev base : BitVec 64 := 0x100000000#64
abbrev home : BitVec 64 := 0x5000#64
def page (i : Nat) : BitVec 8 :=
  if 0x100000890 ≤ i ∧ i < 0x1000008b4 then (listing.words ((i - 0x100000890) / 4)).extractLsb' (8 * ((i - 0x100000890) % 4)) 8 else
  if 0x10001ffd0 ≤ i ∧ i < 0x10001ffd0 + 8 then (0x100020000#64).extractLsb' (8 * (i - 0x10001ffd0)) 8 else
  if 0x100020000 ≤ i ∧ i < 0x100020000 + 8 then (0x1111#64).extractLsb' (8 * (i - 0x100020000)) 8 else
  if 0x10001ffe0 ≤ i ∧ i < 0x10001ffe0 + 8 then (0x100020008#64).extractLsb' (8 * (i - 0x10001ffe0)) 8 else
  if 0x100020008 ≤ i ∧ i < 0x100020008 + 8 then (0x2222#64).extractLsb' (8 * (i - 0x100020008)) 8 else
  0
def sites : List Nat := (List.range 9).map (0x100000890 + 4 * ·)
def pages : Mapping := mappingFor sites 0x10001ffd0 [0x100020]
abbrev machine : Env := imageEnv page sites home
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 1).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev first : State := @Platform.Linked.state args pages 0x100000890#64
theorem checked : valid pages page sites home = true := by decide +kernel
theorem safe : machine.Safe := Platform.Linked.safe checked
theorem placed : Claim.Loaded (CertiFFI.Card.Tests.Stderr.Which.accessPlan base) machine [code base] :=
  CertiFFI.Card.Tests.Stderr.Which.loaded (by decide) (by decide) (links (bytes := page) (sites := sites)
    (pc := Layout.pc (code base).pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel))
theorem entered : At machine (Layout.pc (code base).pc (code base).text 0) first := by
  have entry : Layout.pc (code base).pc (code base).text 0 = BitVec.ofNat 64 0x100000890 := by decide +kernel
  rw [entry]
  exact initialAt (d := args) (m := pages) (i := 0x100000890) rfl checked (by decide +kernel)

theorem supply {p : Place} {n : Nat} {v : BitVec (n * 8)} (r : ReadOK first (memory first) (p.address first) n v)
    (nz : p.address first ≠ 0) (al : (p.address first).toNat % n = 0) :
    BlockGiven (cell p n) machine first (#v[v], ()) := by
  refine ⟨nz, r.low, al, fun _ => ⟨⟨⟨r.low, r.normal⟩, ?_⟩, ⟨?_, trivial⟩, ⟨fun _ _ => .inl rfl, trivial⟩⟩, fun h => absurd rfl h⟩
  · intro j hj
    show (memory first (p.address first + BitVec.ofNat 64 j)).isSome
    rw [r.bytes j hj]; rfl
  · intro i hi
    have hi : i < 1 := hi
    obtain rfl : i = 0 := by omega
    change Versions.wordView _ (p.address first + BitVec.ofNat 64 (0 + n * 0)) n v
    rw [Nat.mul_zero, Nat.add_zero, BitVec.add_zero]
    exact r.bytes

theorem read0 : ReadOK first (memory first) 0x10001ffd0#64 8 0x100020000#64 :=
  readElement (d := args) pages 0x100000890#64 0x10001ffd0 8 0x100020000#64 rfl (by decide +kernel) (by decide +kernel)
theorem addr0 : (slot 0x1f740).base first = 0x10001ffd0#64 := by
  decide +kernel
theorem given0 : BlockGiven (slot 0x1f740) machine first (#v[0x100020000#64], ()) := by
  have eq : (slot 0x1f740).place.address first = _ := addr0
  apply supply
  · rw [eq]; exact read0
  · rw [eq]; decide
  · rw [eq]; decide
theorem read1 : ReadOK first (memory first) 0x100020000#64 8 0x1111#64 :=
  readElement (d := args) pages 0x100000890#64 0x100020000 8 0x1111#64 rfl (by decide +kernel) (by decide +kernel)
theorem addr1 : (object 0x1f740 8).base first = 0x100020000#64 := by
  change (Place.stored _ _).address first = _
  conv => lhs; rw [Place.address]
  have e : (Place.start 0x1f740).address first = _ := addr0
  rw [e, ite_eq_right (by decide), BitVec.add_zero]
  exact number_of_view read0.bytes
theorem given1 : BlockGiven (object 0x1f740 8) machine first (#v[0x1111#64], ()) := by
  have eq : (object 0x1f740 8).place.address first = _ := addr1
  apply supply
  · rw [eq]; exact read1
  · rw [eq]; decide
  · rw [eq]; decide
theorem read2 : ReadOK first (memory first) 0x10001ffe0#64 8 0x100020008#64 :=
  readElement (d := args) pages 0x100000890#64 0x10001ffe0 8 0x100020008#64 rfl (by decide +kernel) (by decide +kernel)
theorem addr2 : (slot 0x1f750).base first = 0x10001ffe0#64 := by
  decide +kernel
theorem given2 : BlockGiven (slot 0x1f750) machine first (#v[0x100020008#64], ()) := by
  have eq : (slot 0x1f750).place.address first = _ := addr2
  apply supply
  · rw [eq]; exact read2
  · rw [eq]; decide
  · rw [eq]; decide
theorem read3 : ReadOK first (memory first) 0x100020008#64 8 0x2222#64 :=
  readElement (d := args) pages 0x100000890#64 0x100020008 8 0x2222#64 rfl (by decide +kernel) (by decide +kernel)
theorem addr3 : (object 0x1f750 8).base first = 0x100020008#64 := by
  change (Place.stored _ _).address first = _
  conv => lhs; rw [Place.address]
  have e : (Place.start 0x1f750).address first = _ := addr2
  rw [e, ite_eq_right (by decide), BitVec.add_zero]
  exact number_of_view read2.bytes
theorem given3 : BlockGiven (object 0x1f750 8) machine first (#v[0x2222#64], ()) := by
  have eq : (object 0x1f750 8).place.address first = _ := addr3
  apply supply
  · rw [eq]; exact read3
  · rw [eq]; decide
  · rw [eq]; decide
def held : header.Held := ⟨((#v[0x100020000#64], ()), (#v[0x1111#64], ()), (#v[0x100020008#64], ()), (#v[0x2222#64], ()), ()), (), (), (), (), (), ()⟩
def regions : List Area := [⟨false,0x10001ffd0#64,8⟩, ⟨false,0x100020000#64,8⟩, ⟨false,0x10001ffe0#64,8⟩, ⟨false,0x100020008#64,8⟩]
theorem regions_eq : header.argumentAreas first held = regions := by
  change [⟨false,(slot 0x1f740).base first,8⟩, ⟨false,(object 0x1f740 8).base first,8⟩, ⟨false,(slot 0x1f750).base first,8⟩, ⟨false,(object 0x1f750 8).base first,8⟩] = regions
  rw [addr0, addr1, addr2, addr3]
  rfl
theorem apart (w : Bool) (meet : List (Nat × Nat × Meet)) :
    ApartAll meet (⟨true, below first 0, 0⟩ :: regions.map fun a => {a with written := w}) := by
  have sep : ∀ i j : Fin regions.length, i.val < j.val → ∀ k : Fin regions[j].size,
      regions[i].size ≤ (regions[j].start + BitVec.ofNat 64 k.val - regions[i].start).toNat := by decide +kernel
  intro i j hi hj lt
  refine .inr (.inl ?_)
  cases i with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [List.length_cons, List.length_map, Nat.succ_lt_succ_iff] at hi hj lt
      simp only [List.getElem_cons_succ, List.getElem_map]
      exact fun k hk => sep ⟨i,hi⟩ ⟨j,hj⟩ lt ⟨k,hk⟩

theorem inputs (g : Vector (BitVec 64) 31) : ∀ w ∈ header.inputs, w.ok g := by
  intro w hw
  have ok : ∀ w ∈ header.inputs, w.valid = [] := by decide
  exact .inl (ok w hw)

theorem call : Joint.Example header .anywhere true none none () allowed (fun _ _ => 0) 0 (exactly value) := by
  have sep := apart
  rw [← regions_eq] at sep
  refine ⟨base, CertiFFI.Card.Tests.Stderr.Which.accessPlan base, machine, first, Own.none, (), held,
    ⟨by decide, by decide⟩, placed, safe, det checked, entered, by decide, by decide +kernel,
    ⟨[], _, fun _ => rfl, rfl, trivial⟩, nofun, nofun, nofun, trivial, nofun, nofun,
    ⟨nofun, nofun, trivial, trivial, inputs _, ⟨given0, given1, given2, given3, trivial⟩, trivial, trivial, trivial, trivial, trivial, trivial⟩,
    trivial, by decide +kernel, fun h => absurd rfl h, rfl, sep false _, fun _ => ?_, nofun, sep true _,
    nofun, nofun, nofun, fun _ => ⟨?_, ⟨?_, ?_, trivial⟩, trivial, trivial, nofun⟩, nofun, by unfold Header.Distinct; decide⟩
  · unfold Header.Small; decide +kernel
  · rw [regions_eq]; decide +kernel
  · change ∀ a ∈ header.argumentAreas first held, 2^32 ≤ a.start.toNat
    rw [regions_eq]; decide +kernel
  · change ((header.argumentAreas first held).map (·.size)).sum < 2^32
    rw [regions_eq]; decide +kernel

theorem observed : resultWord (header.seen first) held = 0x1111#64 := by decide +kernel
end Example

theorem result : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] allowed (fun _ _ => 0) 0 none (fun _ => exactly value) where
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

#print axioms Example.checked
#print axioms Example.safe
#print axioms Example.placed
#print axioms Example.entered
#print axioms Example.supply
#print axioms Example.read0
#print axioms Example.addr0
#print axioms Example.given0
#print axioms Example.read1
#print axioms Example.addr1
#print axioms Example.given1
#print axioms Example.read2
#print axioms Example.addr2
#print axioms Example.given2
#print axioms Example.read3
#print axioms Example.addr3
#print axioms Example.given3
#print axioms Example.regions_eq
#print axioms Example.apart
#print axioms Example.inputs
#print axioms Example.call
#print axioms Example.observed
#print axioms result

theorem Example.runs : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] allowed (fun _ _ => 0) 0 none (fun _ => exactly value) := result
#print axioms Example.runs
end CertiFFI.Card.Tests.Stderr.Which
end
