/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.view_at.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! One call of `view_at` that meets every premise, in a file that lies at 0x80000000. The struct at 0x100000000: base = 0x90000000, begin = 0x70000015, size = 3. So the
bytes of the view, 97, 98, 99, stand at 0x100000015. The page of `base` itself is not mapped (`no_page`). -/
noncomputable section
namespace OpenDoor.view_at.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open Platform.Linked Steps.view_at
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev base : BitVec 64 := 0x80000000#64
abbrev home : BitVec 64 := 0x5000#64
abbrev viewAt : Nat := 0x100000000
abbrev textAt : Nat := 0x100000015
/-- The struct and the bytes as numbers, lowest byte first. -/
abbrev stored : BitVec (16 * 8) := 0x00000003700000150000000090000000#(16 * 8)
abbrev text : BitVec (3 * 8) := 0x636261#(3 * 8)
def page (i : Nat) : BitVec 8 :=
  if 0x80000260 ≤ i ∧ i < 0x80000288 then (listing.words ((i - 0x80000260) / 4)).extractLsb' (8 * ((i - 0x80000260) % 4)) 8 else
  if viewAt ≤ i ∧ i < viewAt + 16 then stored.extractLsb' (8 * (i - viewAt)) 8 else
  if textAt ≤ i ∧ i < textAt + 3 then text.extractLsb' (8 * (i - textAt)) 8 else 0
def sites : List Nat := (List.range 10).map (0x80000260 + 4 * ·)
def pages : Mapping := mappingFor sites viewAt [0x100000]
abbrev machine : Env := imageEnv page sites home
abbrev args : SynCore.Input := ⟨page, (((Vector.replicate 31 0).setIfInBounds 0 0x100000000).setIfInBounds 1 1).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev first : State := @Platform.Linked.state args pages 0x80000260#64
theorem checked : valid pages page sites home = true := by decide +kernel
theorem safe : machine.Safe := Platform.Linked.safe checked
theorem loaded : Claim.Loaded (OpenDoor.view_at.accessPlan base) machine [code base] :=
  OpenDoor.view_at.loaded (by decide) (by decide) (links (bytes := page) (sites := sites) (pc := Layout.pc (code base).pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel))
theorem entered : At machine (Layout.pc (code base).pc (code base).text 0) first := by
  have entry : Layout.pc (code base).pc (code base).text 0 = BitVec.ofNat 64 0x80000260 := by decide +kernel
  rw [entry]
  exact initialAt (d := args) (m := pages) (i := 0x80000260) rfl checked (by decide +kernel)
theorem x0 : arg 64 first 0 = 0x100000000#64 := by decide +kernel
theorem x1 : arg 64 first 1 = 1#64 := by decide +kernel

/-! ## The struct -/
theorem whole : ReadOK first (memory first) 0x100000000#64 16 stored :=
  readElement (d := args) pages 0x80000260#64 0x100000000 16 stored rfl (by decide +kernel) (by decide +kernel)
def fields : Contents view.parts := (#v[0x90000000#64], #v[0x70000015#32], #v[3#32], ())
theorem there : view.base first = 0x100000000#64 := x0
theorem holds0 : Versions.wordView (memory first) (view.base first + BitVec.ofNat 64 0) 8 0x90000000#64 := by
  rw [there, ← BitVec.ofNat_add]
  exact (readElement (d := args) pages 0x80000260#64 0x100000000 8 0x90000000#64 rfl (by decide +kernel) (by decide +kernel)).bytes
theorem holds1 : Versions.wordView (memory first) (view.base first + BitVec.ofNat 64 8) 4 0x70000015#32 := by
  rw [there, ← BitVec.ofNat_add]
  exact (readElement (d := args) pages 0x80000260#64 0x100000008 4 0x70000015#32 rfl (by decide +kernel) (by decide +kernel)).bytes
theorem holds2 : Versions.wordView (memory first) (view.base first + BitVec.ofNat 64 12) 4 3#32 := by
  rw [there, ← BitVec.ofNat_add]
  exact (readElement (d := args) pages 0x80000260#64 0x10000000c 4 3#32 rfl (by decide +kernel) (by decide +kernel)).bytes
theorem given : BlockGiven view machine first fields := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, Holds.field holds0 (Holds.field holds1 (Holds.field holds2 trivial)), valid_free _ (by decide) _⟩, fun h => absurd rfl h⟩
  · rw [there]; decide
  · rw [there]; decide
  · rw [there]; decide
  · rw [there]; exact ⟨⟨whole.low, whole.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, whole.bytes j hj⟩⟩

/-! ## The bytes of the view -/
theorem pointer : (Place.stored (.reg 0) 0).address first = 0x90000000#64 := given.pointer holds0
theorem begins : row.place.address first = 0x100000015#64 :=
  (Place.plus_address pointer (by decide) given.some holds1).trans (by decide)
def numbers : List (BitVec (1 * 8)) := [97, 98, 99]
theorem textWhole : ReadOK first (memory first) 0x100000015#64 3 text :=
  readElement (d := args) pages 0x80000260#64 0x100000015 3 text rfl (by decide +kernel) (by decide +kernel)
theorem number (i : Nat) (hi : i < 3) : memory first (0x100000015#64 + BitVec.ofNat 64 i) = some (numbers[i]'hi) := by
  rw [textWhole.bytes i hi]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
/-- What the array asks of any state. -/
theorem row_given {E : Env} {s : State} {xs : List (BitVec (1 * 8))} {p : BitVec 64} (at_ : row.place.address s = p)
    (count : (if view.base s = 0 then 0 else (Claim.Memory.number (memory s) (view.base s + BitVec.ofNat 64 12) 4).toNat) = xs.length)
    (low : p.toNat + 1 * xs.length ≤ 2^55) (read : Access.ReadGrant s p (1 * xs.length)) (words : StoreLoop.Words (memory s) p 1 xs) : ArrayGiven row E s xs :=
  ⟨count, at_ ▸ low, Nat.mod_one _, fun _ => at_ ▸ ⟨read, words⟩, fun h => absurd rfl h⟩
theorem givenText : ArrayGiven row machine first numbers := by
  refine row_given begins ?_ ?_ ⟨⟨by decide, textWhole.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, textWhole.bytes j hj⟩⟩ ?_
  · rw [number_of_view holds2, there]; decide
  · decide
  · intro i hi j hj
    have hj : j < 1 := hj
    obtain rfl : j = 0 := by omega
    show memory first (0x100000015#64 + BitVec.ofNat 64 (1 * i) + BitVec.ofNat 64 0) = _
    rw [Nat.one_mul, BitVec.add_zero, number i hi, List.getElem?_eq_getElem hi]
    exact congrArg some (by simp)

def held : header.Held := ⟨(fields, ()), (numbers, ()), (), (), (), (), ()⟩
theorem apart (meet : List (Nat × Nat × Meet)) (v w : Bool) {a p q : BitVec 64} (hp : p = 0x100000000#64) (hq : q = 0x100000015#64) :
    ApartAll meet [(⟨true, a, 0⟩ : Area), ⟨v, p, 16⟩, ⟨w, q, 1 * 3⟩] := by
  intro i j hi hj lt
  have three : j < 3 := hj
  rcases (by omega : i = 0 ∨ (i = 1 ∧ j = 2)) with rfl | ⟨rfl, rfl⟩
  · exact .inr (.inl fun _ _ => Nat.zero_le _)
  · refine .inr (.inl ?_)
    show Versions.Apart p 16 q 3
    subst hp hq; unfold Versions.Apart; decide
/-- The same for the areas that the claim names: nothing on the stack, the struct, the bytes. -/
theorem areas (meet : List (Nat × Nat × Meet)) (v w : Bool) : ApartAll meet [(⟨true, below first 0, 0⟩ : Area), ⟨v, view.base first, 16⟩, ⟨w, row.place.address first, 1 * 3⟩] :=
  apart meet v w (a := below first 0) (p := view.base first) (q := row.place.address first) there begins
theorem two_areas : header.argumentAreas first held = [⟨false, view.base first, 16⟩, ⟨false, row.place.address first, 1 * 3⟩] := rfl
theorem own_areas : Memory.areas first header.blocks held.blocks ++ arrayAreas first header.arrays held.arrays = [⟨false, view.base first, 16⟩, ⟨false, row.place.address first, 1 * 3⟩] := rfl
/-- All other lists of areas are empty in this statement. -/
theorem no_others : constantAreas 0 (guardData base header.guard ()) = [] ∧ constantAreas base (header.tables base) = [] ∧ variableAreas base header.vars = [] ∧ header.errnoArea Own.none = [] ∧
    structAreas first header.structs held.structs = [] ∧ bufferAreas first header.structs held.structs = [] ∧ textAreas first header.structs held.structs = [] ∧ listAreas first header.lists held.lists = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem inputs (g : Vector (BitVec 64) 31) : ∀ w ∈ header.inputs, w.ok g := by
  intro w hw
  have ok : ∀ w ∈ header.inputs, w.valid = [] := by decide
  exact .inl (ok w hw)
theorem call : Joint.Example header .anywhere true none none () allowed (fun _ _ => 0) 0 (exactly value) := by
  refine ⟨base, OpenDoor.view_at.accessPlan base, machine, first, Own.none, (), held, ⟨by decide, by decide⟩, loaded, safe, det checked, entered, by decide, by decide +kernel, ⟨[], _, fun _ => rfl, rfl, trivial⟩,
    nofun, nofun, nofun, trivial, nofun, nofun, ⟨nofun, nofun, trivial, trivial, inputs _, ⟨given, trivial⟩, ⟨givenText, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩, ?_, by decide +kernel, fun h => absurd rfl h, rfl, areas _ _ _,
    fun _ => ?_, nofun, by obtain ⟨a, b, c, d, e, f, g, h⟩ := no_others; rw [two_areas, a, b, c, d, e, f, g, h]; simp only [List.map_cons, List.map_nil, List.append_nil]; exact areas _ _ _, nofun, nofun, nofun, fun _ => ⟨?_, ⟨?_, ?_, ?_⟩, trivial, trivial, nofun⟩, nofun, by unfold Header.Distinct; decide⟩
  · exact .inl (by decide)
  · unfold Header.Small; decide +kernel
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · show 0 < 16; decide
    · cases List.mem_singleton.mp ha
      show 0 < 1 * 3; decide
  · intro a ha
    rw [own_areas] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · show 2^32 ≤ (view.base first).toNat
      rw [there]; decide
    · cases List.mem_singleton.mp ha
      dsimp only
      rw [begins]; decide
  · show 16 + (1 * 3 + 0) < 2^32; decide
  · simp [Long, held, numbers]
/-- Byte 1 of the view is 98. -/
theorem answer : value (header.seen first) held = .returns ⟨98#32, (), ⟨((), ()), ((), ()), (), (), (), ()⟩, []⟩ := by
  show End.returns _ = _
  have a : ((header.seen first).x 1).toNat = 1 := by show (arg 64 first 1).toNat = 1; rw [x1]; rfl
  rw [a]; rfl
/-- `pages.pages` are all pages that this example maps. The one of `base` is not among them. -/
theorem no_page : 0x90000000 / 4096 ∉ pages.pages := by decide +kernel
end OpenDoor.view_at.Example

namespace OpenDoor.view_at
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000
/-- THE STATEMENT, for every load address and every view, and its certificate. -/
theorem result : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] allowed (fun _ _ => 0) 0 none (fun _ => exactly value) where
  sound := sound
  settled := nofun
  fair _ := trivial
  outside _ _ _ := ⟨⟨nofun, nofun⟩, nofun, nofun⟩
  aligned _ _ _ := (by decide +kernel : alignedBoth [] [] header.coded header.arrays (code 0) [] = true)
  byArguments := by decide +kernel
  dataAligned := by decide +kernel
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  returns := ⟨(), Example.call⟩
  leaves i := i.elim0
  pointers _ _ h := nomatch h
  works := works
/-- One ordinary call meets every condition. -/
theorem Example.runs : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] allowed (fun _ _ => 0) 0 none (fun _ => exactly value) := result
end OpenDoor.view_at
end
