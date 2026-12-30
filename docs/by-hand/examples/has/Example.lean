/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.has.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.PlatformConstants
/-! One call in which all premises hold together, and the certificate. Three items at 2^32 with the numbers 7, 9, 11; the second in the list stands last in memory. Asked for: 9. The answer is 1. -/
noncomputable section
namespace OpenDoor.has
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open Steps.has
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Example
abbrev home : BitVec 64 := 0x5000#64
/-- From 2^32 on, 8 bytes each: `next` and `number` of the items at 0, 16 and 32. -/
def cells : List (BitVec 64) := [0x100000020, 7, 0, 11, 0x100000010, 9]
def page (i : Nat) : BitVec 8 :=
  if 0x10000870 ≤ i ∧ i < 0x1000089c then (listing.words ((i - 0x10000870) / 4)).extractLsb' (8 * (i % 4)) 8 else
  if 0x100000000 ≤ i ∧ i < 0x100000030 then (cells[(i - 0x100000000) / 8]?.getD 0).extractLsb' (8 * (i % 8)) 8 else 0
def sites : List Nat := (List.range 11).map (0x10000870 + 4 * ·)
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [1]
abbrev machine := Platform.Linked.outputEnv page sites home 7648 544
theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 7648 ∨ 7648 + 544 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
abbrev input : SynCore.Input := ⟨page, (((Vector.replicate 31 0).setIfInBounds 0 0x100000000).setIfInBounds 1 9).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev s0 : State := @Platform.Linked.state input mapping 0x10000870#64
theorem fn_code : ∀ i < listing.count, machine.code (site image i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := site image) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
theorem entered : At machine (site image 0) s0 := Platform.Linked.initialAt (d := input) (i := 0x10000870) rfl checked (by decide +kernel)
theorem a0 : arg 64 s0 0 = 0x100000000#64 := by rw [arg_64 s0 0 (by decide)]; decide +kernel
theorem a1 : arg 64 s0 1 = 9#64 := by rw [arg_64 s0 1 (by decide)]; decide +kernel
/-! ## The 48 bytes from 2^32 on -/
theorem all_ : ReadOK s0 (memory s0) 0x100000000#64 48 (Versions.pack (fun j => page (0x100000000 + j)) 48) :=
  Platform.Linked.readElement (d := input) mapping 0x10000870#64 0x100000000 48 _ rfl (Platform.Linked.Mapping.rangeOK_of_readPagesOK (by decide +kernel)) fun j =>
    (Versions.pack_byte (fun j => page (0x100000000 + j)) j.isLt).symm
theorem byte_ (j : Nat) (h : j < 48) : memory s0 (0x100000000#64 + BitVec.ofNat 64 j) = some (page (0x100000000 + j)) :=
  (all_.bytes j h).trans (congrArg some (Versions.pack_byte _ h))
theorem grant : Access.ReadGrant s0 0x100000000#64 48 := ⟨⟨all_.low, all_.normal⟩, fun j h => by
  show (memory s0 _).isSome
  rw [byte_ j h]; rfl⟩
theorem view (off : Nat) (d : BitVec 64) (fit : off + 8 ≤ 48) (eq : ∀ j : Fin 8, page (0x100000000 + (off + j.val)) = d.extractLsb' (8 * j.val) 8) :
    Versions.wordView (memory s0) (0x100000000#64 + BitVec.ofNat 64 off) 8 d := by
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, byte_ _ (by omega)]
  exact congrArg some (eq ⟨j, hj⟩)
theorem p0 : ptr s0 0 = 0x100000000#64 := a0
theorem step {i : Nat} {p q : BitVec 64} (old : ptr s0 i = p) (ne : p ≠ 0) (v : Versions.wordView (memory s0) (p + 0#64) 8 q) : ptr s0 (i + 1) = q := by
  have e : ptr s0 i ≠ 0 := old ▸ ne
  have h : ptr s0 (i + 1) = number (memory s0) (ptr s0 i + 0#64) 8 := ite_eq_right e
  rw [h, old]
  exact number_of_view v
theorem p1 : ptr s0 1 = 0x100000020#64 := step p0 (by decide) (view 0 _ (by decide) (by decide +kernel))
theorem p2 : ptr s0 2 = 0x100000010#64 := step p1 (by decide) (view 32 _ (by decide) (by decide +kernel))
theorem p3 : ptr s0 3 = 0 := step p2 (by decide) (view 16 _ (by decide) (by decide +kernel))
/-! ## The call -/
def item (next number : BitVec 64) : Item := ((show Vector (BitVec 64) 1 from #v[next]), (show Vector (BitVec 64) 1 from #v[number]), ())
def ns : List Item := [item 0x100000020 7, item 0x100000010 9, item 0 11]
theorem node (i off : Nat) (q x : BitVec 64) (here : ptr s0 i = 0x100000000#64 + BitVec.ofNat 64 off) (fit : off + 16 ≤ 48) (al : off % 8 = 0)
    (v0 : ∀ j : Fin 8, page (0x100000000 + (off + 0 + j.val)) = q.extractLsb' (8 * j.val) 8) (v1 : ∀ j : Fin 8, page (0x100000000 + (off + 8 + j.val)) = x.extractLsb' (8 * j.val) 8) :
    BlockGiven (items.at i) machine s0 (item q x) := by
  have eq : (items.at i).base s0 = 0x100000000#64 + BitVec.ofNat 64 off := here
  have small : (0x100000000#64 + BitVec.ofNat 64 off).toNat = 0x100000000 + off := by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have w0 := view (off + 0) q (by omega) v0
  have w1 := view (off + 8) x (by omega) v1
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at w0 w1
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, ⟨?_, ?_, trivial⟩, fun _ _ => .inl rfl, fun _ _ => .inl rfl, trivial⟩, fun h => absurd rfl h⟩
  all_goals rw [eq]
  · intro z; rw [z] at small; change 0 = _ at small; omega
  · exact (grant.sub off 16 fit).low
  · rw [small]; show _ % 8 = 0; omega
  · exact grant.sub off 16 fit
  · intro j hj
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    exact w0
  · intro j hj
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    exact w1
theorem list_given : ListGiven items machine s0 ns := by
  refine ⟨⟨?_, p3⟩, ?_⟩ <;> intro i hi <;> change i < 3 at hi <;> rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · change ptr s0 0 ≠ 0; rw [p0]; decide
  · change ptr s0 1 ≠ 0; rw [p1]; decide
  · change ptr s0 2 ≠ 0; rw [p2]; decide
  · exact node 0 0 _ _ p0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact node 1 32 _ _ p1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact node 2 16 _ _ p2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
/-- No function of the C library is called: nobody has memory of its own. -/
def own : Own := { bytes := fun _ _ => False, errno := 0, given := fun _ _ _ => False, whole := fun _ => False, comes := fun _ _ _ _ => False }
def held : header.Held := ⟨(), (), (), (), (), (), (ns, ())⟩
theorem list_areas : listAreas s0 [items] (ns, ()) = [⟨false, 0x100000000#64, 16⟩, ⟨false, 0x100000020#64, 16⟩, ⟨false, 0x100000010#64, 16⟩] := by
  change ([⟨false, ptr s0 0, 16⟩, ⟨false, ptr s0 1, 16⟩, ⟨false, ptr s0 2, 16⟩] : List Area) = _
  rw [p0, p1, p2]
theorem areas_ : header.allAreas 0 s0 () 0 held = [⟨true, 0x2000#64, 0⟩, ⟨false, 0x100000000#64, 16⟩, ⟨false, 0x100000020#64, 16⟩, ⟨false, 0x100000010#64, 16⟩] := by
  show (⟨true, below s0 0, 0⟩ : Area) :: listAreas s0 [items] (ns, ()) = _
  rw [list_areas]; rfl
theorem answer_ : value (header.seen s0) held (answer 1#32) := by
  show _ = answer (if (ns.map Item.number).contains (arg 64 s0 1) then 1 else 0)
  rw [a1]; rfl
theorem example_ : Joint.Example header .fixed true none none () (fun _ _ => True) (fun _ _ => 0) 0 value := by
  refine ⟨0, accessPlan, machine, s0, own, (), held, ⟨rfl, by decide⟩, loaded fn_code, safe, Platform.Linked.det checked, entered, by decide, by decide +kernel,
    ⟨[], _, fun _ => rfl, answer_, trivial⟩, nofun, nofun, nofun, trivial, nofun, nofun, ⟨nofun, nofun, trivial, trivial, nofun, trivial, trivial, trivial, trivial, trivial, trivial, ⟨list_given, trivial⟩⟩,
    trivial, by decide, fun h => absurd rfl h, rfl, ?_, nofun, nofun, ?_, nofun, nofun, nofun, ?_, nofun, by unfold Header.Distinct; decide⟩
  · show ApartAll [] (header.allAreas 0 s0 () 0 held ++ [])
    rw [areas_]
    exact Platform.Linked.apart_known (by decide)
  · show ApartAll (oneRoot [] []) ((⟨true, below s0 0, 0⟩ : Area) :: (listAreas s0 [items] (ns, ())).map (fun a => { a with written := true }))
    rw [list_areas]
    exact Platform.Linked.apart_known (by decide)
  · intro _
    refine ⟨(by intro a m; cases m), ⟨(by intro a m; cases m), by decide, trivial⟩, trivial, ⟨show 2 ≤ 3 by decide, trivial⟩, ?_⟩
    show ∀ a ∈ listAreas s0 [items] (ns, ()), 2^32 ≤ a.start.toNat
    rw [list_areas]; decide
end Example
/-- THE CERTIFICATE. No assumption about another function. -/
theorem result : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 0) 0 none (fun _ => value) (fun _ _ => []) where
  sound := sound
  settled := nofun
  fair _ := trivial
  outside := ⟨⟨nofun, nofun⟩, nofun, nofun⟩
  aligned := by show (alignedFor header.arrays (header.code 0) && (header.reaches 0).all Code.aligned) = true; decide +kernel
  byArguments := rfl
  dataAligned := by decide
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := by decide
  returns := ⟨(), Example.example_⟩
  leaves i := i.elim0
  pointers k a h p := by cases k <;> cases h
  works _ := works
theorem Example.runs : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 0) 0 none (fun _ => value) (fun _ _ => []) := result
end OpenDoor.has
end
