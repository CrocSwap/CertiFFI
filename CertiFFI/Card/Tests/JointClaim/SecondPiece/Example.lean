/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.SecondPiece.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.PlatformConstants
/-! One call in which all premises hold together, and the certificate. Two pieces at 2^32: the first one has 0 bytes, and its pointer is 2^60, where no program can read; the second one has the bytes 7 and 9, right behind the pieces.
The function writes one byte, on the next page. The answer is 7. -/
noncomputable section
namespace CertiFFI.Card.Tests.SecondPiece
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 200000
namespace Example
abbrev code := CertiFFI.Card.Tests.SecondPiece.code
abbrev listing := CertiFFI.Card.Tests.SecondPiece.listing
abbrev home : BitVec 64 := 0x5000#64
/-- Where the function writes its byte. -/
abbrev outAt : Nat := 0x100001000
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def words_ : List (BitVec 32) := (List.range listing.count).map listing.words
/-- From 2^32 on, 8 bytes each: for each piece `data` and `len`; at 0x20 the bytes of the second piece. -/
def cells : List (BitVec 64) := [0x1000000000000000, 0, 0x100000020, 2, 0x0907]
def page (i : Nat) : BitVec 8 :=
  if 0x10000830 ≤ i ∧ i < 0x1000084c then wordByte words_ (i - 0x10000830) else
  if 0x100000000 ≤ i ∧ i < 0x100000028 then (cells[(i - 0x100000000) / 8]?.getD 0).extractLsb' (8 * ((i - 0x100000000) % 8)) 8 else 0
def sites : List Nat := (List.range 7).map (0x10000830 + 4 * ·)
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [outAt / 4096]
abbrev machine := Platform.Linked.outputEnv page sites home outAt 1
theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ outAt ∨ outAt + 1 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
abbrev args (a b : BitVec 64) : SynCore.Input := ⟨page, (((Vector.replicate 31 0).setIfInBounds 0 a).setIfInBounds 1 b).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev start (a b : BitVec 64) : State := @Platform.Linked.state (args a b) mapping 0x10000830#64
theorem fn_code : ∀ i < listing.count, machine.code (Layout.pc code.pc listing i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
theorem entered (a b : BitVec 64) : At machine (Layout.pc code.pc code.text 0) (start a b) := by
  have h := Platform.Linked.initialAt (d := args a b) (i := 0x10000830) rfl checked (by decide +kernel)
  exact (show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x10000830 by decide +kernel) ▸ h
abbrev s0 : State := start 0x100000000#64 (BitVec.ofNat 64 outAt)
theorem sp : s0.regs.SP_EL0 = 0x2000#64 := rfl
theorem a0 : arg 64 s0 0 = 0x100000000#64 := by rw [arg_64 s0 0 (by decide)]; decide +kernel
theorem a1 : arg 64 s0 1 = BitVec.ofNat 64 outAt := by rw [arg_64 s0 1 (by decide)]; decide +kernel

/-! ## The byte that is written -/
theorem writable : mapping.outputOK outAt 1 = true := by decide +kernel
theorem byte_given : ArrayGiven out machine s0 [0] := by
  have at_ : out.place.address s0 = BitVec.ofNat 64 outAt := a1
  refine ⟨rfl, ?_, Nat.mod_one _, fun h => ?_, fun _ => ?_⟩
  · rw [at_]; decide
  · rcases h with h | h <;> cases h
  · rw [at_]
    have w := fun j (h : j < 1) => Platform.Linked.Mapping.outputWindow (d := args 0x100000000#64 (BitVec.ofNat 64 outAt)) (bytes := page) (sites := sites) (ret := home) 0x10000830#64 writable (outAt + j) 1 (by omega) (by omega)
    have z := w 0 Nat.one_pos
    refine ⟨⟨z.access.low, z.normal⟩, fun j hj => ?_, z.inW⟩
    rw [← BitVec.ofNat_add]; exact (w j hj).access

/-! ## The 40 bytes from 2^32 on -/
theorem all_ : ReadOK s0 (memory s0) 0x100000000#64 40 (Versions.pack (fun j => page (0x100000000 + j)) 40) :=
  Platform.Linked.readElement (d := args 0x100000000#64 (BitVec.ofNat 64 outAt)) mapping 0x10000830#64 0x100000000 40 _ rfl (Platform.Linked.Mapping.rangeOK_of_readPagesOK (by decide +kernel)) fun j =>
    (Versions.pack_byte (fun j => page (0x100000000 + j)) j.isLt).symm
theorem byte_ (j : Nat) (h : j < 40) : memory s0 (0x100000000#64 + BitVec.ofNat 64 j) = some (page (0x100000000 + j)) :=
  (all_.bytes j h).trans (congrArg some (Versions.pack_byte _ h))
theorem grant : Access.ReadGrant s0 0x100000000#64 40 := ⟨⟨all_.low, all_.normal⟩, fun j h => by
  show (memory s0 _).isSome
  rw [byte_ j h]; rfl⟩
theorem view (off n : Nat) (d : BitVec (n * 8)) (fit : off + n ≤ 40) (eq : ∀ j : Fin n, page (0x100000000 + (off + j.val)) = d.extractLsb' (8 * j.val) 8) :
    Versions.wordView (memory s0) (0x100000000#64 + BitVec.ofNat 64 off) n d := by
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, byte_ _ (by omega)]
  exact congrArg some (eq ⟨j, hj⟩)

/-- Areas at known addresses; two that are only read may lie on each other. -/
theorem apart_or_read {meet : List (Nat × Nat × Meet)} {all : List Area}
    (h : all.Pairwise fun a b => (a.written = false ∧ b.written = false) ∨ (a.start.toNat + a.size ≤ b.start.toNat ∧ b.start.toNat + b.size ≤ 2^64) ∨ (b.start.toNat + b.size ≤ a.start.toNat ∧ a.start.toNat + a.size ≤ 2^64)) : ApartAll meet all := by
  intro i j hi hj lt
  rcases List.pairwise_iff_getElem.mp h i j hi hj lt with r | one
  · exact .inl r
  refine .inr (.inl ?_)
  intro k hk
  have := all[i].start.isLt
  have := all[j].start.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-! ## The call -/
def row (p l : BitVec 64) (b : List (BitVec 8)) : StructRow pieces :=
  { fields := ((show Vector (BitVec 64) 1 from #v[p]), (show Vector (BitVec 64) 1 from #v[l]), ()), texts := [], buffers := [some b] }
def rows : List (StructRow pieces) := [row 0x1000000000000000 0 [], row 0x100000020 2 [7, 9]]
/-- The model's answer for this call. -/
theorem seven : firstOf rows 1 = 7 := rfl
theorem at_ (i : Nat) : (pieces.at i).base s0 = 0x100000000#64 + BitVec.ofNat 64 (16 * i) := by
  have b : pieces.first.base s0 = 0x100000000#64 := a0
  rw [pieces.at_base s0 i (by rw [b]; decide), b]
theorem some_ (i : Nat) (h : i < 2) : (pieces.at i).base s0 ≠ 0 := by
  rw [at_]; intro z
  have z := congrArg BitVec.toNat z
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at z
  simp at z; omega
/-- What stands in piece `i`. -/
structure Stands (i : Nat) (p l : BitVec 64) : Prop where
  one : ∀ j : Fin 8, page (0x100000000 + (16 * i + 0 + j.val)) = p.extractLsb' (8 * j.val) 8
  two : ∀ j : Fin 8, page (0x100000000 + (16 * i + 8 + j.val)) = l.extractLsb' (8 * j.val) 8
theorem numbers {i : Nat} (h : i < 2) {p l : BitVec 64} (e : Stands i p l) :
    number (memory s0) ((pieces.at i).base s0 + BitVec.ofNat 64 0) 8 = p ∧ number (memory s0) ((pieces.at i).base s0 + BitVec.ofNat 64 8) 8 = l := by
  have a : ∀ o, (pieces.at i).base s0 + BitVec.ofNat 64 o = 0x100000000#64 + BitVec.ofNat 64 (16 * i + o) := fun o => by rw [at_, BitVec.add_assoc, ← BitVec.ofNat_add]
  have x := number_of_view (view (16 * i + 0) 8 p (by omega) e.one)
  have y := number_of_view (view (16 * i + 8) 8 l (by omega) e.two)
  rw [← a] at x y
  exact ⟨x, y⟩
theorem block {i : Nat} (h : i < 2) {p l : BitVec 64} (e : Stands i p l) (b : List (BitVec 8)) : BlockGiven (pieces.at i) machine s0 (row p l b).fields := by
  have small : (0x100000000#64 + BitVec.ofNat 64 (16 * i)).toNat = 0x100000000 + 16 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  refine ⟨some_ i h, ?_, ?_, fun _ => ⟨?_, ⟨?_, ?_, trivial⟩, fun _ _ => .inl rfl, fun _ _ => .inl rfl, trivial⟩, fun h => absurd rfl h⟩
  · rw [at_, small]; show _ + 16 ≤ _; omega
  · rw [at_, small]; show _ % 8 = 0; omega
  · rw [at_]; exact grant.sub (16 * i) 16 (by omega)
  all_goals
    intro x hx
    have hx : x < 1 := hx
    obtain rfl : x = 0 := by omega
    rw [at_, BitVec.add_assoc, ← BitVec.ofNat_add]
  · exact view (16 * i + 0) 8 p (by omega) e.one
  · exact view (16 * i + 8) 8 l (by omega) e.two
theorem e0 : Stands 0 0x1000000000000000 0 := ⟨by decide +kernel, by decide +kernel⟩
theorem e1 : Stands 1 0x100000020 2 := ⟨by decide +kernel, by decide +kernel⟩
theorem empty : BufferGiven pieces machine s0 0 behind (some []) := by
  refine ⟨trivial, .inl ⟨rfl, ?_⟩⟩
  show (number (memory s0) ((pieces.at 0).base s0 + BitVec.ofNat 64 8) 8).toNat = 0
  rw [(numbers (by decide) e0).2]; rfl
theorem place_ : (pieces.buffer 1 behind).place.address s0 = 0x100000020#64 := by
  show (if (pieces.at 1).base s0 = 0 then 0 else number (memory s0) ((pieces.at 1).base s0 + BitVec.ofNat 64 0) 8) = _
  rw [ite_eq_right (some_ 1 (by decide)), (numbers (by decide) e1).1]; rfl
theorem full : BufferGiven pieces machine s0 1 behind (some [7, 9]) := by
  refine ⟨trivial, .inr ⟨?_, ?_, ?_, fun _ => ⟨?_, ?_⟩, fun h => absurd rfl h⟩⟩
  · show (if (pieces.at 1).base s0 = 0 then 0 else (number (memory s0) ((pieces.at 1).base s0 + BitVec.ofNat 64 8) 8).toNat) = _
    rw [ite_eq_right (some_ 1 (by decide)), (numbers (by decide) e1).2]; rfl
  · rw [place_]; show 0x100000020 + 1 * 2 ≤ 2^55; omega
  · rw [place_]; rfl
  · rw [place_]; exact grant.sub 0x20 2 (by decide)
  · intro j hj
    rw [place_]
    have hj : j < 2 := hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact view 0x20 1 7 (by decide) (by decide +kernel)
    · exact view 0x21 1 9 (by decide) (by decide +kernel)
theorem both {p : Nat → Prop} (a : p 0) (b : p 1) (i : Nat) (h : i < 2) : p i := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> assumption
theorem structs_given : StructsGiven pieces machine s0 rows := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · show (arg 64 s0 0).toNat % 8 = 0
    rw [a0]; decide
  · show (arg 64 s0 0).toNat + 16 * (2 + 1) ≤ 2^55
    rw [a0]; decide
  · intro i hi
    exact both (p := fun i => ∀ h : i < rows.length, BlockGiven (pieces.at i) machine s0 rows[i].fields) (fun _ => block (by decide) e0 _) (fun _ => block (by decide) e1 _) i hi hi
  · intro i hi
    exact ⟨both (p := fun i => ∀ h : i < rows.length, rows[i].texts.length = 0) (fun _ => rfl) (fun _ => rfl) i hi hi, fun k a => absurd a (Nat.not_lt_zero k)⟩
  · intro i hi
    refine both (p := fun i => ∀ h : i < rows.length, rows[i].buffers.length = 1 ∧ ∀ k (_ : k < 1) (b : k < rows[i].buffers.length), BufferGiven pieces machine s0 i pieces.buffers[k] rows[i].buffers[k])
      (fun _ => ⟨rfl, fun k a b => ?_⟩) (fun _ => ⟨rfl, fun k a b => ?_⟩) i hi hi
    all_goals obtain rfl : k = 0 := by omega
    · exact empty
    · exact full

/-- No function of the C library is called: nobody has memory of its own. -/
def own : Own := { bytes := fun _ _ => False, errno := 0, given := fun _ _ _ => False, whole := fun _ => False, comes := fun _ _ _ _ => False }
def held : header.Held := ⟨(), ([0], ()), (), (), (), (rows, ()), ()⟩
theorem out_area : arrayAreas s0 [out] ([0], ()) = [⟨true, BitVec.ofNat 64 outAt, 1⟩] := by
  show [(⟨true, arg 64 s0 1, 1⟩ : Area)] = _
  rw [a1]
theorem struct_areas : Memory.structAreas s0 [pieces] (rows, ()) = [⟨false, 0x100000000#64, 32⟩, ⟨false, 0x100000000#64, 0⟩] := by
  show [(⟨false, arg 64 s0 0, 32⟩ : Area), ⟨false, arg 64 s0 0, 0⟩] = _
  rw [a0]
/-- One area and no more: the empty buffer has none. -/
theorem buffer_areas : Memory.bufferAreas s0 [pieces] (rows, ()) = [⟨false, 0x100000020#64, 2⟩] := by
  show [(⟨false, (pieces.buffer 1 behind).place.address s0, 2⟩ : Area)] = _
  rw [place_]
/-- The byte that the function writes lies apart from the structs and from the buffer. -/
theorem out_apart : ApartAll header.meet [⟨true, 0x2000#64, 0⟩, ⟨true, BitVec.ofNat 64 outAt, 1⟩, ⟨false, 0x100000000#64, 32⟩, ⟨false, 0x100000000#64, 0⟩, ⟨false, 0x100000020#64, 2⟩] :=
  apart_or_read (by decide)
theorem example_ : Joint.Example header .fixed true none none () allowed (fun _ _ => 0) 0 (exactly value) := by
  refine ⟨0, CertiFFI.Card.Tests.SecondPiece.accessPlan, machine, s0, own, (), held, ⟨rfl, by decide⟩, CertiFFI.Card.Tests.SecondPiece.loaded fn_code, safe, Platform.Linked.det checked, entered _ _, by decide, by decide +kernel,
    ⟨[], _, fun _ => rfl, rfl, trivial⟩, nofun, nofun, nofun, trivial, nofun, nofun, ⟨nofun, nofun, trivial, trivial, nofun, trivial, ⟨byte_given, trivial⟩, trivial, trivial, trivial, ⟨structs_given, trivial⟩, trivial⟩,
    trivial, by rw [sp]; decide, fun h => absurd rfl h, rfl, ?_, nofun, nofun, ?_, nofun, nofun, nofun, ?_, nofun, by unfold Header.Distinct; decide⟩
  · show ApartAll header.meet (⟨true, below s0 0, 0⟩ :: ((arrayAreas s0 [out] ([0], ()) ++ (Memory.structAreas s0 [pieces] (rows, ()) ++ (Memory.bufferAreas s0 [pieces] (rows, ()) ++ []))) ++ []))
    rw [out_area, struct_areas, buffer_areas]
    exact out_apart
  · show ApartAll (oneRoot [] [out]) ((⟨true, below s0 0, 0⟩ : Area) :: ((arrayAreas s0 [out] ([0], ())).map (fun a => { a with written := true }) ++ ((Memory.structAreas s0 [pieces] (rows, ())).map (fun a => { a with written := true }) ++
      (Memory.bufferAreas s0 [pieces] (rows, ()) ++ []) ++ [])))
    rw [out_area, struct_areas, buffer_areas]
    exact apart_or_read (by decide)
  · intro _
    refine ⟨?_, ⟨?_, by decide, ⟨fun h => absurd h (by decide), trivial⟩⟩, ⟨⟨by decide, ?_⟩, trivial⟩, trivial, ?_⟩
    · show ∀ a ∈ arrayAreas s0 [out] ([0], ()), 0 < a.size
      rw [out_area]; decide
    · show ∀ a ∈ arrayAreas s0 [out] ([0], ()), 2^32 ≤ a.start.toNat
      rw [out_area]; decide
    · intro k h
      have h : k < 1 := h
      obtain rfl : k = 0 := by omega
      exact ⟨⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), 7, [9], rfl⟩, fun h => absurd (show false = true from h) (by decide)⟩
    · show ∀ a ∈ (Memory.structAreas s0 [pieces] (rows, ()) ++ (Memory.bufferAreas s0 [pieces] (rows, ()) ++ [])) ++ [], 2^32 ≤ a.start.toNat
      rw [struct_areas, buffer_areas]; decide
end Example

/-- THE CERTIFICATE. No assumption about another function. -/
theorem result : Statement where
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
#print axioms result
end CertiFFI.Card.Tests.SecondPiece
end
