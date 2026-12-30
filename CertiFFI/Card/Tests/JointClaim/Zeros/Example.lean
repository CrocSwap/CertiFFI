/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Zeros.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.PlatformConstants
/-! One call in which all premises hold together, and the certificate. Five pieces at 2^32: two of kind 0 with THE SAME buffer (4 and 3 of its bytes), two of kind 0 with 0 bytes, whose pointers are NULL and 2^60,
and one of kind 1 with a length of 5 and the pointer 2^61. At 2^60 and 2^61 no program can read. The buffer is 7, 0, 9, 0; the answer is 3. -/
noncomputable section
namespace CertiFFI.Card.Tests.Zeros
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Example
abbrev code := CertiFFI.Card.Tests.Zeros.code
abbrev listing := CertiFFI.Card.Tests.Zeros.listing
abbrev home : BitVec 64 := 0x5000#64
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def words_ : List (BitVec 32) := (List.range listing.count).map listing.words
/-- From 2^32 on, 8 bytes each: for each piece `data`, then `len` and `kind`; at 0x50 the buffer. -/
def cells : List (BitVec 64) := [0x100000050, 4, 0x100000050, 3, 0, 0, 0x1000000000000000, 0, 0x2000000000000000, 0x100000005, 0x00090007]
def page (i : Nat) : BitVec 8 :=
  if 0x100007f0 ≤ i ∧ i < 0x10000854 then wordByte words_ (i - 0x100007f0) else
  if 0x100000000 ≤ i ∧ i < 0x100000058 then (cells[(i - 0x100000000) / 8]?.getD 0).extractLsb' (8 * ((i - 0x100000000) % 8)) 8 else 0
def sites : List Nat := (List.range 25).map (0x100007f0 + 4 * ·)
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [1]
abbrev machine := Platform.Linked.outputEnv page sites home 7648 544
theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 7648 ∨ 7648 + 544 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
abbrev args (a b : BitVec 64) : SynCore.Input := ⟨page, (((Vector.replicate 31 0).setIfInBounds 0 a).setIfInBounds 1 b).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev start (a b : BitVec 64) : State := @Platform.Linked.state (args a b) mapping 0x100007f0#64
theorem fn_code : ∀ i < listing.count, machine.code (Layout.pc code.pc listing i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
theorem entered (a b : BitVec 64) : At machine (Layout.pc code.pc code.text 0) (start a b) := by
  have h := Platform.Linked.initialAt (d := args a b) (i := 0x100007f0) rfl checked (by decide +kernel)
  exact (show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x100007f0 by decide +kernel) ▸ h
abbrev s0 : State := start 0x100000000#64 5#64
theorem sp : s0.regs.SP_EL0 = 0x2000#64 := rfl
theorem a0 : arg 64 s0 0 = 0x100000000#64 := by rw [arg_64 s0 0 (by decide)]; decide +kernel
theorem a1 : arg 64 s0 1 = 5#64 := by rw [arg_64 s0 1 (by decide)]; decide +kernel

/-! ## The 88 bytes from 2^32 on -/
theorem all_ : ReadOK s0 (memory s0) 0x100000000#64 88 (Versions.pack (fun j => page (0x100000000 + j)) 88) :=
  Platform.Linked.readElement (d := args 0x100000000#64 5#64) mapping 0x100007f0#64 0x100000000 88 _ rfl (Platform.Linked.Mapping.rangeOK_of_readPagesOK (by decide +kernel)) fun j =>
    (Versions.pack_byte (fun j => page (0x100000000 + j)) j.isLt).symm
theorem byte_ (j : Nat) (h : j < 88) : memory s0 (0x100000000#64 + BitVec.ofNat 64 j) = some (page (0x100000000 + j)) :=
  (all_.bytes j h).trans (congrArg some (Versions.pack_byte _ h))
theorem grant : Access.ReadGrant s0 0x100000000#64 88 := ⟨⟨all_.low, all_.normal⟩, fun j h => by
  show (memory s0 _).isSome
  rw [byte_ j h]; rfl⟩
theorem view (off n : Nat) (d : BitVec (n * 8)) (fit : off + n ≤ 88) (eq : ∀ j : Fin n, page (0x100000000 + (off + j.val)) = d.extractLsb' (8 * j.val) 8) :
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
def row (p : BitVec 64) (l k : BitVec 32) (b : Option (List (BitVec 8))) : StructRow pieces :=
  { fields := ((show Vector (BitVec 64) 1 from #v[p]), (show Vector (BitVec 32) 1 from #v[l]), (show Vector (BitVec 32) 1 from #v[k]), ()), texts := [], buffers := [b] }
def rows : List (StructRow pieces) :=
  [row 0x100000050 4 0 (some [7, 0, 9, 0]), row 0x100000050 3 0 (some [7, 0, 9]), row 0 0 0 (some []), row 0x1000000000000000 0 0 (some []), row 0x2000000000000000 5 1 none]
/-- The model's answer for this call. -/
theorem three : total rows = 3 := by decide
theorem at_ (i : Nat) : (pieces.at i).base s0 = 0x100000000#64 + BitVec.ofNat 64 (16 * i) := by
  have b : pieces.first.base s0 = 0x100000000#64 := a0
  rw [pieces.at_base s0 i (by rw [b]; decide), b]
theorem some_ (i : Nat) (h : i < 5) : (pieces.at i).base s0 ≠ 0 := by
  rw [at_]; intro z
  have z := congrArg BitVec.toNat z
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at z
  simp at z; omega
/-- What stands in piece `i`. -/
structure Stands (i : Nat) (p : BitVec 64) (l k : BitVec 32) : Prop where
  one : ∀ j : Fin 8, page (0x100000000 + (16 * i + 0 + j.val)) = p.extractLsb' (8 * j.val) 8
  two : ∀ j : Fin 4, page (0x100000000 + (16 * i + 8 + j.val)) = l.extractLsb' (8 * j.val) 8
  three : ∀ j : Fin 4, page (0x100000000 + (16 * i + 12 + j.val)) = k.extractLsb' (8 * j.val) 8
theorem numbers {i : Nat} (h : i < 5) {p : BitVec 64} {l k : BitVec 32} (e : Stands i p l k) :
    number (memory s0) ((pieces.at i).base s0 + BitVec.ofNat 64 0) 8 = p ∧ number (memory s0) ((pieces.at i).base s0 + BitVec.ofNat 64 8) 4 = l ∧ number (memory s0) ((pieces.at i).base s0 + BitVec.ofNat 64 12) 4 = k := by
  have a : ∀ o, (pieces.at i).base s0 + BitVec.ofNat 64 o = 0x100000000#64 + BitVec.ofNat 64 (16 * i + o) := fun o => by rw [at_, BitVec.add_assoc, ← BitVec.ofNat_add]
  have x := number_of_view (view (16 * i + 0) 8 p (by omega) e.one)
  have y := number_of_view (view (16 * i + 8) 4 l (by omega) e.two)
  have z := number_of_view (view (16 * i + 12) 4 k (by omega) e.three)
  rw [← a] at x y z
  exact ⟨x, y, z⟩
theorem block {i : Nat} (h : i < 5) {p : BitVec 64} {l k : BitVec 32} (e : Stands i p l k) (b : Option (List (BitVec 8))) : BlockGiven (pieces.at i) machine s0 (row p l k b).fields := by
  have small : (0x100000000#64 + BitVec.ofNat 64 (16 * i)).toNat = 0x100000000 + 16 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  refine ⟨some_ i h, ?_, ?_, fun _ => ⟨?_, ⟨?_, ?_, ?_, trivial⟩, fun _ _ => .inl rfl, fun _ _ => .inl rfl, fun _ _ => .inl rfl, trivial⟩, fun h => absurd rfl h⟩
  · rw [at_, small]; show _ + 16 ≤ _; omega
  · rw [at_, small]; show _ % 8 = 0; omega
  · rw [at_]; exact grant.sub (16 * i) 16 (by omega)
  all_goals
    intro x hx
    have hx : x < 1 := hx
    obtain rfl : x = 0 := by omega
    rw [at_, BitVec.add_assoc, ← BitVec.ofNat_add]
  · exact view (16 * i + 0) 8 p (by omega) e.one
  · exact view (16 * i + 8) 4 l (by omega) e.two
  · exact view (16 * i + 12) 4 k (by omega) e.three
abbrev behind : Buffered := ⟨0, (8, 4), some (12, 4, [(0, 0)])⟩
theorem has {i : Nat} (h : i < 5) {p : BitVec 64} {l : BitVec 32} (e : Stands i p l 0) : pieces.Has s0 i behind := by
  show Ranges.has [(0, 0)] (number (memory s0) ((pieces.at i).base s0 + BitVec.ofNat 64 12) 4).toNat
  rw [(numbers h e).2.2]; exact .inr ⟨(0, 0), List.mem_singleton.mpr rfl, Nat.le_refl _, Nat.le_refl _⟩
theorem hasn't {i : Nat} (h : i < 5) {p : BitVec 64} {l : BitVec 32} (e : Stands i p l 1) : ¬ pieces.Has s0 i behind := by
  show ¬ Ranges.has [(0, 0)] (number (memory s0) ((pieces.at i).base s0 + BitVec.ofNat 64 12) 4).toNat
  rw [(numbers h e).2.2]
  rintro (h | ⟨r, m, _, c⟩)
  · cases h
  · cases List.mem_singleton.mp m; revert c; decide
theorem empty {i : Nat} (h : i < 5) {p : BitVec 64} (e : Stands i p 0 0) : BufferGiven pieces machine s0 i behind (some []) := by
  refine ⟨has h e, .inl ⟨rfl, ?_⟩⟩
  show (number (memory s0) ((pieces.at i).base s0 + BitVec.ofNat 64 8) 4).toNat = 0
  rw [(numbers h e).2.1]; rfl
theorem full {i : Nat} (h : i < 5) {l : BitVec 32} (e : Stands i 0x100000050#64 l 0) (xs : List (BitVec 8)) (len : l.toNat = xs.length) (fit : xs.length ≤ 4) (eq : ∀ j (hj : j < xs.length), page (0x100000000 + (0x50 + j)) = xs[j]) :
    (pieces.buffer i behind).place.address s0 = 0x100000050#64 ∧ BufferGiven pieces machine s0 i behind (some xs) := by
  have pl : (pieces.buffer i behind).place.address s0 = 0x100000050#64 := by
    show (if (pieces.at i).base s0 = 0 then 0 else number (memory s0) ((pieces.at i).base s0 + BitVec.ofNat 64 0) 8) = _
    rw [ite_eq_right (some_ i h), (numbers h e).1]
  refine ⟨pl, has h e, .inr ⟨?_, ?_, Nat.mod_one _, fun _ => ⟨?_, ?_⟩, fun h => absurd rfl h⟩⟩
  · show (if (pieces.at i).base s0 = 0 then 0 else (number (memory s0) ((pieces.at i).base s0 + BitVec.ofNat 64 8) 4).toNat) = _
    rw [ite_eq_right (some_ i h), (numbers h e).2.1]; exact len
  · rw [pl]; show 0x100000050 + 1 * xs.length ≤ 2^55; omega
  · rw [pl]; exact grant.sub 0x50 (1 * xs.length) (by omega)
  · intro j hj
    rw [pl]
    have hj : j < xs.length := hj
    show Versions.wordView (memory s0) (0x100000050#64 + BitVec.ofNat 64 (1 * j)) 1 (xs[j]?.getD 0)
    rw [List.getElem?_eq_getElem hj, Option.getD_some]
    rw [Nat.one_mul, show 0x100000050#64 = 0x100000000#64 + BitVec.ofNat 64 0x50 by decide, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine view (0x50 + j) 1 _ (by omega) fun z => ?_
    obtain ⟨z, hz⟩ := z
    obtain rfl : z = 0 := by omega
    exact (eq j hj).trans (BitVec.eq_of_toNat_eq (by simp))
theorem e0 : Stands 0 0x100000050 4 0 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem e1 : Stands 1 0x100000050 3 0 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem e2 : Stands 2 0 0 0 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem e3 : Stands 3 0x1000000000000000 0 0 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem e4 : Stands 4 0x2000000000000000 5 1 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem f0 : (pieces.buffer 0 behind).place.address s0 = 0x100000050#64 ∧ BufferGiven pieces machine s0 0 behind (some [7, 0, 9, 0]) := full (by decide) e0 [7, 0, 9, 0] rfl (by decide) (by decide +kernel)
theorem f1 : (pieces.buffer 1 behind).place.address s0 = 0x100000050#64 ∧ BufferGiven pieces machine s0 1 behind (some [7, 0, 9]) := full (by decide) e1 [7, 0, 9] rfl (by decide) (by decide +kernel)
theorem five {p : Nat → Prop} (a : p 0) (b : p 1) (c : p 2) (d : p 3) (e : p 4) (i : Nat) (h : i < 5) : p i := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> assumption
theorem structs_given : StructsGiven pieces machine s0 rows := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show some (arg 64 s0 1).toNat = some 5
    rw [a1]; rfl
  · show (arg 64 s0 0).toNat % 8 = 0
    rw [a0]; decide
  · show (arg 64 s0 0).toNat + 16 * (5 + 1) ≤ 2^55
    rw [a0]; decide
  · intro i hi
    exact five (p := fun i => ∀ h : i < rows.length, BlockGiven (pieces.at i) machine s0 rows[i].fields) (fun _ => block (by decide) e0 _) (fun _ => block (by decide) e1 _) (fun _ => block (by decide) e2 _) (fun _ => block (by decide) e3 _) (fun _ => block (by decide) e4 _) i hi hi
  · intro i hi
    exact ⟨five (p := fun i => ∀ h : i < rows.length, rows[i].texts.length = 0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) i hi hi, fun k a => absurd a (Nat.not_lt_zero k)⟩
  · intro i hi
    refine five (p := fun i => ∀ h : i < rows.length, rows[i].buffers.length = 1 ∧ ∀ k (_ : k < 1) (b : k < rows[i].buffers.length), BufferGiven pieces machine s0 i pieces.buffers[k] rows[i].buffers[k])
      (fun _ => ⟨rfl, fun k a b => ?_⟩) (fun _ => ⟨rfl, fun k a b => ?_⟩) (fun _ => ⟨rfl, fun k a b => ?_⟩) (fun _ => ⟨rfl, fun k a b => ?_⟩) (fun _ => ⟨rfl, fun k a b => ?_⟩) i hi hi
    all_goals obtain rfl : k = 0 := by omega
    · exact f0.2
    · exact f1.2
    · exact empty (by decide) e2
    · exact empty (by decide) e3
    · exact hasn't (by decide) e4

/-- No function of the C library is called: nobody has memory of its own. -/
def own : Own := { bytes := fun _ _ => False, errno := 0, given := fun _ _ _ => False, whole := fun _ => False, comes := fun _ _ _ _ => False }
def held : header.Held := ⟨(), (), (), (), (), (rows, ()), ()⟩
theorem struct_areas : Memory.structAreas s0 [pieces] (rows, ()) = [⟨false, 0x100000000#64, 80⟩, ⟨false, 0x100000000#64, 0⟩] := by
  show [(⟨false, arg 64 s0 0, 80⟩ : Area), ⟨false, arg 64 s0 0, 0⟩] = _
  rw [a0]
/-- Two areas and no more: the empty buffers have none, nor has the piece of kind 1. -/
theorem buffer_areas : Memory.bufferAreas s0 [pieces] (rows, ()) = [⟨false, 0x100000050#64, 4⟩, ⟨false, 0x100000050#64, 3⟩] := by
  show [(⟨false, (pieces.buffer 0 behind).place.address s0, 4⟩ : Area), ⟨false, (pieces.buffer 1 behind).place.address s0, 3⟩] = _
  rw [f0.1, f1.1]
theorem areas_ : header.allAreas 0 s0 () 0 held = [⟨true, 0x2000#64, 0⟩, ⟨false, 0x100000000#64, 80⟩, ⟨false, 0x100000000#64, 0⟩, ⟨false, 0x100000050#64, 4⟩, ⟨false, 0x100000050#64, 3⟩] := by
  show (⟨true, below s0 0, 0⟩ : Area) :: ((Memory.structAreas s0 [pieces] (rows, ()) ++ (Memory.bufferAreas s0 [pieces] (rows, ()) ++ [])) ++ []) = _
  rw [struct_areas, buffer_areas]; rfl
theorem example_ : Joint.Example header .fixed true none none () allowed (fun _ _ => 0) 0 (exactly value) := by
  refine ⟨0, CertiFFI.Card.Tests.Zeros.accessPlan, machine, s0, own, (), held, ⟨rfl, by decide⟩, CertiFFI.Card.Tests.Zeros.loaded fn_code, safe, Platform.Linked.det checked, entered _ _, by decide, by decide +kernel,
    ⟨[], _, fun _ => rfl, rfl, trivial⟩, nofun, nofun, nofun, trivial, nofun, nofun, ⟨nofun, nofun, trivial, trivial, nofun, trivial, trivial, trivial, trivial, trivial, ⟨structs_given, trivial⟩, trivial⟩,
    trivial, by rw [sp]; decide, fun h => absurd rfl h, rfl, ?_, nofun, nofun, ?_, nofun, nofun, nofun, ?_, nofun, by unfold Header.Distinct; decide⟩
  · show ApartAll [] (header.allAreas 0 s0 () 0 held ++ [])
    rw [areas_]
    exact apart_or_read (by decide)
  · show ApartAll (oneRoot [] []) ((⟨true, below s0 0, 0⟩ : Area) :: ((Memory.structAreas s0 [pieces] (rows, ())).map (fun a => { a with written := true }) ++ (Memory.bufferAreas s0 [pieces] (rows, ()) ++ []) ++ []))
    rw [struct_areas, buffer_areas]
    exact apart_or_read (by decide)
  · intro _
    refine ⟨(by intro a m; cases m), ⟨(by intro a m; cases m), by decide, trivial⟩, ⟨⟨by decide, ?_⟩, trivial⟩, trivial, ?_⟩
    · intro k h
      have h : k < 1 := h
      obtain rfl : k = 0 := by omega
      exact ⟨⟨_, List.mem_cons_self .., 7, [0, 9, 0], rfl⟩, fun _ => ⟨row 0x2000000000000000 5 1 none, (by simp [rows] : row 0x2000000000000000 5 1 none ∈ rows), rfl⟩⟩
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
end CertiFFI.Card.Tests.Zeros
end
