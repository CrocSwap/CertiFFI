/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.SettingValue.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.PlatformConstants
/-! One call in which all premises hold together, and the certificate. Two entries and the end entry at 2^32, their names "abcd" and "efgh", the name looked for "efgh";
the stack below 0x2000; four bytes of the library's own memory at 0x1000. -/
noncomputable section
namespace CertiFFI.Card.Tests.SettingValue
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
open Steps.setting_value
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Example

abbrev home : BitVec 64 := 0x5000#64
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def words_ : List (BitVec 32) := (List.range listing.count).map listing.words
/-- From 2^32 on, 8 bytes each: name and data of two structs, the end entry, and from 0x40 on the three texts. -/
def cells : List (BitVec 64) := [0x100000040, 0x1234, 0x100000048, 0x5678, 0, 0, 0, 0, 0x64636261, 0x68676665, 0x68676665]
def page (i : Nat) : BitVec 8 :=
  if 0x100007f0 ≤ i ∧ i < 0x1000083c then wordByte words_ (i - 0x100007f0) else
  if 0x100000000 ≤ i ∧ i < 0x100000058 then (cells[(i - 0x100000000) / 8]?.getD 0).extractLsb' (8 * ((i - 0x100000000) % 8)) 8 else 0
def sites : List Nat := (List.range 19).map (0x100007f0 + 4 * ·) ++ [0x10008880]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [1]
abbrev machine := Platform.Linked.outputEnv page sites home 7648 544
theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem writable : mapping.outputOK 4096 4096 = true := Platform.Linked.Mapping.output_of_pages (by decide +kernel)
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 7648 ∨ 7648 + 544 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
/-- `a`, `b`: x0 and x1. -/
abbrev args (a b : BitVec 64) : SynCore.Input := ⟨page, (((Vector.replicate 31 0).setIfInBounds 0 a).setIfInBounds 1 b).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev start (a b : BitVec 64) : State := @Platform.Linked.state (args a b) mapping 0x100007f0#64
theorem fn_code : ∀ i < listing.count, machine.code (site image i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := site image) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
/-- An instruction stands at the start of the assumed function. Which one doesn't matter, for nothing is said about its code. -/
theorem called : machine.code (0 + BitVec.ofNat 64 0x10008880) 0#32 :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := fun _ => 0 + BitVec.ofNat 64 0x10008880) (words := fun _ => 0#32) (count := 1) (ret := home) (by decide +kernel) 0 (by decide)
theorem entered (a b : BitVec 64) : At machine (Layout.pc code.pc code.text 0) (start a b) := by
  have h := Platform.Linked.initialAt (d := args a b) (i := 0x100007f0) rfl checked (by decide +kernel)
  exact (show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x100007f0 by decide +kernel) ▸ h

abbrev s0 : State := start 0x100000000#64 0x100000050#64
theorem sp : s0.regs.SP_EL0 = 0x2000#64 := rfl
theorem stack : StackGiven 544 machine s0 := by
  refine ⟨?_, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  exact Platform.Linked.byteBudget (d := args _ _) (bytes := page) (sites := sites) (ret := home) 0x100007f0#64 writable 7648 544 (by decide) (by decide) (by decide +kernel) rfl
theorem a0 : arg 64 s0 0 = 0x100000000#64 := by rw [arg_64 s0 0 (by decide)]; decide +kernel
theorem a1 : arg 64 s0 1 = 0x100000050#64 := by rw [arg_64 s0 1 (by decide)]; decide +kernel

/-! ## The 88 bytes from 2^32 on -/
theorem all_ : ReadOK s0 (memory s0) 0x100000000#64 88 (Versions.pack (fun j => page (0x100000000 + j)) 88) :=
  Platform.Linked.readElement (d := args 0x100000000#64 0x100000050#64) mapping 0x100007f0#64 0x100000000 88 _ rfl (Platform.Linked.Mapping.rangeOK_of_readPagesOK (by decide +kernel)) fun j =>
    (Versions.pack_byte (fun j => page (0x100000000 + j)) j.isLt).symm
theorem byte (j : Nat) (h : j < 88) : memory s0 (0x100000000#64 + BitVec.ofNat 64 j) = some (page (0x100000000 + j)) :=
  (all_.bytes j h).trans (congrArg some (Versions.pack_byte _ h))
theorem grant : Access.ReadGrant s0 0x100000000#64 88 := ⟨⟨all_.low, all_.normal⟩, fun j h => by
  show (memory s0 _).isSome
  rw [byte j h]; rfl⟩
/-- `n` bytes from `off` on are the number `d`. -/
theorem view (off n : Nat) (d : BitVec (n * 8)) (fit : off + n ≤ 88) (eq : ∀ j : Fin n, page (0x100000000 + (off + j.val)) = d.extractLsb' (8 * j.val) 8) :
    Versions.wordView (memory s0) (0x100000000#64 + BitVec.ofNat 64 off) n d := by
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, byte _ (by omega)]
  exact congrArg some (eq ⟨j, hj⟩)
theorem text_given (pl : Place) (off : Nat) (at_ : pl.address s0 = 0x100000000#64 + BitVec.ofNat 64 off) (xs : List (BitVec 8)) (len : xs.length = 4) (fit : off + 5 ≤ 88) (inner : ∀ x ∈ xs, x ≠ 0#8)
    (eq : ∀ j : Fin 5, page (0x100000000 + (off + j.val)) = (xs ++ [0#8])[j.val]?.getD 0) : ArrayGiven ⟨1, pl, .upTo [(0, 0)] none, .read⟩ machine s0 (xs ++ [0#8]) := by
  have five : (xs ++ [0#8]).length = 5 := by simp [len]
  have small : (0x100000000#64 + BitVec.ofNat 64 off).toNat = 0x100000000 + off := by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  refine ⟨⟨xs, some 0#8, rfl, ?_, .inr ⟨(0, 0), List.mem_singleton.mpr rfl, Nat.le_refl _, Nat.le_refl _⟩⟩, ?_, Nat.mod_one _, fun _ => ⟨?_, ?_⟩, fun h => absurd rfl h⟩
  · intro x m h
    rcases h with h | ⟨r, a, _, c⟩
    · cases h
    · cases List.mem_singleton.mp a
      exact inner x m (BitVec.eq_of_toNat_eq (Nat.le_zero.mp c))
  · show (pl.address s0).toNat + 1 * (xs ++ [0#8]).length ≤ 2^55
    rw [at_, small, five]; omega
  · show Access.ReadGrant s0 (pl.address s0) (1 * (xs ++ [0#8]).length)
    rw [at_, five]; exact grant.sub off (1 * 5) (by omega)
  · intro i hi
    show Versions.wordView (memory s0) (pl.address s0 + BitVec.ofNat 64 (1 * i)) 1 _
    have hi5 : i < 5 := five ▸ hi
    rw [at_, Nat.one_mul, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine view (off + i) 1 _ (by omega) fun j => ?_
    obtain ⟨j, hj⟩ := j
    obtain rfl : j = 0 := by omega
    exact (eq ⟨i, hi5⟩).trans (BitVec.eq_of_toNat_eq (by simp))

/-! ## The call -/
def abcd : List (BitVec 8) := [0x61#8, 0x62#8, 0x63#8, 0x64#8]
def efgh : List (BitVec 8) := [0x65#8, 0x66#8, 0x67#8, 0x68#8]
def row (p d : BitVec 64) (t : List (BitVec 8)) : StructRow settings := { fields := ((show Vector (BitVec 64) 1 from #v[p]), (show Vector (BitVec 64) 1 from #v[d]), ()), texts := [t ++ [0#8]] }
def rows : List (StructRow settings) := [row 0x100000040 0x1234 abcd, row 0x100000048 0x5678 efgh]
theorem at_ (i : Nat) : (settings.at i).base s0 = 0x100000000#64 + BitVec.ofNat 64 (16 * i) := by
  have b : settings.first.base s0 = 0x100000000#64 := a0
  rw [settings.at_base s0 i (by rw [b]; decide), b]
theorem block (i : Nat) (h : i < 2) (p d : BitVec 64) (t : List (BitVec 8)) (one : ∀ j : Fin 8, page (0x100000000 + (16 * i + j.val)) = p.extractLsb' (8 * j.val) 8)
    (two : ∀ j : Fin 8, page (0x100000000 + (16 * i + 8 + j.val)) = d.extractLsb' (8 * j.val) 8) : BlockGiven (settings.at i) machine s0 (row p d t).fields := by
  have small : (0x100000000#64 + BitVec.ofNat 64 (16 * i)).toNat = 0x100000000 + 16 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, ⟨?_, ?_, trivial⟩, fun _ _ => .inl rfl, fun _ _ => .inl rfl, trivial⟩, fun h => absurd rfl h⟩
  · rw [at_]; exact fun z => by have z := congrArg BitVec.toNat z; rw [small] at z; simp at z
  · rw [at_, small]; show _ + 16 ≤ _; omega
  · rw [at_, small]; show _ % 8 = 0; omega
  · rw [at_]; exact grant.sub (16 * i) 16 (by omega)
  · intro k hk
    have hk : k < 1 := hk
    obtain rfl : k = 0 := by omega
    rw [at_, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact view (16 * i + 0) 8 p (by omega) one
  · intro k hk
    have hk : k < 1 := hk
    obtain rfl : k = 0 := by omega
    rw [at_, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact view (16 * i + 8) 8 d (by omega) two
theorem pointer (i off : Nat) (h : i < 2) (one : ∀ j : Fin 8, page (0x100000000 + (16 * i + j.val)) = (0x100000000#64 + BitVec.ofNat 64 off).extractLsb' (8 * j.val) 8) :
    (settings.text i 0).place.address s0 = 0x100000000#64 + BitVec.ofNat 64 off := by
  show (if (settings.at i).base s0 = 0 then 0 else number (memory s0) ((settings.at i).base s0 + BitVec.ofNat 64 0) 8) = _
  rw [at_, ite_eq_right, BitVec.add_zero]
  · exact number_of_view (view (16 * i) 8 _ (by omega) one)
  · intro z
    have z := congrArg BitVec.toNat z
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at z
    simp at z; omega
theorem p0 : (settings.text 0 0).place.address s0 = 0x100000040#64 := pointer 0 0x40 (by decide) (by decide +kernel)
theorem p1 : (settings.text 1 0).place.address s0 = 0x100000048#64 := pointer 1 0x48 (by decide) (by decide +kernel)
theorem number_at (i : Nat) (h : i ≤ 2) (d : BitVec 64) (one : ∀ j : Fin 8, page (0x100000000 + (16 * i + j.val)) = d.extractLsb' (8 * j.val) 8) :
    number (memory s0) ((settings.at i).base s0 + BitVec.ofNat 64 0) 8 = d := by
  rw [at_, BitVec.add_zero]
  exact number_of_view (view (16 * i) 8 d (by omega) one)

theorem structs_given : StructsGiven settings machine s0 rows := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, fun i hi => ⟨?_, fun k a => absurd a (Nat.not_lt_zero k)⟩⟩
  · intro i hi
    have hi : i < 2 := hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [number_at 0 (by decide) 0x100000040#64 (by decide +kernel)]
      rintro (h | ⟨r, m, _, c⟩)
      · cases h
      · cases List.mem_singleton.mp m; revert c; decide
    · rw [number_at 1 (by decide) 0x100000048#64 (by decide +kernel)]
      rintro (h | ⟨r, m, _, c⟩)
      · cases h
      · cases List.mem_singleton.mp m; revert c; decide
  · show Ranges.has [(0, 0)] (number (memory s0) ((settings.at 2).base s0 + BitVec.ofNat 64 0) 8).toNat
    rw [number_at 2 (by decide) 0#64 (by decide +kernel)]
    exact .inr ⟨(0, 0), List.mem_singleton.mpr rfl, Nat.le_refl _, Nat.le_refl _⟩
  · show Access.ReadGrant s0 ((settings.at 2).base s0 + BitVec.ofNat 64 0) 8
    rw [at_, BitVec.add_zero]; exact grant.sub 32 8 (by decide)
  · show (arg 64 s0 0).toNat % 8 = 0
    rw [a0]; decide
  · show (arg 64 s0 0).toNat + 16 * (2 + 1) ≤ 2^55
    rw [a0]; decide
  · intro i hi
    have hi : i < 2 := hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact block 0 (by decide) _ _ abcd (by decide +kernel) (by decide +kernel)
    · exact block 1 (by decide) _ _ efgh (by decide +kernel) (by decide +kernel)
  · intro i hi
    have hi : i < 2 := hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · refine ⟨rfl, fun k a b => ?_⟩
      have a : k < 1 := a
      obtain rfl : k = 0 := by omega
      exact text_given (settings.text 0 0).place 0x40 p0 abcd rfl (by decide) (by decide) (by decide +kernel)
    · refine ⟨rfl, fun k a b => ?_⟩
      have a : k < 1 := a
      obtain rfl : k = 0 := by omega
      exact text_given (settings.text 1 0).place 0x48 p1 efgh rfl (by decide) (by decide) (by decide +kernel)
  · have hi : i < 2 := hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
theorem key_given : ArrayGiven key machine s0 (efgh ++ [0#8]) := text_given (.reg 1) 0x50 a1 efgh rfl (by decide) (by decide) (by decide +kernel)

/-- The library's own memory: four bytes at 0x1000, `errno` in them. -/
def own : Own := { bytes := fun _ => InFootX 0x1000#64 4, errno := 0x1000#64, given := fun _ _ _ => False, whole := InFootX 0x1000#64 4, comes := fun _ _ _ _ => False }
def held : header.Held := ⟨(), (efgh ++ [0#8], ()), (), (), (), (rows, ()), ()⟩
theorem struct_areas : Memory.structAreas s0 [settings] (rows, ()) = [⟨false, 0x100000000#64, 32⟩, ⟨false, 0x100000020#64, 8⟩] := by
  show [(⟨false, arg 64 s0 0, 32⟩ : Area), ⟨false, (settings.at 2).base s0 + BitVec.ofNat 64 0, 8⟩] = _
  rw [a0, at_]; rfl
theorem text_areas : textAreas s0 [settings] (rows, ()) = [⟨false, 0x100000040#64, 5⟩, ⟨false, 0x100000048#64, 5⟩] := by
  show [(⟨false, (settings.text 0 0).place.address s0, 5⟩ : Area), ⟨false, (settings.text 1 0).place.address s0, 5⟩] = _
  rw [p0, p1]
theorem areas_ : header.allAreas 0 s0 () 544 held = [⟨true, 7648#64, 544⟩, ⟨false, 0x100000050#64, 5⟩, ⟨false, 0x100000000#64, 32⟩, ⟨false, 0x100000020#64, 8⟩, ⟨false, 0x100000040#64, 5⟩, ⟨false, 0x100000048#64, 5⟩] := by
  show (⟨true, below s0 544, 544⟩ : Area) :: ⟨false, arg 64 s0 1, 5⟩ :: (Memory.structAreas s0 [settings] (rows, ()) ++ textAreas s0 [settings] (rows, ()) ++ []) = _
  rw [a1, struct_areas, text_areas]; rfl

theorem example_ : Joint.Example header .fixed true none none ((), ()) allowed (fun _ _ => 544) 544 (exactly value) := by
  refine ⟨0, accessPlan, machine, s0, own, (), held, ⟨rfl, by decide⟩, loaded fn_code, safe, Platform.Linked.det checked, entered _ _, by decide, by decide +kernel,
    ⟨[], _, fun _ => rfl, rfl, trivial⟩, nofun, nofun, nofun, ⟨nofun, trivial⟩, nofun, ?_, ?_, ⟨?_, ?_⟩, by rw [sp]; decide, fun _ => stack, rfl, ?_, nofun, nofun, ?_, ?_, ?_, nofun, ?_, nofun, by unfold Header.Distinct; decide⟩
  · intro a m _
    cases List.mem_singleton.mp m
    refine ⟨⟨_, called⟩, show (0 + BitVec.ofNat 64 0x10008880 : BitVec 64) ≠ home by decide, ?_⟩
    show ∀ c ∈ header.allAreas 0 s0 () 544 held ++ [], ∀ i < 4, ¬ bytes c.start c.size (0x10008880#64 + BitVec.ofNat 64 i)
    rw [areas_]
    intro c mc i hi ⟨j, hj, e⟩
    have e := congrArg BitVec.toNat e
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at mc
    rcases mc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj <;> omega
  · exact ⟨nofun, nofun, trivial, trivial, nofun, trivial, ⟨key_given, trivial⟩, trivial, trivial, trivial, ⟨structs_given, trivial⟩, trivial⟩
  · show arg 64 s0 0 ≠ 0
    rw [a0]; decide
  · show arg 64 s0 1 ≠ 0
    rw [a1]; decide
  · show ApartAll [] (header.allAreas 0 s0 () 544 held ++ [])
    rw [areas_]
    exact Platform.Linked.apart_known (by decide)
  · show ApartAll (oneRoot [] header.arrays) ((⟨true, below s0 544, 544⟩ : Area) :: ⟨true, arg 64 s0 1, 5⟩ ::
      ((Memory.structAreas s0 [settings] (rows, ())).map (fun a => { a with written := true }) ++ textAreas s0 [settings] (rows, ()) ++ []))
    rw [a1, struct_areas, text_areas]
    exact Platform.Linked.apart_known (by decide)
  · exact fun _ => ⟨fun _ _ _ => ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩, fun _ => Iff.rfl⟩
  · refine fun _ => ⟨?_, fun i hi => ⟨i, hi, rfl⟩⟩
    show AwayFrom own (header.allAreas 0 s0 () 544 held)
    rw [areas_]
    intro a m q ⟨j, hj, e⟩ ⟨i, hi, e2⟩
    have e := congrArg BitVec.toNat (e.symm.trans e2)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj <;> omega
  · intro _
    have data : header.argumentAreas s0 held = [⟨false, 0x100000050#64, 5⟩] := by
      show [(⟨false, arg 64 s0 1, 5⟩ : Area)] = _
      rw [a1]
    refine ⟨by rw [data]; simp, ⟨?_, ?_, ?_⟩, ⟨⟨by decide, fun k h => absurd h (Nat.not_lt_zero k)⟩, trivial⟩, trivial, ?_⟩
    · show ∀ a ∈ [(⟨false, arg 64 s0 1, 5⟩ : Area)], 2^32 ≤ a.start.toNat
      rw [a1]; simp
    · show 5 + 0 < 2^32
      decide
    · exact ⟨fun _ => by decide, trivial⟩
    · show ∀ a ∈ (Memory.structAreas s0 [settings] (rows, ()) ++ textAreas s0 [settings] (rows, ())) ++ [], 2^32 ≤ a.start.toNat
      rw [struct_areas, text_areas]; decide

end Example

/-! ## The certificate -/
/-- The certificate for the whole function. CONDITIONAL on `strcmp`. -/
theorem result : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ((), ())) [] [] allowed (fun _ _ => 544) 544 none (fun _ => exactly value) where
  sound := sound
  settled := nofun
  fair _ := ⟨⟨trivial, trivial⟩, trivial⟩
  outside := by
    refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
    · intro a m d e
      cases List.mem_singleton.mp m
      cases e
      intro f mf
      cases List.mem_singleton.mp mf
      decide +kernel
    · intro a m d md
      cases List.mem_singleton.mp m
      cases List.mem_singleton.mp md
      exact ⟨code, List.mem_cons_self .., 11, by decide, by decide +kernel⟩
  aligned := by show (alignedFor header.arrays (header.code 0) && (header.reaches 0).all Code.aligned) = true; decide +kernel
  byArguments := rfl
  dataAligned := by decide
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := by decide
  returns := ⟨(), Example.example_⟩
  leaves i := i.elim0
  pointers k a h p := by
    match k, h with
    | 0, h => cases h; cases p
    | k + 1, h => cases h
  works _ := works
/-- One ordinary call meets every condition. That the assumption on `strcmp` is true in it is not shown. -/
theorem Example.can_hold : ∃ _ : Unit, Joint.Example header .fixed true none none ((), ()) allowed (fun _ _ => 544) 544 (exactly value) := result.returns
theorem Example.runs : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ((), ())) [] [] allowed (fun _ _ => 544) 544 none (fun _ => exactly value) := result
end CertiFFI.Card.Tests.SettingValue
end
