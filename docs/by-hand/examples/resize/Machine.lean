/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.resize.Proof
import CertiFFI.Card.Entry.CallSafety.JointClaimOwnGives
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.ThroughRules
/-! Three calls of `resize` in a small machine, one for each function of the allocator: 0: there is no text yet, one byte is asked for (`alloc`); 1: a text of 16 bytes, one byte is asked for (`renew`); 2: a text of 16 bytes, no byte is asked for (`release`). -/
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
noncomputable section
namespace OpenDoor.resize.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-! ## The machine -/
def codeWords : List (BitVec 32) := [0xa9be7bfd, 0x910003fd, 0xa90153f3, 0xaa0003f3, 0xaa0203f4, 0xaa0103e0, 0xf9400261, 0xb50000c2, 0xb4000061, 0xf9400802, 0xd63f0040, 0xd2800001, 0x14000006, 0xb4000141, 0xf9400403, 0xd63f0060, 0xaa0003e1, 0xb4000161, 0x52800020, 0xa9005261, 0xa94153f3, 0xa8c27bfd, 0xd65f03c0, 0xaa0203e1, 0xf9400002, 0xd63f0040, 0xaa0003e1, 0x17fffff6, 0x52800000, 0x17fffff7]
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def page (c : Fin 3) (i : Nat) : BitVec 8 :=
  if 0x80000420 ≤ i ∧ i < 0x80000498 then wordByte codeWords (i - 0x80000420) else
  if 0x80030000 ≤ i ∧ i < 0x8003000c then wordByte [0xd65f03c0, 0xd65f03c0, 0xd65f03c0] (i - 0x80030000) else
  if i = 0x100000000 then (if c = 0 then 0 else 0x30) else if i = 0x100000004 then (if c = 0 then 0 else 1) else
  if i = 0x100000008 then (if c = 0 then 0 else 16) else
  if i = 0x100000012 ∨ i = 0x10000001a ∨ i = 0x100000022 then 3 else
  if i = 0x100000013 ∨ i = 0x10000001b ∨ i = 0x100000023 then 0x80 else
  if i = 0x100000018 then 4 else if i = 0x100000020 then 8 else 0
def sites : List Nat := (List.range 30).map (0x80000420 + 4 * ·) ++ [0x80030000, 0x80030004, 0x80030008]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [0x100000]
abbrev home : BitVec 64 := 0x3000#64
abbrev base : BitVec 64 := 0x80000000#64
/-- How many bytes are asked for. -/
def asked (c : Fin 3) : BitVec 64 := if c = 2 then 0 else 1
/-- The old text, or NULL. -/
def before (c : Fin 3) : BitVec 64 := if c = 0 then 0 else 0x100000030
def many (c : Fin 3) : Nat := if c = 0 then 0 else 16
abbrev regs0 (c : Fin 3) : Vector (BitVec 64) 31 := ((((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 1 0x100000010).setIfInBounds 2 (asked c)).setIfInBounds 30 home
abbrev args (c : Fin 3) : SynCore.Input := ⟨page c, regs0 c, 0x1000000c0, false, 0#2⟩
abbrev first (c : Fin 3) : State := @Platform.Linked.state (args c) mapping 0x80000420#64
abbrev machine (c : Fin 3) : Env := Platform.Linked.outputEnv (page c) sites home 0x100000000 0xc0
variable (c : Fin 3)
theorem mapped : ∀ c : Fin 3, (Platform.Linked.valid mapping (page c) sites home && mapping.outputPagesOK 0x100000000 0xc0) = true := by decide +kernel
theorem checked : Platform.Linked.valid mapping (page c) sites home = true := (Bool.and_eq_true_iff.mp (mapped c)).1
theorem window : mapping.outputOK 0x100000000 0xc0 = true := Platform.Linked.Mapping.output_of_pages (Bool.and_eq_true_iff.mp (mapped 0)).2
theorem inside {a n : Nat} (low : 0x100000000 ≤ a) (high : a + n ≤ 0x100000000 + 0xc0) : mapping.rangeOK a n = true := range_part (range_of_output window) low high
theorem safe : (machine c).Safe := by
  apply Platform.Linked.outputSafe (checked c) (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 0x100000000 ∨ 0x100000000 + 0xc0 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
theorem det : CodeDet (machine c).code := Platform.Linked.det (checked c)
theorem links_ : ∀ c : Fin 3, Platform.Linked.linked (page c) sites (Layout.pc (code base).pc listing) listing.words 30 = true := by decide +kernel
theorem loaded_ : Claim.Loaded (accessPlan base) (machine c) [code base] :=
  OpenDoor.resize.loaded (by decide) (by decide) (Platform.Linked.links (bytes := page c) (sites := sites) (pc := Layout.pc (code base).pc listing) (words := listing.words) (count := 30) (ret := home) (links_ c))
theorem only : OnlyThese (accessPlan base) [code base] := by
  intro p x e
  simp only [accessPlan, Layout.plan] at e
  split at e
  · next ok => exact ⟨_, List.mem_singleton_self _, _, ok.1, ok.2⟩
  · cases e
theorem entered : At (machine c) (Layout.pc (code base).pc (code base).text 0) (first c) := by
  have entry : Layout.pc (code base).pc (code base).text 0 = BitVec.ofNat 64 0x80000420 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args c) (m := mapping) (i := 0x80000420) rfl (checked c) (by decide +kernel)
theorem registers : (first c).regs.gpr = regs0 c := rfl
theorem link : (first c).regs.gpr[30] = (machine c).ret := by
  rw [show (machine c).ret = home from rfl]; simp only [registers]; exact Vector.getElem_setIfInBounds_self (by decide)
theorem stackPointer : (first c).regs.SP_EL0 = 0x1000000c0#64 := rfl
theorem below_ : below (first c) 96 = 0x100000060#64 := by rw [below, stackPointer]; decide
theorem budget : ByteBudget (machine c) (first c) 0x100000000 0xc0 := by
  have all : ByteBudget (machine c) (first c) ((first c).regs.SP_EL0 - BitVec.ofNat 64 0xc0) 0xc0 :=
    Platform.Linked.byteBudget (d := args c) 0x80000420#64 window 0x100000000 0xc0 (by decide) (by decide) (by decide +kernel) rfl
  rw [stackPointer] at all; exact all
theorem room_ : StackGiven 96 (machine c) (first c) := by
  have last := (budget c).slice 6 96 (by decide)
  exact ⟨by rw [below_]; exact last, by rw [stackPointer]; decide, by rw [stackPointer]; decide, by rw [stackPointer]; decide⟩

/-! ## The structs and the text -/
theorem bytesAt {a n : Nat} {x : BitVec (n * 8)} (ok : mapping.rangeOK a n = true) (eq : ∀ j : Fin n, page c (a + j.val) = x.extractLsb' (8 * j.val) 8) :
    ReadOK (first c) (memory (first c)) (BitVec.ofNat 64 a) n x := Platform.Linked.readElement (d := args c) mapping 0x80000420#64 a n x rfl ok eq
theorem readable {a n : Nat} (low : 0x100000000 ≤ a) (high : a + n ≤ 0x100000000 + 0xc0) : Access.ReadGrant (first c) (BitVec.ofNat 64 a) n := by
  have h : ReadOK (first c) (memory (first c)) (BitVec.ofNat 64 a) n (Versions.pack (fun j => page c (a + j)) n) := bytesAt c (inside low high) (fun j => (Versions.pack_byte (fun j => page c (a + j)) j.isLt).symm)
  exact ⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩
def held : header.Held :=
  ⟨((#v[before c], #v[BitVec.ofNat 64 (many c)], ()), (#v[0x80030000#64], #v[0x80030004#64], #v[0x80030008#64], ()), ()), (List.replicate (many c) 0#8, ()), (), (), (), (), ()⟩
theorem old_ : old (held c) = before c := rfl
theorem was_ : (was (held c)).toNat = many c := by revert c; decide
theorem size_ : size (first c) = asked c := by
  rw [size, arg_of (first c) 2 (by decide)]; simp only [registers]; revert c; decide +kernel
theorem allowed_ : allowed (header.seen (first c)) (held c) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> revert c <;> decide
theorem holder_base : holder.base (first c) = BitVec.ofNat 64 0x100000000 := by
  show arg 64 (first c) 0 = _; rw [arg_of (first c) 0 (by decide)]; simp only [registers]; revert c; decide +kernel
theorem pool_base : pool.base (first c) = BitVec.ofNat 64 0x100000010 := by
  show arg 64 (first c) 1 = _; rw [arg_of (first c) 1 (by decide)]; simp only [registers]; revert c; decide +kernel
theorem shown : ∀ c : Fin 3, (∀ j : Fin 8, page c (0x100000000 + j.val) = (before c).extractLsb' (8 * j.val) 8) ∧ (∀ j : Fin 8, page c (0x100000008 + j.val) = (BitVec.ofNat 64 (many c)).extractLsb' (8 * j.val) 8) ∧
    (∀ j : Fin 8, page c (0x100000010 + j.val) = (0x80030000#64).extractLsb' (8 * j.val) 8) ∧ (∀ j : Fin 8, page c (0x100000018 + j.val) = (0x80030004#64).extractLsb' (8 * j.val) 8) ∧ (∀ j : Fin 8, page c (0x100000020 + j.val) = (0x80030008#64).extractLsb' (8 * j.val) 8) ∧
    (∀ j : Fin 16, page c (0x100000030 + j.val) = 0) := by decide +kernel
theorem holder0 : Versions.wordView (memory (first c)) (holder.base (first c) + BitVec.ofNat 64 0) 8 (before c) := by
  rw [holder_base, ← BitVec.ofNat_add]
  exact (bytesAt c (a := 0x100000000) (n := 8) (x := before c) (inside (by decide) (by decide)) (shown c).1).bytes
theorem holder1 : Versions.wordView (memory (first c)) (holder.base (first c) + BitVec.ofNat 64 8) 8 (BitVec.ofNat 64 (many c)) := by
  rw [holder_base, ← BitVec.ofNat_add]
  exact (bytesAt c (a := 0x100000008) (n := 8) (x := BitVec.ofNat 64 (many c)) (inside (by decide) (by decide)) (shown c).2.1).bytes
theorem pool0 : Versions.wordView (memory (first c)) (pool.base (first c) + BitVec.ofNat 64 0) 8 0x80030000#64 := by
  rw [pool_base, ← BitVec.ofNat_add]
  exact (bytesAt c (a := 0x100000010) (n := 8) (x := 0x80030000#64) (inside (by decide) (by decide)) (shown c).2.2.1).bytes
theorem pool1 : Versions.wordView (memory (first c)) (pool.base (first c) + BitVec.ofNat 64 8) 8 0x80030004#64 := by
  rw [pool_base, ← BitVec.ofNat_add]
  exact (bytesAt c (a := 0x100000018) (n := 8) (x := 0x80030004#64) (inside (by decide) (by decide)) (shown c).2.2.2.1).bytes
theorem pool2 : Versions.wordView (memory (first c)) (pool.base (first c) + BitVec.ofNat 64 16) 8 0x80030008#64 := by
  rw [pool_base, ← BitVec.ofNat_add]
  exact (bytesAt c (a := 0x100000020) (n := 8) (x := 0x80030008#64) (inside (by decide) (by decide)) (shown c).2.2.2.2.1).bytes
theorem holder_given : Memory.BlockGiven holder (machine c) (first c) (held c).blocks.1 := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, Memory.Holds.field (holder0 c) (Memory.Holds.field (holder1 c) trivial), valid_free _ (by decide) _⟩, ?_⟩
  · rw [holder_base]; decide
  · rw [holder_base]; decide
  · rw [holder_base]; decide
  · rw [holder_base]; exact readable c (by decide) (by decide)
  · intro _
    rw [holder_base]
    have b := (budget c).slice 0 16 (by decide)
    exact ⟨⟨b.low, b.normal⟩, b.byte, b.inW⟩
theorem pool_given : Memory.BlockGiven pool (machine c) (first c) (held c).blocks.2.1 := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, Memory.Holds.field (pool0 c) (Memory.Holds.field (pool1 c) (Memory.Holds.field (pool2 c) trivial)), valid_free _ (by decide) _⟩, ?_⟩
  · rw [pool_base]; decide
  · rw [pool_base]; decide
  · rw [pool_base]; decide
  · rw [pool_base]; exact readable c (by decide) (by decide)
  · exact nofun
theorem text_at : text.place.address (first c) = before c := by
  change (if holder.base (first c) = 0 then 0 else number (memory (first c)) (holder.base (first c) + BitVec.ofNat 64 0) 8) = _
  rw [ite_eq_right (holder_given c).some]
  exact number_of_view (holder0 c)
theorem length_ : (bytes_ (held c)).length = many c := List.length_replicate
theorem text_given : ArrayGiven text (machine c) (first c) (bytes_ (held c)) := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, ?_⟩, fun no => absurd rfl no⟩
  · change (if holder.base (first c) = 0 then 0 else (number (memory (first c)) (holder.base (first c) + BitVec.ofNat 64 8) 8).toNat) = _
    rw [ite_eq_right (holder_given c).some, number_of_view (holder1 c)]
    exact (was_ c).trans (length_ c).symm
  · rw [text_at]
    have h : (before c).toNat + 1 * (bytes_ (held c)).length ≤ 2^55 := by rw [length_]; revert c; decide
    exact h
  · exact Nat.mod_one _
  · rw [text_at]
    have h : Access.ReadGrant (first c) (before c) (1 * (bytes_ (held c)).length) := by
      rw [length_]
      by_cases z : c = 0
      · subst c
        exact ⟨⟨by decide, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · rw [show before c = BitVec.ofNat 64 0x100000030 from ite_eq_right z, show many c = 16 from ite_eq_right z]
        exact readable c (by decide) (by decide)
    exact h
  · intro i hi
    have hi : i < (bytes_ (held c)).length := hi
    rw [length_] at hi
    have z : c ≠ 0 := by rintro rfl; exact absurd hi (Nat.not_lt_zero _)
    rw [show many c = 16 from ite_eq_right z] at hi
    have zero_ : ((bytes_ (held c))[i]?.getD 0) = 0#8 := by
      change ((List.replicate (many c) 0#8)[i]?.getD 0) = _
      rw [List.getElem?_replicate]; split <;> rfl
    have b := (bytesAt c (a := 0x100000030 + i) (n := 1) (x := 0#8) (inside (by omega) (by omega)) fun j => by
      have j0 : j.val = 0 := by omega
      rw [j0, Nat.add_zero, (shown c).2.2.2.2.2 ⟨i, hi⟩]; rfl).bytes
    rw [text_at, show before c = BitVec.ofNat 64 0x100000030 from ite_eq_right z]
    have h : Versions.wordView (memory (first c)) (BitVec.ofNat 64 0x100000030 + BitVec.ofNat 64 (1 * i)) 1 ((bytes_ (held c))[i]?.getD 0) := by
      rw [zero_, Nat.one_mul, ← BitVec.ofNat_add]; exact b
    exact h

theorem allocAt : alloc.entry.start base (first c) = 0x80030000#64 := by
  change (if pool.base (first c) = 0 then 0 else number (memory (first c)) (pool.base (first c) + BitVec.ofNat 64 0) 8) = _
  rw [ite_eq_right (pool_given c).some]; exact number_of_view (pool0 c)
theorem renewAt : renew.entry.start base (first c) = 0x80030004#64 := by
  change (if pool.base (first c) = 0 then 0 else number (memory (first c)) (pool.base (first c) + BitVec.ofNat 64 8) 8) = _
  rw [ite_eq_right (pool_given c).some]; exact number_of_view (pool1 c)
theorem giveAt : release.entry.start base (first c) = 0x80030008#64 := by
  change (if pool.base (first c) = 0 then 0 else number (memory (first c)) (pool.base (first c) + BitVec.ofNat 64 16) 8) = _
  rw [ite_eq_right (pool_given c).some]; exact number_of_view (pool2 c)
theorem distinct : header.Distinct base (first c) := by
  refine .cons (fun b mb _ same => ?_) (.cons (fun b mb _ same => ?_) (List.pairwise_singleton _ _))
  · rcases List.mem_cons.mp mb with e | mb
    · subst b; rw [allocAt, renewAt] at same; exact absurd same (by decide)
    · cases List.mem_singleton.mp mb; rw [allocAt, giveAt] at same; exact absurd same (by decide)
  · cases List.mem_singleton.mp mb; rw [renewAt, giveAt] at same; exact absurd same (by decide)
theorem three {P : Assumption → Prop} (a0 : P alloc) (a1 : P renew) (a2 : P release) : ∀ a ∈ header.assumed, P a := by
  intro a mem
  rcases List.mem_cons.mp mem with e | mem
  · subst a; exact a0
  · rcases List.mem_cons.mp mem with e | mem
    · subst a; exact a1
    · cases List.mem_singleton.mp mem; exact a2
theorem rets : ∀ c : Fin 3, 0xd65f03c0#32 = Platform.Linked.wordAt (page c) 0x80030000 ∧ 0xd65f03c0#32 = Platform.Linked.wordAt (page c) 0x80030004 ∧ 0xd65f03c0#32 = Platform.Linked.wordAt (page c) 0x80030008 := by decide +kernel
theorem available : ∀ a ∈ header.assumed, a.outside ≠ .quiet → a.entry.start base (first c) ≠ 0#64 →
    (∃ i, (machine c).code (a.entry.start base (first c)) i) ∧ (a.entry.pointer = true → Through.Apart (a.entry.start base (first c)) [code base]) := by
  refine three (fun _ _ => ?_) (fun _ _ => ?_) fun _ _ => ?_
  · rw [allocAt]
    refine ⟨⟨0xd65f03c0#32, 0x80030000, by decide +kernel, rfl, (rets c).1⟩, ?_⟩
    intro _ f mf; cases List.mem_singleton.mp mf; decide +kernel
  · rw [renewAt]
    refine ⟨⟨0xd65f03c0#32, 0x80030004, by decide +kernel, rfl, (rets c).2.1⟩, ?_⟩
    intro _ f mf; cases List.mem_singleton.mp mf; decide +kernel
  · rw [giveAt]
    refine ⟨⟨0xd65f03c0#32, 0x80030008, by decide +kernel, rfl, (rets c).2.2⟩, ?_⟩
    intro _ f mf; cases List.mem_singleton.mp mf; decide +kernel

/-! ## Nothing overlaps -/
/-- An area without a byte lies apart from all others. -/
theorem apart_empty {meet : List (Nat × Nat × Meet)} {all : List Memory.Area} (h : ApartAll meet all) (w : Bool) (p : BitVec 64) : ApartAll meet (all ++ [⟨w, p, 0⟩]) := by
  intro i j hi hj lt
  rw [List.length_append, List.length_singleton] at hi hj
  have li : i < all.length := by omega
  rcases Nat.lt_or_ge j all.length with lj | ge
  · simp only [List.getElem_append_left li, List.getElem_append_left lj]
    exact h i j li lj lt
  · obtain rfl : j = all.length := by omega
    refine .inr (.inl ?_)
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
    exact nofun
theorem apart_ : ApartAll [] (regions (first c) (held c)) := by
  unfold regions
  rw [below_, holder_base, pool_base, text_at, length_]
  by_cases z : c = 0
  · subst c
    exact apart_empty (all := [⟨true, 0x100000060#64, 96⟩, ⟨true, BitVec.ofNat 64 0x100000000, 16⟩, ⟨false, BitVec.ofNat 64 0x100000010, 24⟩]) (apart_below (by decide +kernel)) false _
  · have e : before c = 0x100000030#64 := ite_eq_right z
    have n : many c = 16 := ite_eq_right z
    rw [e, n]; exact apart_below (by decide +kernel)
theorem ordinary (z : c ≠ 0) : Ordinary header.blocks header.arrays (first c) (held c).blocks (held c).arrays := by
  have e : Memory.areas (first c) header.blocks (held c).blocks ++ arrayAreas (first c) header.arrays (held c).arrays =
      [⟨true, 0x100000000#64, 16⟩, ⟨false, 0x100000010#64, 24⟩, ⟨false, 0x100000030#64, 16⟩] := by
    change [(⟨true, holder.base (first c), 16⟩ : Memory.Area), ⟨false, pool.base (first c), 24⟩, ⟨false, text.place.address (first c), 1 * (bytes_ (held c)).length⟩] = _
    rw [holder_base, pool_base, text_at, length_, show before c = 0x100000030#64 from ite_eq_right z, show many c = 16 from ite_eq_right z]
  refine ⟨?_, ?_, ?_⟩
  · rw [e]; decide
  · rw [e]; decide
  · refine ⟨fun _ => ?_, trivial⟩
    change 2 ≤ (bytes_ (held c)).length
    rw [length_, show many c = 16 from ite_eq_right z]; decide
end OpenDoor.resize.Example
end
