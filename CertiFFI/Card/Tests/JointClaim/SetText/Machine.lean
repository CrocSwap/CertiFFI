/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.SetText.Proof
import CertiFFI.Card.Entry.CallSafety.JointClaimOwnGives
import CertiFFI.Card.Entry.CallSafety.WorksWrite
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.ThroughRules
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
noncomputable section
namespace CertiFFI.Card.Tests.SetText.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-! ## The machine -/
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def page (i : Nat) : BitVec 8 :=
  if 0x80000310 ≤ i ∧ i < 0x80000384 then wordByte [0xa9bd7bfd, 0x910003fd, 0xa90153f3, 0xaa0103f3, 0xaa0203e1, 0xa9025bf5, 0xaa0203f6, 0xaa0003f5, 0xf9400262, 0xaa1303e0, 0xd63f0040, 0xb40001a0, 0x3900001f, 0xaa0003f4, 0xaa1303e0, 0xf94002a1, 0xf9400662, 0xd63f0040, 0xa9005ab4, 0x52800020, 0xa94153f3, 0xa9425bf5, 0xa8c37bfd, 0xd65f03c0, 0xa94153f3, 0x52800000, 0xa9425bf5, 0xa8c37bfd, 0xd65f03c0] (i - 0x80000310) else
  if 0x80030000 ≤ i ∧ i < 0x80030008 then wordByte [0xd65f03c0, 0xd65f03c0] (i - 0x80030000) else
  if i = 0x100000000 then 0x20 else if i = 0x100000004 then 1 else
  if i = 0x100000008 then 16 else
  if i = 0x100000012 ∨ i = 0x10000001a then 3 else
  if i = 0x100000013 ∨ i = 0x10000001b then 0x80 else
  if i = 0x100000018 then 4 else 0
def sites : List Nat := (List.range 29).map (0x80000310 + 4 * ·) ++ [0x80030000, 0x80030004]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [0x100000]
abbrev home : BitVec 64 := 0x3000#64
abbrev base : BitVec 64 := 0x80000000#64
abbrev regs0 : Vector (BitVec 64) 31 := ((((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 1 0x100000010).setIfInBounds 2 1).setIfInBounds 30 home
abbrev args : SynCore.Input := ⟨page, regs0, 0x1000000d0, false, 0#2⟩
abbrev first : State := @Platform.Linked.state args mapping 0x80000310#64
abbrev machine : Env := Platform.Linked.outputEnv page sites home 0x100000000 0xd0
theorem mapped : (Platform.Linked.valid mapping page sites home && mapping.outputPagesOK 0x100000000 0xd0) = true := by decide +kernel
theorem checked : Platform.Linked.valid mapping page sites home = true := (Bool.and_eq_true_iff.mp mapped).1
theorem window : mapping.outputOK 0x100000000 0xd0 = true := Platform.Linked.Mapping.output_of_pages (Bool.and_eq_true_iff.mp mapped).2
theorem inside {a n : Nat} (low : 0x100000000 ≤ a) (high : a + n ≤ 0x100000000 + 0xd0) : mapping.rangeOK a n = true := range_part (range_of_output window) low high
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 0x100000000 ∨ 0x100000000 + 0xd0 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
theorem det : CodeDet machine.code := Platform.Linked.det checked
theorem loaded_ : Claim.Loaded (accessPlan base) machine [code base] :=
  CertiFFI.Card.Tests.SetText.loaded (by decide) (by decide) (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc (code base).pc listing) (words := listing.words) (count := 29) (ret := home) (by decide +kernel))
theorem only : OnlyThese (accessPlan base) [code base] := by
  intro p x e
  simp only [accessPlan, Layout.plan] at e
  split at e
  · next ok => exact ⟨_, List.mem_singleton_self _, _, ok.1, ok.2⟩
  · cases e
theorem entered : At machine (Layout.pc (code base).pc (code base).text 0) first := by
  have entry : Layout.pc (code base).pc (code base).text 0 = BitVec.ofNat 64 0x80000310 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 0x80000310) rfl checked (by decide +kernel)
theorem registers : first.regs.gpr = regs0 := rfl
theorem link : first.regs.gpr[30] = machine.ret := by
  rw [show machine.ret = home from rfl]; simp only [registers]; exact Vector.getElem_setIfInBounds_self (by decide)
theorem stackPointer : first.regs.SP_EL0 = 0x1000000d0#64 := rfl
theorem below_ : below first 112 = 0x100000060#64 := by rw [below, stackPointer]; decide
theorem room_ : StackGiven 112 machine first := by
  have all : ByteBudget machine first (first.regs.SP_EL0 - BitVec.ofNat 64 0xd0) 0xd0 :=
    Platform.Linked.byteBudget (d := args) 0x80000310#64 window 0x100000000 0xd0 (by decide) (by decide) (by decide +kernel) rfl
  have last := all.slice 6 112 (by decide)
  rw [stackPointer] at last
  exact ⟨by rw [below, stackPointer]; exact last, by rw [stackPointer]; decide, by rw [stackPointer]; decide, by rw [stackPointer]; decide⟩

/-! ## The struct -/
theorem bytes_ {a n : Nat} {x : BitVec (n * 8)} (ok : mapping.rangeOK a n = true) (eq : ∀ j : Fin n, page (a + j.val) = x.extractLsb' (8 * j.val) 8) :
    ReadOK first (memory first) (BitVec.ofNat 64 a) n x := Platform.Linked.readElement (d := args) mapping 0x80000310#64 a n x rfl ok eq
theorem readable {a n : Nat} (low : 0x100000000 ≤ a) (high : a + n ≤ 0x100000000 + 0xd0) : Access.ReadGrant first (BitVec.ofNat 64 a) n := by
  have h : ReadOK first (memory first) (BitVec.ofNat 64 a) n (Versions.pack (fun j => page (a + j)) n) := bytes_ (inside low high) (fun j => (Versions.pack_byte (fun j => page (a + j)) j.isLt).symm)
  exact ⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩

theorem budget : ByteBudget machine first 0x100000000 0xd0 :=
  Platform.Linked.byteBudget (d := args) 0x80000310#64 window 0x100000000 0xd0 (by decide) (by decide) (by decide +kernel) rfl
def held : header.Held :=
  ⟨(pairData 0x100000020 16, pairData 0x80030000 0x80030004, ()), (), (), (), (), (), ()⟩
theorem block_ : block held = [(0x100000020#64, 0)] := by decide
theorem size_ : size first = 1#64 := by
  rw [size, arg_of first 2 (by decide)]; simp only [registers]; decide +kernel
theorem allowed_ : allowed (header.seen first) held :=
  ⟨show size first ≠ 0#64 by rw [size_]; decide, by decide, by decide⟩
theorem holder_base : holder.base first = BitVec.ofNat 64 0x100000000 := by
  show arg 64 first 0 = _; rw [arg_of first 0 (by decide)]; simp only [registers]; decide +kernel
theorem holder0 : Versions.wordView (memory first) (holder.base first + BitVec.ofNat 64 0) 8 0x100000020#64 := by
  rw [holder_base, ← BitVec.ofNat_add]
  exact (bytes_ (a := 0x100000000) (n := 8) (x := 0x100000020#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem holder1 : Versions.wordView (memory first) (holder.base first + BitVec.ofNat 64 8) 8 0x10#64 := by
  rw [holder_base, ← BitVec.ofNat_add]
  exact (bytes_ (a := 0x100000008) (n := 8) (x := 0x10#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem holder_given : Memory.BlockGiven holder machine first held.blocks.1 := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, Memory.Holds.field holder0 (Memory.Holds.field holder1 trivial), valid_free _ (by decide) _⟩, ?_⟩
  · rw [holder_base]; decide
  · rw [holder_base]; decide
  · rw [holder_base]; decide
  · rw [holder_base]; exact readable (by decide) (by decide)
  · intro _
    rw [holder_base]
    have b := budget.slice 0 16 (by decide)
    exact ⟨⟨b.low, b.normal⟩, b.byte, b.inW⟩
theorem pool_base : pool.base first = BitVec.ofNat 64 0x100000010 := by
  show arg 64 first 1 = _; rw [arg_of first 1 (by decide)]; simp only [registers]; decide +kernel
theorem pool0 : Versions.wordView (memory first) (pool.base first + BitVec.ofNat 64 0) 8 0x80030000#64 := by
  rw [pool_base, ← BitVec.ofNat_add]
  exact (bytes_ (a := 0x100000010) (n := 8) (x := 0x80030000#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem pool1 : Versions.wordView (memory first) (pool.base first + BitVec.ofNat 64 8) 8 0x80030004#64 := by
  rw [pool_base, ← BitVec.ofNat_add]
  exact (bytes_ (a := 0x100000018) (n := 8) (x := 0x80030004#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem pool_given : Memory.BlockGiven pool machine first held.blocks.2.1 := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, Memory.Holds.field pool0 (Memory.Holds.field pool1 trivial), valid_free _ (by decide) _⟩, ?_⟩
  · rw [pool_base]; decide
  · rw [pool_base]; decide
  · rw [pool_base]; decide
  · rw [pool_base]; exact readable (by decide) (by decide)
  · exact nofun

theorem getAt : alloc.entry.start base first = 0x80030000#64 := by
  change (if pool.base first = 0 then 0 else number (memory first) (pool.base first + BitVec.ofNat 64 0) 8) = _
  rw [ite_eq_right pool_given.some]; exact number_of_view pool0
theorem putAt : release.entry.start base first = 0x80030004#64 := by
  change (if pool.base first = 0 then 0 else number (memory first) (pool.base first + BitVec.ofNat 64 8) 8) = _
  rw [ite_eq_right pool_given.some]; exact number_of_view pool1
theorem distinct : header.Distinct base first := by
  refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
  intro b mb _ same
  obtain rfl := List.mem_singleton.mp mb
  rw [getAt, putAt] at same
  exact absurd same (by decide)
theorem available : ∀ a ∈ header.assumed, a.outside ≠ .quiet → a.entry.start base first ≠ 0#64 →
    (∃ i, machine.code (a.entry.start base first) i) ∧ (a.entry.pointer = true → Through.Apart (a.entry.start base first) [code base]) := by
  intro a mem _ _
  rcases List.mem_cons.mp mem with h | h
  · subst a; rw [getAt]
    refine ⟨⟨0xd65f03c0#32, 0x80030000, by decide +kernel, rfl, by decide +kernel⟩, ?_⟩
    intro _ f mf; cases List.mem_singleton.mp mf; decide +kernel
  · cases List.mem_singleton.mp h; rw [putAt]
    refine ⟨⟨0xd65f03c0#32, 0x80030004, by decide +kernel, rfl, by decide +kernel⟩, ?_⟩
    intro _ f mf; cases List.mem_singleton.mp mf; decide +kernel

theorem apart_ : ApartAll [] (regions first) := by
  unfold regions
  rw [below_, holder_base, pool_base]
  exact apart_below (by decide +kernel)

theorem ordinary : Ordinary header.blocks header.arrays first held.blocks held.arrays := by
  have e : Memory.areas first header.blocks held.blocks ++ arrayAreas first header.arrays held.arrays =
      [⟨true, 0x100000000#64, 16⟩, ⟨false, 0x100000010#64, 16⟩] := by
    change [(⟨true, holder.base first, 16⟩ : Memory.Area),⟨false,pool.base first,16⟩] = _
    rw [holder_base, pool_base]
  refine ⟨?_, ?_, trivial⟩ <;> rw [e] <;> decide
end CertiFFI.Card.Tests.SetText.Example
end
