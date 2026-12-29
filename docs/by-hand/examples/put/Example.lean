/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OpenDoor.put.Proof
public import CertiFFI.Card.Entry.CallSafety.LibraryOwn
public import CertiFFI.Card.Entry.CallSafety.KnownCall
public import CertiFFI.Card.Entry.CallSafety.PlatformStack
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput
@[expose] public noncomputable section
namespace OpenDoor.put.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Library
open IsaWitness.Release.Export.Entry.CallSafety.Claim.Library (Frame)
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX)
open IsaWitness.Release.Export.KitMem (Untagged)
open OpenDoor.put OpenDoor.put.Steps.put
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev home : BitVec 64 := 0x5000#64
def part (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j/4]?.getD 0).extractLsb' (8 * (j%4)) 8
def codePut : List (BitVec 32) := (List.range listing.count).map listing.words
def codeCopy : List (BitVec 32) := (List.range 6).map (Own.memcpyCode 0).text.words

/-- The bytes of put.elf, with our memcpy, at the two functions, and the four bytes of `in`. -/
def page (i : Nat) : BitVec 8 :=
  if 0x100000d0 ≤ i ∧ i < 0x100000f4 then part codePut (i - 0x100000d0) else
  if 0x10000100 ≤ i ∧ i < 0x10000118 then part codeCopy (i - 0x10000100) else
  if 0x3000 ≤ i ∧ i < 0x3004 then part [0x44434241] (i - 0x3000) else 0

def sites : List Nat := (List.range 9).map (0x100000d0 + 4 * ·) ++ (List.range 6).map (0x10000100 + 4 * ·)
def mapping := Platform.Linked.mappingFor sites 0x3000 [1]
/-- The program may write the 128 bytes below 0x2000: 80 are lent as stack, `out` lies in the others. -/
abbrev machine := Platform.Linked.outputEnv page sites home 8064 128

theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem writable : mapping.outputOK 8064 128 = true := by decide +kernel

theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 8064 ∨ 8064 + 128 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok

abbrev args : SynCore.Input :=
  ⟨page, (((((Vector.replicate 31 0).setIfInBounds 0 8064).setIfInBounds 1 0x3000).setIfInBounds 2 4).setIfInBounds 19 7).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x100000d0#64

theorem put_code : ∀ i < listing.count, machine.code (site image i) (listing.words i) := by
  have all : ((List.range listing.count).all fun i => decide (0x100000d0 + 4 * i ∈ sites ∧ site image i = BitVec.ofNat 64 (0x100000d0 + 4 * i) ∧
      listing.words i = Platform.Linked.wordAt page (0x100000d0 + 4 * i))) = true := by decide +kernel
  intro i hi
  have h := of_decide_eq_true (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  exact ⟨_, h.1, h.2.1, h.2.2⟩

theorem copy_code : ∀ i < (Own.memcpyCode memcpyPC).text.count,
    machine.code (Layout.pc memcpyPC (Own.memcpyCode memcpyPC).text i) ((Own.memcpyCode memcpyPC).text.words i) := by
  have all : ((List.range (Own.memcpyCode memcpyPC).text.count).all fun i => decide (0x10000100 + 4 * i ∈ sites ∧
      Layout.pc memcpyPC (Own.memcpyCode memcpyPC).text i = BitVec.ofNat 64 (0x10000100 + 4 * i) ∧
      (Own.memcpyCode memcpyPC).text.words i = Platform.Linked.wordAt page (0x10000100 + 4 * i))) = true := by decide +kernel
  intro i hi
  have h := of_decide_eq_true (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  exact ⟨_, h.1, h.2.1, h.2.2⟩

def copyPlan : AccessPlan :=
  Layout.plan (fun _ => memcpyPC) (fun _ => (Own.memcpyCode memcpyPC).width) [(Own.memcpyCode memcpyPC).text]
def both : AccessPlan := KnownCall.both accessPlan copyPlan

theorem placed : Loaded image both machine := KnownCall.first (loaded put_code)
theorem copy : Claim.Loaded both machine [Own.memcpyCode memcpyPC] := by
  have own : Layout.Placed copyPlan machine memcpyPC (Own.memcpyCode memcpyPC).text (Own.memcpyCode memcpyPC).width :=
    Layout.placed (base := fun _ => memcpyPC) (width := fun _ => (Own.memcpyCode memcpyPC).width) (ts := [(Own.memcpyCode memcpyPC).text])
      (by decide +kernel) (by simp) copy_code (by decide +kernel)
  exact KnownCall.later own (by decide +kernel)

theorem entered : At machine (site image 0) start := by
  have h := Platform.Linked.initialAt (d := args) (i := 0x100000d0) rfl checked (by decide +kernel)
  exact (show site image 0 = BitVec.ofNat 64 0x100000d0 by decide +kernel) ▸ h

theorem whole : ByteBudget machine start 8064#64 128 := by
  have h := Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x100000d0#64 writable 8064 128 (by decide)
    (by decide) (by decide +kernel) rfl
  exact (show start.regs.SP_EL0 - BitVec.ofNat 64 128 = 8064#64 by change 0x2000#64 - BitVec.ofNat 64 128 = _; decide) ▸ h

theorem stack : StackGiven (32 + 48) machine start := by
  refine ⟨?_, by change 32 + 48 ≤ (0x2000#64 : BitVec 64).toNat; decide, by change (0x2000#64 : BitVec 64).toNat ≤ 2^55; decide,
    by change (0x2000#64 : BitVec 64).toNat % 16 = 0; decide⟩
  have at_ : Memory.below start (32 + 48) = 8064#64 + BitVec.ofNat 64 (16 * 3) := by
    change 0x2000#64 - BitVec.ofNat 64 80 = _
    decide
  rw [at_]
  exact whole.slice 3 80 (by decide)

theorem clear {q : BitVec 64} (off : q.toNat < 8112 ∨ 8192 ≤ q.toNat) : ¬ Library.Stack (32 + 48) start q := by
  rintro ⟨j, hj, eq⟩
  have low : start.regs.SP_EL0 - BitVec.ofNat 64 (32 + 48) = 8112#64 := by
    change 0x2000#64 - BitVec.ofNat 64 80 = _
    decide
  rw [low] at eq
  have := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  omega

theorem letter (i : Nat) (hi : i < 4) : ReadOK start (memory start) (0x3000#64 + BitVec.ofNat 64 i) 1 ([0x41#8, 0x42#8, 0x43#8, 0x44#8][i]) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact Platform.Linked.readElement (d := args) mapping 0x100000d0#64 0x3000 1 0x41 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x100000d0#64 0x3001 1 0x42 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x100000d0#64 0x3002 1 0x43 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x100000d0#64 0x3003 1 0x44 rfl (by decide +kernel) (by decide +kernel)


abbrev text : List (BitVec 8) := [0x41#8, 0x42#8, 0x43#8, 0x44#8]

theorem owes : Owes 48 machine start text where
  count := by change (4#64 : BitVec 64).toNat = 4; decide
  source := ⟨by change 0x3000 + 4 ≤ 2^55; decide, fun i hi => letter i hi, fun i hi => by
      have hi' : i < 4 := hi
      refine clear (q := 0x3000#64 + BitVec.ofNat 64 i) (.inr ?_)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega⟩
  dest := ⟨by change 8064 + 4 ≤ 2^55; decide, fun i hi => whole.write i 1 (by have hi' : i < 4 := hi; omega), fun i hi => by
      have hi' : i < 4 := hi
      refine clear (q := 8064#64 + BitVec.ofNat 64 i) (.inl ?_)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega⟩
  apart := by
    intro i hi j hj eq
    have hi' : i < 4 := hi
    have hj' : j < 4 := hj
    have eq' : 8064#64 + BitVec.ofNat 64 i = 0x3000#64 + BitVec.ofNat 64 j := eq
    have := congrArg BitVec.toNat eq'
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega

theorem next_apart : ¬ Own.CodeAt (Own.memcpyCode memcpyPC) (callPC + 4#64) := by
  have all : ((List.range (Own.memcpyCode memcpyPC).text.count).all fun i =>
      decide (callPC + 4#64 ≠ Layout.pc memcpyPC (Own.memcpyCode memcpyPC).text i)) = true := by decide +kernel
  rintro ⟨i, hi, eq⟩
  exact of_decide_eq_true (List.all_eq_true.mp all i (List.mem_range.mpr hi)) eq

/-- THE ASSUMPTION IS TRUE HERE, for every state `s` of this machine: at the address of the call stands our own memcpy, not the one of the program. -/
theorem assumed (s : State) : AssumedAt Library.memcpy machine 48 s memcpyPC [callPC] :=
  Own.memcpyAssumed safe (Platform.Linked.det checked) copy fun b mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact next_apart

theorem entered' : At machine (Layout.pc code.pc code.text 0) start := (show site image 0 = Layout.pc code.pc code.text 0 by decide +kernel) ▸ entered

/-- What a claim with result `r` and target bytes `c` says about this one call. -/
theorem claim_here {r : BitVec 64 → BitVec 64} {c : List (BitVec 8) → List (BitVec 8)} (claim : Puts r c) :
    ∃ n t, Mixed both machine (Frame 32 start) [memcpyPC] start.regs.SP_EL0 n start t ∧ Home machine start t ∧ t.regs.gpr[0] = r 4#64 ∧
      ∀ i (h : i < (c text).length), i < 4 → memory t (8064#64 + BitVec.ofNat 64 i) = some (c text)[i] := by
  obtain ⟨n, t, way, stop, _, g, V, snap, x0, _, bytes, _⟩ :=
    claim both machine start 48 placed safe (Platform.Linked.det checked) entered' (by decide) (assumed start) stack text owes (by decide) rfl
  refine ⟨n, t, way, ⟨stop, snap.2.2.1⟩, by rw [snap.2.1]; exact x0, fun i h lt => ?_⟩
  exact (snap.2.2.2.2 _ (untagged_at (p := 8064#64) (n := 4) (by decide) lt)).trans (bytes i h)

/-- NO CONDITION IS LEFT: from this state the function returns 4, and "ABCD" stands at the target. -/
theorem runs : ∃ n t, Mixed both machine (Frame 32 start) [memcpyPC] start.regs.SP_EL0 n start t ∧ Home machine start t ∧ t.regs.gpr[0] = 4#64 ∧
    ∀ i (h : i < 4), memory t (8064#64 + BitVec.ofNat 64 i) = some text[i] := by
  obtain ⟨n, t, way, home, x0, bytes⟩ := claim_here result
  exact ⟨n, t, way, home, x0, fun i h => bytes i h h⟩

/-- THE PREMISES CAN HOLD TOGETHER, the assumption about memcpy included. The type is that of `result` with `False` in the place of what it says about the end, and
then `¬`. So a program could write it from the type of `result` alone. -/
theorem can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State) (room : Nat), Called code [] plan E s <|
    room % 16 = 0 → AssumedAt Library.memcpy E room s memcpyPC [callPC] → StackGiven (32 + room) E s → ∀ xs, Owes room E s xs →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False :=
  fun bad => bad both machine start 48 placed safe (Platform.Linked.det checked) entered' (by decide) (assumed start) stack text owes (by decide) rfl

/-! ## Wrong models. Each is FALSE, not only unproved. -/
/-- "It returns n + 1": false. -/
theorem wrong_result : ¬ Puts (fun n => n + 1) (fun xs => xs) := by
  intro claim
  obtain ⟨_, t, a, ta, x, _⟩ := runs
  obtain ⟨_, u, b, ub, y, _⟩ := claim_here claim
  obtain rfl := a.one_return safe b ta ub
  exact absurd (x.symm.trans y) (by decide)

/-- "The target keeps its old bytes" (memcpy's write forgotten; the old bytes are 0 here): false. -/
theorem wrong_forgotten : ¬ Puts (fun n => n) (fun xs => xs.map fun _ => 0#8) := by
  intro claim
  obtain ⟨_, t, a, ta, _, x⟩ := runs
  obtain ⟨_, u, b, ub, _, y⟩ := claim_here claim
  obtain rfl := a.one_return safe b ta ub
  exact absurd ((x 0 (by decide)).symm.trans (y 0 (by decide) (by decide))) (by decide)

/-- "The bytes stand there in reverse order": false. -/
theorem wrong_order : ¬ Puts (fun n => n) List.reverse := by
  intro claim
  obtain ⟨_, t, a, ta, _, x⟩ := runs
  obtain ⟨_, u, b, ub, _, y⟩ := claim_here claim
  obtain rfl := a.one_return safe b ta ub
  exact absurd ((x 0 (by decide)).symm.trans (y 0 (by decide) (by decide))) (by decide)

/-! ## Two wrong claims about what the call must leave alone -/
/-- `Puts` with any other end: the same conditions, and at the return `Done room s xs t`. -/
def PutsWith (Done : Nat → State → List (BitVec 8) → State → Prop) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State) (room : Nat), Called code [] plan E s <|
    room % 16 = 0 → AssumedAt Library.memcpy E room s memcpyPC [callPC] → StackGiven (32 + room) E s → ∀ xs, Owes room E s xs →
    EndedLibrary [memcpyPC] none plan E s (Frame 32 s) fun t => t.regs.SP_EL0 = s.regs.SP_EL0 ∧ Done room s xs t

/-- The right end: x19 as before, and every byte outside the target and the 32 + room bytes below the stack pointer as before. -/
theorem right_end : PutsWith fun room s xs t => t.regs.gpr[19] = s.regs.gpr[19] ∧
    ∀ q, Untagged q → ¬ InFootX s.regs.gpr[0] xs.length q → ¬ Library.Stack (32 + room) s q → memory t q = memory s q := by
  intro plan E s room l good det at0 part assume stack xs owes low lr
  obtain ⟨n, t, way, stop, floats, g, V, snap, _, kept, _, rest⟩ := result plan E s room l good det at0 part assume stack xs owes low lr
  exact ⟨n, t, way, stop, floats, snap.2.2.1, by rw [snap.2.1]; exact kept 19 (by decide) (by decide),
    fun q plain no far => (snap.2.2.2.2 q plain).trans (rest q no far)⟩

theorem refute {Bad : Nat → State → List (BitVec 8) → State → Prop} (no : ∀ t, t.regs.gpr[19] = 7#64 → memory t 8068#64 = some 0#8 → ¬ Bad 48 start text t) : ¬ PutsWith Bad := by
  intro bad
  obtain ⟨_, t, a, pa, _, sa, x19, rest⟩ := right_end both machine start 48 placed safe (Platform.Linked.det checked) entered' (by decide) (assumed start) stack text owes (by decide) rfl
  obtain ⟨_, u, b, pb, _, sb, y⟩ := bad both machine start 48 placed safe (Platform.Linked.det checked) entered' (by decide) (assumed start) stack text owes (by decide) rfl
  obtain rfl := a.one_return safe b ⟨pa, sa⟩ ⟨pb, sb⟩
  have old : memory start 8068#64 = some 0#8 :=
    (Platform.Linked.readElement (d := args) mapping 0x100000d0#64 8068 1 0#8 rfl (by decide +kernel) (by decide +kernel)).bytes 0 (by decide)
  refine no t (x19.trans (by decide +kernel)) ((rest 8068#64 ?_ ?_ ?_).trans old) y
  · change (8068#64 : BitVec 64).toNat < 2^55; decide
  · rintro ⟨i, hi, e⟩
    have hi' : i < 4 := hi
    have e' : 8068#64 = 8064#64 + BitVec.ofNat 64 i := e
    have n := congrArg BitVec.toNat e'
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at n
    omega
  · exact clear (.inl (by decide))

/-- "x19 is 0 afterwards": false; it was 7. -/
theorem wrong_kept : ¬ PutsWith fun _ _ _ t => t.regs.gpr[19] = 0#64 := refute fun _ x _ y => absurd (x.symm.trans y) (by decide)
/-- "The byte right behind the target becomes 1": false. -/
theorem wrong_beside : ¬ PutsWith fun _ s xs t => memory t (s.regs.gpr[0] + BitVec.ofNat 64 xs.length) = some 1#8 :=
  refute fun _ _ x y => absurd (x.symm.trans (show memory _ 8068#64 = some 1#8 from y)) (by decide)

end OpenDoor.put.Example
end
