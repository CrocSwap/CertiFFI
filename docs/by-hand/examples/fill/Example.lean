/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OpenDoor.fill.Proof
public import CertiFFI.Card.Entry.CallSafety.LibraryOwn
public import CertiFFI.Card.Entry.CallSafety.KnownCall
public import CertiFFI.Card.Entry.CallSafety.PlatformStack
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput
@[expose] public noncomputable section
namespace OpenDoor.fill.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Library
open IsaWitness.Release.Export.Entry.CallSafety.Claim.Library (Frame)
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX)
open IsaWitness.Release.Export.KitMem (Untagged)
open OpenDoor.fill OpenDoor.fill.Steps.fill
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev home : BitVec 64 := 0x5000#64
def part (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j/4]?.getD 0).extractLsb' (8 * (j%4)) 8
def codeFill : List (BitVec 32) := (List.range listing.count).map listing.words
def codeCopy : List (BitVec 32) := (List.range 5).map (Own.memsetCode 0).text.words

/-- The bytes of fill.elf, with our memset, at the two functions. -/
def page (i : Nat) : BitVec 8 :=
  if 0x100000d0 ≤ i ∧ i < 0x100000f4 then part codeFill (i - 0x100000d0) else
  if 0x10000100 ≤ i ∧ i < 0x10000114 then part codeCopy (i - 0x10000100) else
  0

def sites : List Nat := (List.range 9).map (0x100000d0 + 4 * ·) ++ (List.range 5).map (0x10000100 + 4 * ·)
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
  ⟨page, (((((Vector.replicate 31 0).setIfInBounds 0 8064).setIfInBounds 1 0x1234).setIfInBounds 2 4).setIfInBounds 19 7).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x100000d0#64

theorem fill_code : ∀ i < listing.count, machine.code (site image i) (listing.words i) := by
  have all : ((List.range listing.count).all fun i => decide (0x100000d0 + 4 * i ∈ sites ∧ site image i = BitVec.ofNat 64 (0x100000d0 + 4 * i) ∧
      listing.words i = Platform.Linked.wordAt page (0x100000d0 + 4 * i))) = true := by decide +kernel
  intro i hi
  have h := of_decide_eq_true (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  exact ⟨_, h.1, h.2.1, h.2.2⟩

theorem copy_code : ∀ i < (Own.memsetCode memsetPC).text.count,
    machine.code (Layout.pc memsetPC (Own.memsetCode memsetPC).text i) ((Own.memsetCode memsetPC).text.words i) := by
  have all : ((List.range (Own.memsetCode memsetPC).text.count).all fun i => decide (0x10000100 + 4 * i ∈ sites ∧
      Layout.pc memsetPC (Own.memsetCode memsetPC).text i = BitVec.ofNat 64 (0x10000100 + 4 * i) ∧
      (Own.memsetCode memsetPC).text.words i = Platform.Linked.wordAt page (0x10000100 + 4 * i))) = true := by decide +kernel
  intro i hi
  have h := of_decide_eq_true (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  exact ⟨_, h.1, h.2.1, h.2.2⟩

def copyPlan : AccessPlan :=
  Layout.plan (fun _ => memsetPC) (fun _ => (Own.memsetCode memsetPC).width) [(Own.memsetCode memsetPC).text]
def both : AccessPlan := KnownCall.both accessPlan copyPlan

theorem placed : Loaded image both machine := KnownCall.first (loaded fill_code)
theorem copy : Claim.Loaded both machine [Own.memsetCode memsetPC] := by
  have own : Layout.Placed copyPlan machine memsetPC (Own.memsetCode memsetPC).text (Own.memsetCode memsetPC).width :=
    Layout.placed (base := fun _ => memsetPC) (width := fun _ => (Own.memsetCode memsetPC).width) (ts := [(Own.memsetCode memsetPC).text])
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

theorem owes : Owes 48 machine start :=
  ⟨by change 8064 + 4 ≤ 2^55; decide, fun i hi => whole.write i 1 (by have hi' : i < 4 := hi; omega), fun i hi => by
      have hi' : i < 4 := hi
      refine clear (q := 8064#64 + BitVec.ofNat 64 i) (.inl ?_)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega⟩

theorem next_apart : ¬ Own.CodeAt (Own.memsetCode memsetPC) (callPC + 4#64) := by
  have all : ((List.range (Own.memsetCode memsetPC).text.count).all fun i =>
      decide (callPC + 4#64 ≠ Layout.pc memsetPC (Own.memsetCode memsetPC).text i)) = true := by decide +kernel
  rintro ⟨i, hi, eq⟩
  exact of_decide_eq_true (List.all_eq_true.mp all i (List.mem_range.mpr hi)) eq

/-- THE ASSUMPTION IS TRUE HERE, for every state `s` of this machine: at the address of the call stands our own memset, not the one of the program. -/
theorem assumed (s : State) : AssumedAt Library.memset machine 48 s memsetPC [callPC] :=
  Own.memsetAssumed safe (Platform.Linked.det checked) copy fun b mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact next_apart

theorem entered' : At machine (Layout.pc code.pc code.text 0) start := (show site image 0 = Layout.pc code.pc code.text 0 by decide +kernel) ▸ entered

/-- What a claim says about this one call. -/
theorem claim_here {r : BitVec 64 → BitVec 64} {c : BitVec 64 → BitVec 8} (claim : Fills r c) :
    ∃ n t, Mixed both machine (Frame 32 start) [memsetPC] start.regs.SP_EL0 n start t ∧ Home machine start t ∧ t.regs.gpr[0] = r 4#64 ∧ t.regs.gpr[19] = 7#64 ∧
      (∀ i < 4, memory t (8064#64 + BitVec.ofNat 64 i) = some (c 0x1234#64)) ∧ memory t 8068#64 = some 0#8 := by
  obtain ⟨n, t, way, stop, _, g, V, snap, x0, kept, bytes, rest⟩ :=
    claim both machine start 48 placed safe (Platform.Linked.det checked) entered' (by decide) (assumed start) stack owes (by decide) rfl
  refine ⟨n, t, way, ⟨stop, snap.2.2.1⟩, by rw [snap.2.1]; exact x0, by rw [snap.2.1]; exact (kept 19 (by decide) (by decide)).trans (by decide +kernel), fun i lt => ?_, ?_⟩
  · exact (snap.2.2.2.2 _ (untagged_at (p := 8064#64) (n := 4) (by decide) lt)).trans (bytes i lt)
  · have old : memory start 8068#64 = some 0#8 :=
      (Platform.Linked.readElement (d := args) mapping 0x100000d0#64 8068 1 0#8 rfl (by decide +kernel) (by decide +kernel)).bytes 0 (by decide)
    refine (snap.2.2.2.2 8068#64 (by change (8068#64 : BitVec 64).toNat < 2^55; decide)).trans ((rest 8068#64 ?_ (clear (.inl (by decide)))).trans old)
    rintro ⟨i, hi, e⟩
    have hi' : i < 4 := hi
    have e' : 8068#64 = 8064#64 + BitVec.ofNat 64 i := e
    have n := congrArg BitVec.toNat e'
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at n
    omega

/-- NO CONDITION IS LEFT: from this state `fill` returns 4, the four bytes are 0x34, the byte behind them is still 0, and x19 is still 7. -/
theorem runs : ∃ n t, Mixed both machine (Frame 32 start) [memsetPC] start.regs.SP_EL0 n start t ∧ Home machine start t ∧ t.regs.gpr[0] = 4#64 ∧ t.regs.gpr[19] = 7#64 ∧
    (∀ i < 4, memory t (8064#64 + BitVec.ofNat 64 i) = some 0x34#8) ∧ memory t 8068#64 = some 0#8 := claim_here result

/-- THE PREMISES CAN HOLD TOGETHER, the assumption about memset included. The type is that of `result` with `False` in the place of what it says about the end, and
then `¬`. So a program could write it from the type of `result` alone. -/
theorem can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State) (room : Nat), Called code [] plan E s <|
    room % 16 = 0 → AssumedAt Library.memset E room s memsetPC [callPC] → StackGiven (32 + room) E s → Owes room E s →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False :=
  fun bad => bad both machine start 48 placed safe (Platform.Linked.det checked) entered' (by decide) (assumed start) stack owes (by decide) rfl

/-! ## Wrong models. Each is FALSE, not only unproved. All at this one start state. -/
/-- "It returns n + 1": false. -/
theorem wrong_result : ¬ Fills (fun n => n + 1) (fun c => c.setWidth 8) := by
  intro claim
  obtain ⟨_, t, a, ta, x, _⟩ := runs
  obtain ⟨_, u, b, ub, y, _⟩ := claim_here claim
  obtain rfl := a.one_return safe b ta ub
  exact absurd (x.symm.trans y) (by decide)

/-- "It always writes zeros": false. -/
theorem wrong_zero : ¬ Fills (fun n => n) (fun _ => 0) := by
  intro claim
  obtain ⟨_, t, a, ta, _, _, x, _⟩ := runs
  obtain ⟨_, u, b, ub, _, _, y, _⟩ := claim_here claim
  obtain rfl := a.one_return safe b ta ub
  exact absurd ((x 0 (by decide)).symm.trans (y 0 (by decide))) (by decide)

/-- "It writes the SECOND byte of c": false. -/
theorem wrong_byte : ¬ Fills (fun n => n) (fun c => (c >>> 8).setWidth 8) := by
  intro claim
  obtain ⟨_, t, a, ta, _, _, x, _⟩ := runs
  obtain ⟨_, u, b, ub, _, _, y, _⟩ := claim_here claim
  obtain rfl := a.one_return safe b ta ub
  exact absurd ((x 0 (by decide)).symm.trans (y 0 (by decide))) (by decide)

end OpenDoor.fill.Example
end
