module
public import OpenDoor.read32.Proof
public import CertiFFI.Card.Entry.CallSafety.PlatformStruct

/-! One start state that meets every condition of `result`. The four bytes start at the odd address 4097. -/
@[expose] public noncomputable section
namespace OpenDoor.read32.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open OpenDoor.read32 OpenDoor.read32.Steps.read32

/-- Byte `j` of a list of 32-bit words. -/
def part (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8

/-- Memory: the code at its address, the bytes 1, 2, 3, 4 from 4097 on, 0 elsewhere. -/
def page (i : Nat) : BitVec 8 :=
  if 268437440 ≤ i ∧ i < 268437448 then part [0xb9400000, 0xd65f03c0] (i - 268437440) else
  if 4096 ≤ i ∧ i < 4104 then part [0x03020100, 4] (i - 4096) else 0

def sites : List Nat := [268437440, 268437444]
def mapping := Platform.Linked.mapping sites 4096
abbrev back := 0x3000#64
abbrev machine := Platform.Linked.imageEnv page sites back
abbrev args : SynCore.Input :=
  ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 4097).setIfInBounds 30 back, 0x2000, false, 2#2⟩
abbrev start := @Platform.Linked.state args mapping 268437440#64

theorem checked : Platform.Linked.valid mapping page sites back = true := by decide +kernel

theorem placed : Loaded image accessPlan machine :=
  loaded (Platform.Linked.links (bytes := page) (sites := sites)
    (pc := site image) (words := listing.words) (count := listing.count) (ret := back) (by decide +kernel))

theorem entered : At machine (site image 0) start :=
  Platform.Linked.initialAt (d := args) (i := 268437440) rfl checked (by decide +kernel)

/-- Byte `j` of the number, from the lowest on. -/
def b (j : Nat) : BitVec 8 := BitVec.ofNat 8 (j + 1)

theorem bytes (j : Nat) (hj : j < 4) : ReadOK start (Claim.memory start) (4097#64 + BitVec.ofNat 64 j) 1 (b j) := by
  have one (k : Nat) (ok : mapping.rangeOK (4097 + k) 1 = true) (eq : page (4097 + k) = b k) :
      ReadOK start (Claim.memory start) (4097#64 + BitVec.ofNat 64 k) 1 (b k) := by
    rw [← BitVec.ofNat_add]
    exact Platform.Linked.readElement (d := args) mapping 268437440#64 (4097 + k) 1 (b k) rfl ok fun i => by
      have : i.val = 0 := by omega
      change page (4097 + k + i.val) = _
      simpa [this] using eq
  match j, hj with
  | 0, _ => exact one 0 (by decide +kernel) (by decide +kernel)
  | 1, _ => exact one 1 (by decide +kernel) (by decide +kernel)
  | 2, _ => exact one 2 (by decide +kernel) (by decide +kernel)
  | 3, _ => exact one 3 (by decide +kernel) (by decide +kernel)

/-- The result is written out: no condition is left. -/
theorem runs : ∃ t, Run machine 2 start t ∧ Recorded accessPlan machine (Claim.bytes 4097#64 4) 2 start t ∧
    t.regs._PC = 0x3000#64 ∧ ∃ g, atState start g start.regs.SP_EL0 none (Claim.memory start) t ∧
      Claim.Kept 1 start g ∧ Claim.reg 64 g 0 = 0x04030201#64 := by
  obtain ⟨t, path, log, stop, g, there, kept, value⟩ := result accessPlan machine start placed
    (Platform.Linked.safe checked) (Platform.Linked.det checked) entered 4097#64 b rfl (by decide) bytes (by decide +kernel) rfl
  exact ⟨t, path, log, stop, g, there, kept, value.trans (by decide +kernel)⟩

/-- ALL CONDITIONS CAN HOLD TOGETHER: this start state meets them. The type is that of `result` with `False` in the place of what it says about the end, and then `¬`. -/
theorem can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [] plan E s <|
    ∀ (p : BitVec 64) (b : Nat → BitVec 8), s.regs.gpr[0] = p → p.toNat + 4 ≤ 2^55 →
    (∀ j < 4, ReadOK s (Claim.memory s) (p + BitVec.ofNat 64 j) 1 (b j)) → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False :=
  fun bad => bad accessPlan machine start placed (Platform.Linked.safe checked) (Platform.Linked.det checked) entered 4097#64 b rfl (by decide) bytes (by decide +kernel) rfl

end OpenDoor.read32.Example
end

#print axioms OpenDoor.read32.Example.runs
#print axioms OpenDoor.read32.Example.can_hold
