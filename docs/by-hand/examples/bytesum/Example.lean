module
public import OpenDoor.bytesum.Proof
public import CertiFFI.Card.Entry.CallSafety.PlatformStack

/-! One start state that meets every condition of `result`: x = 0x0807060504030201 (the bytes 1, 2, ..., 8), SP = 8192, and the guard holds 0x1122334455667788.
The stack of the function is the 32 bytes from 8160 to 8191. At the end x0 = 36, and SP is as before. -/
@[expose] public noncomputable section
namespace OpenDoor.bytesum.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 200000
open OpenDoor.bytesum OpenDoor.bytesum.Steps.bytesum

/-- Byte `j` of a list of 32-bit words. -/
def byteOf (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8

/-- Memory: the code at its address, the slot with the address of the guard, the guard, 0 elsewhere. The stack needs no contents. -/
def page (i : Nat) : BitVec 8 :=
  if 268437488 ≤ i ∧ i < 268437628 then byteOf [0xd10083ff, 0xf0000461, 0xf9462c21, 0x910003e2, 0xa9017bfd, 0x910043fd, 0xf9400023, 0xf90007e3, 0xd2800003, 0xd2800021, 0x8b010043, 0x91000421, 0x381ff060, 0xd348fc00, 0xf100243f, 0x54ffff61, 0xd2800021, 0xd2800000, 0x8b010043, 0x91000421, 0x385ff063, 0x8b030000, 0xf100243f, 0x54ffff61, 0xf0000461, 0xf9462c21, 0xf94007e3, 0xf9400022, 0xeb020063, 0xd2800002, 0x54000081, 0xa9417bfd, 0x910083ff, 0xd65f03c0, 0x94002c82] (i - 268437488) else
  if 269024344 ≤ i ∧ i < 269024352 then byteOf [0x1008dd50, 0] (i - 269024344) else
  if 269016400 ≤ i ∧ i < 269016408 then byteOf [0x55667788, 0x11223344] (i - 269016400) else 0

def sites : List Nat := [268437488, 268437492, 268437496, 268437500, 268437504, 268437508, 268437512, 268437516, 268437520, 268437524, 268437528, 268437532, 268437536, 268437540, 268437544, 268437548, 268437552, 268437556, 268437560, 268437564, 268437568, 268437572, 268437576, 268437580, 268437584, 268437588, 268437592, 268437596, 268437600, 268437604, 268437608, 268437612, 268437616, 268437620, 268437624]
/-- Page 1, that is 4096 to 8191, may be written, and the page of the guard, too. -/
def mapping := Platform.Linked.mappingFor sites 269024344 [1, 65677]
abbrev back := 0x3000#64
/-- The function may write the 32 bytes from 8160 on and nothing else. -/
abbrev machine := Platform.Linked.outputEnv page sites back 8160 32
/-- The start: the registers, then SP. -/
abbrev args : SynCore.Input :=
  ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 0x0807060504030201).setIfInBounds 30 back,
    0x2000, false, 2#2⟩
abbrev start := @Platform.Linked.state args mapping 268437488#64

theorem checked : Platform.Linked.valid mapping page sites back = true := by decide +kernel
theorem writable : mapping.outputOK 8160 32 = true := by decide +kernel

theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have apart : (sites.all fun i => decide (i + 4 ≤ 8160 ∨ 8160 + 32 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using apart

theorem placed : Loaded image accessPlan machine :=
  loaded (Platform.Linked.links (bytes := page) (sites := sites)
    (pc := site image) (words := listing.words) (count := listing.count) (ret := back) (by decide +kernel))

theorem entered : At machine (site image 0) start :=
  Platform.Linked.initialAt (d := args) (i := 268437488) rfl checked (by decide +kernel)

/-- The stack: 32 bytes below SP that can be written, one by one and in steps of 16. -/
theorem grant : ByteBudget machine start (start.regs.SP_EL0 - BitVec.ofNat 64 32) 32 :=
  Platform.Linked.byteBudget (d := args) 268437488#64 writable 8160 32 (by decide) (by decide) (by decide +kernel) rfl

abbrev bottom : BitVec 64 := start.regs.SP_EL0 - BitVec.ofNat 64 32

/-- The address of the guard, from the program file. -/
def guard : BitVec 64 := 0x1008dd50

/-- The slot holds the address of the guard. -/
theorem slotCell : Claim.GuardCell start bottom 32 slot guard :=
  ⟨Platform.Linked.readWord (d := args) mapping 268437488#64 269024344 guard rfl (by decide +kernel) (by decide +kernel), by unfold Versions.Apart; decide +kernel⟩
/-- The guard holds 0x1122334455667788. -/
theorem guardCell : Claim.GuardCell start bottom 32 guard 0x1122334455667788 :=
  ⟨Platform.Linked.readWord (d := args) mapping 268437488#64 269016400 0x1122334455667788 rfl (by decide +kernel) (by decide +kernel), by unfold Versions.Apart; decide +kernel⟩

/-- The result is written out: no condition is left. -/
theorem runs : ∃ t, Run machine 118 start t ∧ Recorded accessPlan machine (scope bottom guard) 118 start t ∧ t.regs._PC = 0x3000#64 ∧
    ∃ g V, atState start g 0x2000#64 none V t ∧ Claim.Kept 4 start g ∧
      Versions.Effect (Claim.memory start) V bottom 32 ∧ Claim.reg 64 g 0 = 36#64 := by
  obtain ⟨t, path, log, stop, g, V, there, kept, effect, value⟩ := result guard 0x1122334455667788 accessPlan machine start placed safe
    (Platform.Linked.det checked) entered grant (by decide +kernel) (by decide) slotCell guardCell (by decide +kernel) rfl
  exact ⟨t, path, log, stop, g, V, there, kept, effect, value.trans (by decide +kernel)⟩

/-- ALL CONDITIONS CAN HOLD TOGETHER: this start state meets them. The type is that of `result` with `False` in the place of what it says about the end, and then `¬`. -/
theorem can_hold : ¬ ∀ (guard v : BitVec 64) (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [] plan E s <|
    let bottom := s.regs.SP_EL0 - BitVec.ofNat 64 32
    ByteBudget E s bottom 32 → (32 ≤ s.regs.SP_EL0.toNat ∧ s.regs.SP_EL0.toNat ≤ 2^55 ∧ s.regs.SP_EL0.toNat % 16 = 0) →
    guard.toNat % 8 = 0 → Claim.GuardCell s bottom 32 slot guard → Claim.GuardCell s bottom 32 guard v → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False :=
  fun bad => bad guard 0x1122334455667788 accessPlan machine start placed safe (Platform.Linked.det checked) entered grant (by decide +kernel) (by decide) slotCell guardCell (by decide +kernel) rfl

end OpenDoor.bytesum.Example
end
#print axioms OpenDoor.bytesum.Example.can_hold
