module
public import OpenDoor.one.Proof
public import CertiFFI.Card.Entry.CallSafety.PlatformStack

/-! One start state that meets every condition of `result`: a = 9, b = 5, the caller's x19 = 111, SP = 8192. The stack of the function is
the 32 bytes from 8160 to 8191. At the end x0 = 5, and x19 and SP are as before. -/
@[expose] public noncomputable section
namespace OpenDoor.one.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 200000
open OpenDoor.one OpenDoor.one.Steps.one

/-- Byte `j` of a list of 32-bit words. -/
def part (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8

/-- Memory: the code at its address, 0 elsewhere. The stack needs no contents. -/
def page (i : Nat) : BitVec 8 :=
  if 4196336 ≤ i ∧ i < 4196364 then part [0xf81e0ff3, 0x8b010013, 0xf9000fe0, 0xf9400fe0, 0xcb000260, 0xf84207f3, 0xd65f03c0] (i - 4196336) else 0

def sites : List Nat := [4196336, 4196340, 4196344, 4196348, 4196352, 4196356, 4196360]
/-- Page 1, that is 4096 to 8191, may be written. -/
def mapping := Platform.Linked.mappingFor sites 4096 [1]
abbrev back := 0x3000#64
/-- The function may write the 32 bytes from 8160 on and nothing else. -/
abbrev machine := Platform.Linked.outputEnv page sites back 8160 32
/-- The start: the registers, then SP. -/
abbrev args : SynCore.Input :=
  ⟨page, (((((Vector.replicate 31 0).setIfInBounds 0 9).setIfInBounds 1 5).setIfInBounds 19 111)).setIfInBounds 30 back,
    0x2000, false, 2#2⟩
abbrev start := @Platform.Linked.state args mapping 4196336#64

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
  Platform.Linked.initialAt (d := args) (i := 4196336) rfl checked (by decide +kernel)

/-- The stack: 32 bytes below SP that can be written, one by one and in steps of 16. -/
theorem grant : ByteBudget machine start (start.regs.SP_EL0 - BitVec.ofNat 64 32) 32 :=
  Platform.Linked.byteBudget (d := args) 4196336#64 writable 8160 32 (by decide) (by decide) (by decide +kernel) rfl

/-- The result is written out: no condition is left. -/
theorem runs : ∃ t, Run machine 7 start t ∧
    Recorded accessPlan machine (KitMem.InFootX (start.regs.SP_EL0 - BitVec.ofNat 64 32) 32) 7 start t ∧ t.regs._PC = 0x3000#64 ∧
    ∃ g V, atState start g 0x2000#64 none V t ∧ Claim.Kept 1 start g ∧ g[19] = 111#64 ∧
      Versions.Effect (Claim.memory start) V (start.regs.SP_EL0 - BitVec.ofNat 64 32) 32 ∧ Claim.reg 64 g 0 = 5#64 := by
  obtain ⟨t, path, log, stop, g, V, there, kept, effect, value⟩ := result accessPlan machine start placed safe
    (Platform.Linked.det checked) entered grant (by decide +kernel) (by decide +kernel) rfl
  exact ⟨t, path, log, stop, g, V, there, kept, kept 19 (by decide) (by decide), effect,
    value.trans (by decide +kernel)⟩

/-- ALL CONDITIONS CAN HOLD TOGETHER: this start state meets them. The type is that of `result` with `False` in the place of what it says about the end, and then `¬`. -/
theorem can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [] plan E s <|
    let bottom := s.regs.SP_EL0 - BitVec.ofNat 64 32
    ByteBudget E s bottom 32 → (32 ≤ s.regs.SP_EL0.toNat ∧ s.regs.SP_EL0.toNat ≤ 2^55 ∧ s.regs.SP_EL0.toNat % 16 = 0) →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False :=
  fun bad => bad accessPlan machine start placed safe (Platform.Linked.det checked) entered grant (by decide +kernel) (by decide +kernel) rfl

end OpenDoor.one.Example
end

#print axioms OpenDoor.one.Example.runs
#print axioms OpenDoor.one.Example.can_hold
