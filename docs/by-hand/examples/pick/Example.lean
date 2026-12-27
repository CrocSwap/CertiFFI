import OpenDoor.pick.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStruct
import CertiFFI.Card.Entry.CallSafety.PlatformTable

/-! One start state that meets every condition of `result`. x0 = 18, so entry 18 & 15 = 2 comes out. -/
noncomputable section
namespace OpenDoor.pick.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open OpenDoor.pick OpenDoor.pick.Steps.pick

/-- Byte `j` of a list of 32-bit words. -/
def part (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8

/-- Memory: the code at its address, the table at 0x10000270 = 268436080, 0 elsewhere. -/
def page (i : Nat) : BitVec 8 :=
  if 268435840 ≤ i ∧ i < 268435860 then part [0x92400c00, 0x90000001, 0x9109c021, 0xb8607820, 0xd65f03c0] (i - 268435840) else
  if 268436080 ≤ i ∧ i < 268436144 then part tab (i - 268436080) else 0

def sites : List Nat := [268435840, 268435844, 268435848, 268435852, 268435856]
def mapping := Platform.Linked.mapping sites 268436080
abbrev back := 0x3000#64
abbrev machine := Platform.Linked.imageEnv page sites back
abbrev args : SynCore.Input :=
  ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 18).setIfInBounds 30 back, 0x2000, false, 2#2⟩
abbrev start := @Platform.Linked.state args mapping 268435840#64

theorem checked : Platform.Linked.valid mapping page sites back = true := by decide +kernel

theorem placed : Loaded image accessPlan machine :=
  loaded (Platform.Linked.links (bytes := page) (sites := sites)
    (pc := site image) (words := listing.words) (count := listing.count) (ret := back) (by decide +kernel))

theorem entered : At machine (site image 0) start :=
  Platform.Linked.initialAt (d := args) (i := 268435840) rfl checked (by decide +kernel)

theorem given : Table.InputAt start place 4 16 4 tab := by
  have there := Platform.Linked.tableInputAt (d := args) mapping 268435840#64 268436080 4 16 4 rfl (by decide +kernel) (by decide)
  have same : Platform.Linked.tableValues page 268436080 4 16 = tab := by decide +kernel
  rw [← same]
  exact there

/-- The result is written out: no condition is left. -/
theorem runs : ∃ t, Run machine 5 start t ∧ Recorded accessPlan machine (Claim.bytes place 64) 5 start t ∧
    t.regs._PC = 0x3000#64 ∧ ∃ g, atState start g start.regs.SP_EL0 none (Claim.memory start) t ∧
      Claim.Kept 2 start g ∧ Claim.reg 32 g 0 = 4#32 := by
  obtain ⟨t, path, log, stop, g, there, kept, result⟩ := result accessPlan machine start placed (Platform.Linked.safe checked)
    (Platform.Linked.det checked) entered given (by decide +kernel) rfl
  have value : model start.regs.gpr[0] = 4#32 := by decide +kernel
  exact ⟨t, path, log, stop, g, there, kept, result.trans value⟩

/-- ALL CONDITIONS CAN HOLD TOGETHER: this start state meets them. The type is that of `result` with `False` in the place of what it says about the end, and then `¬`. -/
theorem can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [] plan E s <|
    Table.InputAt s place 4 16 4 tab → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False :=
  fun bad => bad accessPlan machine start placed (Platform.Linked.safe checked) (Platform.Linked.det checked) entered given (by decide +kernel) rfl

end OpenDoor.pick.Example
end

#print axioms OpenDoor.pick.Example.runs
#print axioms OpenDoor.pick.Example.can_hold
