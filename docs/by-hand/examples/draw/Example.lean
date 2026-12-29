module
public import OpenDoor.draw.Proof
public import CertiFFI.Card.Entry.CallSafety.PlatformStruct

/-! One start state that meets every condition of `result`. seed = 5, count = 3. The rounds give 26, 131, 656, so x0 = 656 at the end, after 15 instructions. -/
@[expose] public noncomputable section
namespace OpenDoor.draw.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open OpenDoor.draw OpenDoor.draw.Steps.draw

/-- Byte `j` of a list of 32-bit words. -/
def part (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8

/-- Memory: the code at its address, the struct at 4096, 0 elsewhere. -/
def page (i : Nat) : BitVec 8 :=
  if 268437472 ≤ i ∧ i < 268437500 then part [0xa9400400, 0xb40000a1, 0x8b000800, 0xf1000421, 0x91000400, 0x54ffffa1, 0xd65f03c0] (i - 268437472) else
  if 4096 ≤ i ∧ i < 4112 then part [5, 0, 3, 0] (i - 4096) else 0

def sites : List Nat := [268437472, 268437476, 268437480, 268437484, 268437488, 268437492, 268437496]
def mapping := Platform.Linked.mapping sites 4096
abbrev back := 0x3000#64
abbrev machine := Platform.Linked.imageEnv page sites back
abbrev args : SynCore.Input :=
  ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 4096).setIfInBounds 30 back, 0x2000, false, 2#2⟩
abbrev start := @Platform.Linked.state args mapping 268437472#64

theorem checked : Platform.Linked.valid mapping page sites back = true := by decide +kernel

theorem placed : Loaded image accessPlan machine :=
  loaded (Platform.Linked.links (bytes := page) (sites := sites)
    (pc := site image) (words := listing.words) (count := listing.count) (ret := back) (by decide +kernel))

theorem entered : At machine (site image 0) start :=
  Platform.Linked.initialAt (d := args) (i := 268437472) rfl checked (by decide +kernel)

abbrev contents := Platform.Linked.structContents page 4096 block.parts

theorem given : Claim.BlockGiven block start contents :=
  Platform.Linked.structGiven (d := args) mapping 268437472#64 block 4096 rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The result is written out: no condition is left. -/
theorem runs : ∃ t, Run machine 15 start t ∧
    Recorded accessPlan machine (Claim.InAreas (Claim.areas start [block] (contents, ()))) 15 start t ∧
    t.regs._PC = 0x3000#64 ∧ ∃ g, atState start g start.regs.SP_EL0 none (Claim.memory start) t ∧
      Claim.Kept 2 start g ∧ Claim.reg 64 g 0 = 656#64 := by
  obtain ⟨t, path, log, stop, g, there, kept, result⟩ := result accessPlan machine start placed (Platform.Linked.safe checked)
    (Platform.Linked.det checked) entered (contents, ()) ⟨given, trivial⟩ (by decide +kernel) rfl
  have value : model contents.1[0] contents.2.1[0] = 656#64 := by decide +kernel
  exact ⟨t, path, log, stop, g, there, kept, result.trans value⟩

/-- The library's own form of "the claim is not empty". -/
theorem satisfiable : Claim.ReadsBlocks.Satisfiable code [block] :=
  ⟨accessPlan, machine, start, (contents, ()), placed, Platform.Linked.safe checked,
    Platform.Linked.det checked, entered, by decide +kernel, rfl, ⟨given, trivial⟩, by
      intro a h
      simp only [Claim.areas, List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      decide⟩

/-- ALL CONDITIONS CAN HOLD TOGETHER: this start state meets them. The type is that of `result` with `False` in the place of what it says about the end, and then `¬`. -/
theorem can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [] plan E s <|
    ∀ xs, Claim.All s [block] xs → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False :=
  fun bad => bad accessPlan machine start placed (Platform.Linked.safe checked) (Platform.Linked.det checked) entered (contents, ()) ⟨given, trivial⟩ (by decide +kernel) rfl

end OpenDoor.draw.Example
end

#print axioms OpenDoor.draw.Example.runs
#print axioms OpenDoor.draw.Example.satisfiable
#print axioms OpenDoor.draw.Example.can_hold
