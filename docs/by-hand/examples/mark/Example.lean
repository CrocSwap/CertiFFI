module
public import OpenDoor.mark.Proof
public import CertiFFI.Card.Entry.CallSafety.PlatformStruct
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput

/-! One start state that meets every condition of `result`. The 8 bytes between the two stores keep their value. -/
@[expose] public noncomputable section
namespace OpenDoor.mark.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open OpenDoor.mark OpenDoor.mark.Steps.mark

/-- Byte `j` of a list of 32-bit words. -/
def part (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8

/-- Memory: the code at its address, the struct at 4096, 0 elsewhere. -/
def page (i : Nat) : BitVec 8 :=
  if 268437456 ≤ i ∧ i < 268437468 then part [0xf9000001, 0xf9000802, 0xd65f03c0] (i - 268437456) else
  if 4096 ≤ i ∧ i < 4120 then part [1, 2, 3, 4, 5, 6] (i - 4096) else 0

def sites : List Nat := [268437456, 268437460, 268437464]
/-- Page 1, that is 4096 to 8191, may be written. -/
def mapping := Platform.Linked.mappingFor sites 4096 [1]
abbrev back := 0x3000#64
/-- The function may write the 24 bytes of the struct and nothing else. -/
abbrev machine := Platform.Linked.outputEnv page sites back 4096 24
abbrev args : SynCore.Input :=
  ⟨page, ((((Vector.replicate 31 0).setIfInBounds 0 4096).setIfInBounds 1 0x11).setIfInBounds 2 0x22).setIfInBounds 30 back,
    0x2000, false, 2#2⟩
abbrev start := @Platform.Linked.state args mapping 268437456#64

theorem checked : Platform.Linked.valid mapping page sites back = true := by decide +kernel
theorem writable : mapping.outputOK 4096 24 = true := by decide +kernel

theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have apart : (sites.all fun i => decide (i + 4 ≤ 4096 ∨ 4096 + 24 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using apart

theorem placed : Loaded image accessPlan machine :=
  loaded (Platform.Linked.links (bytes := page) (sites := sites)
    (pc := site image) (words := listing.words) (count := listing.count) (ret := back) (by decide +kernel))

theorem entered : At machine (site image 0) start :=
  Platform.Linked.initialAt (d := args) (i := 268437456) rfl checked (by decide +kernel)

theorem first : WriteNormalOK machine start 4096#64 8 :=
  Platform.Linked.Mapping.outputWindow (d := args) 268437456#64 writable 4096 8 (by omega) (by omega)

theorem second : WriteNormalOK machine start (4096#64 + 16) 8 :=
  Platform.Linked.Mapping.outputWindow (d := args) 268437456#64 writable 4112 8 (by omega) (by omega)

/-- The result is written out: no condition is left. -/
theorem runs : ∃ t, Run machine 3 start t ∧
    Recorded accessPlan machine (fun x => Claim.bytes 4096#64 8 x ∨ Claim.bytes (4096#64 + 16) 8 x) 3 start t ∧
    t.regs._PC = 0x3000#64 ∧ ∃ V, atState start start.regs.gpr start.regs.SP_EL0 none V t ∧
      Versions.wordView V 4096#64 8 0x11#64 ∧ Versions.wordView V (4096#64 + 16) 8 0x22#64 ∧
      ∀ q, ¬ Claim.bytes 4096#64 8 q → ¬ Claim.bytes (4096#64 + 16) 8 q → V q = Claim.memory start q :=
  result accessPlan machine start placed safe (Platform.Linked.det checked) entered 4096 0x11 0x22
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) first second (by decide +kernel) rfl

/-- ALL CONDITIONS CAN HOLD TOGETHER: this start state meets them. The type is that of `result` with `False` in the place of what it says about the end, and then `¬`. -/
theorem can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [] plan E s <|
    ∀ p v w : BitVec 64, s.regs.gpr[0] = p → s.regs.gpr[1] = v → s.regs.gpr[2] = w → p.toNat % 8 = 0 → p.toNat + 24 ≤ 2^55 →
    WriteNormalOK E s p 8 → WriteNormalOK E s (p + 16) 8 → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False :=
  fun bad => bad accessPlan machine start placed safe (Platform.Linked.det checked) entered 4096 0x11 0x22
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) first second (by decide +kernel) rfl

end OpenDoor.mark.Example
end

#print axioms OpenDoor.mark.Example.runs
#print axioms OpenDoor.mark.Example.can_hold
