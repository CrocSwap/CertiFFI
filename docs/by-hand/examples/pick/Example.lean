module
public import OpenDoor.pick.Proof
public import CertiFFI.Card.Entry.CallSafety.PlatformStruct
public import CertiFFI.Card.Entry.CallSafety.PlatformTable

/-! One start state that meets every condition of `result`. x0 = 18, so entry 18 & 15 = 2 comes out. -/
@[expose] public noncomputable section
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
open OpenDoor.pick OpenDoor.pick.Steps.pick OpenDoor.pick.Start CertiFFI.Card.Entry.CallSafety.Claim.Memory

/-- The call with x0 = 18 returns after 5 instructions, and w0 is 4, the third entry of the table. No condition is left. -/
theorem runs : ∃ t, Run machine 5 start t ∧ t.regs._PC = 0x3000#64 ∧ ∃ g V, atState start g start.regs.SP_EL0 none V t ∧ Claim.reg 32 g 0 = 4#32 := by
  obtain ⟨t, path, _, stop, g, V, there, _, answer, _⟩ := result.works accessPlan machine start placed (Platform.Linked.safe checked)
    (Platform.Linked.det checked) entered nofun given nofun () trivial () trivial trivial (fun h => absurd rfl h) apart (by decide +kernel) rfl
  have value : model start.regs.gpr[0] = 4#32 := by decide +kernel
  exact ⟨t, path, stop, g, V, there, Eq.trans answer value⟩

end OpenDoor.pick.Example
end
