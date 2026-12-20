/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Decode
public import IsaWitness.Release.Export.TwoRunMachineTop

/-! Close the actual cycle after the followed decode. The cycle is a
function of its start, so the end reached through the decoder is the end
of the given cycle. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView IsaWitness.Std.Exception
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.TwoRunMachineTop
set_option autoImplicit false

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}

/-- `good` is established by the retirement of a completed decode in a
related state. `bad` is established by the end of the cycle after a taken
exception. An exception of the actual decode at a followed call must be a
taken one. -/
theorem finish [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    {real : Type} [SailReal real] {s f m t r' : State}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {good bad : State → Prop}
    (off : Debug.Off s) (reach : ReachExec s f m drawn w)
    (running : Halted () m = .ok false m)
    (top : machineTop real s = .ok () t)
    (decoded : Decoded real Rel Stop w r' m)
    (commit : ∀ x, Rel r' x →
      (__DecodeA64 (real := real) m.regs._PC.toNat w : SailM Unit) m = .ok () x →
      ∃ u v, PMUEvent PMU_EVENT_INST_RETIRED x = .ok () u ∧ userEnd u = .ok () v ∧ good v)
    (stop : ∀ rm am e x, Rel rm am → am.mem = m.mem → Stop rm r' am e x →
      (__DecodeA64 (real := real) m.regs._PC.toNat w : SailM Unit) m = .error (.User e) x →
      e = .Error_ExceptionTaken () ∧ ∃ v, userEnd x = .ok () v ∧ bad v) :
    good t ∨ bad t := by
  obtain ⟨a,⟨req,s0,s1,s2,s3,draw,poll,reset,pre,addr⟩,fetch,mid⟩ := reach
  rcases decoded with ⟨x,dec,rel⟩ | ⟨rm,am,e,x,rel,mem,dec,st⟩
  · obtain ⟨u,v,event,done,g⟩ := commit x rel dec
    have same := machineTop_of_decodeA64_ok (real := real) off draw poll reset pre addr fetch mid
      running dec event done
    rw [top] at same
    cases same
    exact .inl g
  · obtain ⟨rfl,v,done,b⟩ := stop rm am e x rel mem st dec
    have same := machineTop_of_decodeA64_exceptionTaken (real := real) off draw poll reset pre
      addr fetch mid running dec done
    rw [top] at same
    cases same
    exact .inr b

end CertiFFI.Card.Interrupt.Replay
end
