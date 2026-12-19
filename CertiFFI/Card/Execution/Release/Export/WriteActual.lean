/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SingleNoSve

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open IsaWitness.Std.Leak.TypedMem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace CertiFFI.Card.Execution.Std.Leak.TypedMem
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- The typed write has one V3 data event at its actual address and width. -/
theorem single_write_traceV3 (va : BitVec 64) (size : Nat) (acc : AccessDescriptor)
    (aligned ispair : Bool) (v : BitVec (size * 8)) (s t : State)
    (ha : Access va size acc true)
    (mte2Off : featureAt s.regs .FEAT_MTE2 = false)
    (tmeOff : featureAt s.regs .FEAT_TME = false)
    (speOff : Register.SPESampleInFlight.get s.regs = false)
    (walk : ∀ (u m : State) (ad : AddressDescriptor), u.regs = s.regs → u.mem = s.mem →
      AArch64_TranslateAddress va acc aligned size u = .ok ad m → IsFault ad = false →
      EventsPrefix u m ∧ dataVATraceV3 (eventDelta u m) = [] ∧
      NormalWB ad.memattrs ∧ Translate.isMMIO ad.paddress.address.toNat = false)
    (h1 : AArch64_MemSingle_set__1 va size acc aligned ispair v s = .ok () t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some va.toNat, size, true)] :=
  singleWriteTrace IsaWitness.ModelIface.Arch.readCtrlAfterWalk
    dataVATraceV3 (.inr rfl) dataVATraceV3_append va size acc aligned ispair s t v ha
    mte2Off tmeOff speOff walk h1


variable [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
variable [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
variable [IsaWitness.ModelIface.Step.S3DcKit.Facts]
variable [IsaWitness.ModelIface.Step.S3Straddle.Facts]
variable [IsaWitness.ModelIface.Arch.S3Straddle.Facts]

variable {W : Footprint} {sX s t : State} {va : BitVec 64} {n : Nat}
  {acc : AccessDescriptor} {aligned pair : Bool} {v : BitVec (n * 8)}


theorem single_write_actualV3 (a : Access va n acc true)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (inv : ExecInvW W sX s)
    (hr : AArch64_MemSingle_set__1 va n acc aligned pair v s = .ok () t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some va.toNat,n,true)] := by
  have o := Recovered.readFacts
  have ctrl := o.controls ram inv host
  exact single_write_traceV3 va n acc aligned pair v s t a (o.memory ram inv mem).noMTE2
    (noTme inv) inv.1.1.1.1.off.speIdle (o.walkV3 a ram inv wb ctrl aligned) hr

end CertiFFI.Card.Execution.Std.Leak.TypedMem
