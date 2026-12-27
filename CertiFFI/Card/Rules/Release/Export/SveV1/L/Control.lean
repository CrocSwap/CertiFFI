/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.L.Control
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.TypedQuantities
public import IsaWitness.Release.Export.SveV1.L.Call
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Walk
public import IsaWitness.ModelIface.Arch.Export.SveV1.L.Fault
public import IsaWitness.ModelIface.Step.Export.SveV1.M

open IsaWitness.Std.SveV1 (byteWalkPrefix)
public section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace CertiFFI.Card.Rules.Std.SveV1
open Leak Leak.TypedMem IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

  [dc : IsaWitness.ModelIface.Step.S3DcKit.Facts]

theorem byteWalkControl {W : Footprint} {sX s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScopeV2 s va acc c)
    (kind : acc.acctype = .AccessType_SVE)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (u : State)
    (hr : u.regs = s.regs) (hm : u.mem = s.mem) :
    ∃ ad m, AArch64_TranslateAddress va acc true 1 u = .ok ad m ∧
      m.regs = s.regs ∧
      (∀ t : State, t.regs = s.regs → t.mem = m.mem → ExecInvW W sX t ∧ t.regs = s.regs) ∧
      (IsFault ad = true → Exception.TranslationFaultShape ad.fault ∧ ad.fault.access = acc) ∧
      (IsFault ad = false →
        Translate.isMMIO ad.paddress.address.toNat = false ∧
        ∃ v, m.mem.get? ad.paddress.address.toNat = some v) := by
  obtain ⟨ad, m, run, _, rest⟩ := byteWalkPrefix scope kind ram inv u hr hm
  exact ⟨ad, m, run, rest⟩

end CertiFFI.Card.Rules.Std.SveV1
