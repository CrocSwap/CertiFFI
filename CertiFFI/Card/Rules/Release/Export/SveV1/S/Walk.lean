/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Walk
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.S.Outcome
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.S.St1bBi
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.S.St1bBr

public section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace CertiFFI.Card.Rules.Std.SveV1
open Leak Leak.TypedMem
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
variable [asf : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

theorem storeSingleTrace {W : Footprint} {sX s t : State}
    {va : BitVec 64} {acc : AccessDescriptor} {v : BitVec 8} {al pair : Bool}
    (kind : acc.acctype = .AccessType_SVE) (wr : acc.write = true)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) (wb : WBMap sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (run : AArch64_MemSingle_set__1 va 1 acc al pair v s = .ok () t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some va.toNat, 1, true)] ∧
    ∃ m ad, AArch64_TranslateAddress va acc al 1 s = .ok ad m ∧
      IsFault ad = false ∧ t.regs = m.regs ∧ t.tags = m.tags ∧
      t.mem = m.mem.insert ad.paddress.address.toNat v := by
  obtain ⟨c, scope⟩ := byteAccessScope (va := va) kind el ns plain ram inv
  have ctrl := readControls ram inv host
  refine storeSingleResult IsaWitness.ModelIface.Arch.readCtrlAfterWalk va acc al pair s t v
    kind (memPremises_of_execInvW' ram inv memory).noMTE2 inv.1.1.2.1.1.2.1 scope.noSPE ?_ run
  intro u m ad hr hm tr ok
  obtain ⟨p, q, result⟩ := byteWalkTrace scope kind (.inr wr) ram inv wb ctrl al u m ad hr hm tr
  exact ⟨p, q, result ok⟩

end CertiFFI.Card.Rules.Std.SveV1
