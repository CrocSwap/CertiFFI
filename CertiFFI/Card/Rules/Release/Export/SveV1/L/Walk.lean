/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.L.Walk
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.WalkQuietBoth
public import IsaWitness.ModelIface.Step.Export.SveV1.L
public import IsaWitness.ModelIface.Arch.Export.UserTranslateCtrl
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.ReadControls
public import IsaWitness.Release.Export.UserReadState
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Proof.SveV1.L.Access
public import IsaWitness.Release.Export.SveV1.L.Entry
public import IsaWitness.Release.Export.UserWalkContract
public import IsaWitness.Release.Export.UserReadMap
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.S3WBMap
public import IsaWitness.Cycle.Export.UserTranslationFacts
public import IsaWitness.ModelIface.Arch.Export.SveV1.M

open IsaWitness.Std.SveV1 (byteAccessScope byteWalkTrace)
public section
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

/-- No read contract or walk premise. The observed byte is in RAM after
any hardware descriptor updates performed by this translation. -/
theorem loadSingleTrace {W : Footprint} {sX s t : State}
    {va : BitVec 64} {acc : AccessDescriptor} {v : BitVec 8} {al pair : Bool}
    (kind : acc.acctype = .AccessType_SVE) (rd : acc.read = true)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) (wb : WBMap sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (run : AArch64_MemSingle_read__1 va 1 acc al pair s = .ok v t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some va.toNat, 1, false)] ∧
    ∃ u m ad, AArch64_TranslateAddress va acc al 1 u = .ok ad m ∧
      IsFault ad = false ∧ t.mem = m.mem ∧ t.mem.get? ad.paddress.address.toNat = some v := by
  obtain ⟨c, scope⟩ := byteAccessScope (va := va) kind el ns plain ram inv
  have ctrl := readControls ram inv host
  refine loadSingleResult IsaWitness.ModelIface.Arch.readCtrlAfterWalk va acc al pair s t v
    kind (memPremises_of_execInvW' ram inv memory).noMTE2 inv.1.1.2.1.1.2.1 scope.noSPE ?_ run
  intro u m ad hr hm tr ok
  obtain ⟨p, q, result⟩ := byteWalkTrace scope kind (.inl rd) ram inv wb ctrl al u m ad hr hm tr
  exact ⟨p, q, result ok⟩

end CertiFFI.Card.Rules.Std.SveV1
