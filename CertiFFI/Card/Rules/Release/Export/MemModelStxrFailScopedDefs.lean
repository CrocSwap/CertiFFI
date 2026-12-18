/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionData.Shims
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreCompose
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreComposeMono
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.Internal.Receipt.Transport
public import IsaWitness.ModelIface.Arch.Interface.S3El3Traps
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
public import IsaWitness.ModelIface.Step.Interface.S3CallSub
public import IsaWitness.ModelIface.Step.Interface.S3DataAbort
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Export.InstructionData.TwoRun.Internal.Trace.DataTrace.TypedMemDefs
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionData.StxrFail

@[expose] public section

namespace CertiFFI.Card.Rules.Release.Export.MemModelStxrFailScoped
set_option autoImplicit false
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.MemModel.Bridge IsaWitness.Std.Leak

/-- A valued write with an SME, DCZero or GCS arch access kind: classified explicit by the bridge
(`armCls`) but not by the CT lane's `isExplicitV3`. -/
def IsArchExtraWrite : Sail.ConcurrencyInterfaceV1.Event → Prop
  | .memWrite _ _ _ (.AK_arch (.SAcc_SME _)) (some _) _ => True
  | .memWrite _ _ _ (.AK_arch (.SAcc_DCZero _)) (some _) _ => True
  | .memWrite _ _ _ (.AK_arch (.SAcc_GCS _)) (some _) _ => True
  | _ => False

/-- Unconditional form (any state): NOT proved here and stays OPEN. The scoped form is
`exclusivePass_noArchExtra` below. -/
def ExclusivePassNoArchExtra : Prop :=
  ∀ (va : BitVec 64) (n : Int) (s t : IsaWitness.Std.State) (b : Bool),
    AArch64_ExclusiveMonitorsPass va n s = .ok b t →
      ∀ e ∈ eventDelta s t, ¬ IsArchExtraWrite e

section CTScope
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof

variable
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [IsaWitness.ModelIface.Step.S3WriteP.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [IsaWitness.ModelIface.Step.S3CallSub.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ExclusiveMonitor.Facts]

/-- **O-StxrFail, scoped form (Doug, 20261216T214519)**: as `Bridge.StxrFailPathNoExplicitWrite`,
except that the monitor check is covered only for SUCCESSFUL runs (`.ok b t`) from states in the
CT scope (`exclusivePass_noArchExtra`: EL20 regime, no RME, debug off (MDE = HDE = 0), AArch64
EL0, data memory backed, `.ok` translation, model TLB off, access width 1..16, footprint invariant
`ExecInvW`). Every other component is unconditional, as in the unscoped obligation. -/
def StxrFailPathNoExplicitWriteCT : Prop :=
  (∀ (W : Footprint) (sX s t : IsaWitness.Std.State) (va : BitVec 64) (n : Nat) (b : Bool),
    WriteFpOK W → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX → Mem.Store.MemPremises sX →
    ExecInvW W sX s → Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20 →
    SizeOK n → AArch64_ExclusiveMonitorsPass va (n : Int) s = .ok b t →
    ∀ e ∈ eventDelta s t, ¬ IsExplicitWrite e) ∧
  (∀ address : BitVec 64, NoExplicitWrite (SPESetDataVirtualAddress address)) ∧
  NoExplicitWrite (readReg ArmFull.Register.SPESampleInFlight) ∧
  (∀ (n : Int) (width : Nat), NoExplicitWrite (X_read n width)) ∧
  (∀ (n : Int) (width : Nat) (v : BitVec width), NoExplicitWrite (X_set n width v)) ∧
  NoExplicitWrite (SP_read ()) ∧ NoExplicitWrite (CheckSPAlignment ()) ∧
  (∀ (memop : MemOp) (acqrel tagchecked : Bool),
    NoExplicitWrite (CreateAccDescExLDST memop acqrel tagchecked)) ∧
  (∀ acctype : AccessType, NoExplicitWrite (BigEndian acctype)) ∧
  (∀ n : Nat, NoExplicitWrite (__UNKNOWN_bits n)) ∧
  (∀ n : Nat, NoExplicitWrite (Sail.ConcurrencyInterfaceV1.PreSail.occLabel n : SailM _)) ∧
  (∀ (l : Sail.ConcurrencyInterfaceV1.ChoiceLabel) (n : Nat),
    NoExplicitWrite (Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector_at l n : SailM _)) ∧
  (∀ (b : Bool) (msg : String), NoExplicitWrite (ArmFull.assert b msg))

end CTScope
end CertiFFI.Card.Rules.Release.Export.MemModelStxrFailScoped
