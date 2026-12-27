/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.S.Exit
public import IsaWitness.Release.Export.SveV1.S.ExitDefs
public import IsaWitness.Release.Export.SveV1.S.Abort
public import IsaWitness.Release.Export.SveV1.S.Finish
public import IsaWitness.Release.Export.SveV1.S.Pass

open IsaWitness.Std.SveV1 (StoreExit storeRunExit)
@[expose] public noncomputable section
open IsaWitness.Std.SveV1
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

variable [dc : IsaWitness.ModelIface.Step.S3DcKit.Facts]
  [IsaWitness.ModelIface.Step.S3Straddle.Facts] [IsaWitness.ModelIface.Step.S3WriteP.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]

variable [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]

open Bytes
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem storeFinishExit
    [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts]
    {W : Footprint} {sX s : State} (w : BitVec 32) (imm : Bool)
    (valid : imm = false → (w.extractLsb' 16 5).toNat ≠ 31)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) (wb : WBMap sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20) :
    let p := planOf s w true imm
    let res := (storeFinish w imm p.vlBits).run s
    let rn := w.extractLsb' 5 5
    ∃ u seed, u = { s with choiceOcc := u.choiceOcc } ∧
      (StoreExit W sX u p (sourceByte s w p)
        (accSVEV2 .MemOp_STORE false true (if imm then rn.toNat != 31 else true) seed s.regs)
        res ∨ (rn.toNat = 31 ∧ LdstKit.spBad s.regs = true ∧
          res = AArch64_SPAlignmentFault () u)) := by
  obtain ⟨u, seed, same, run⟩ := storeFinishRun s w imm valid
  refine ⟨u, seed, same, ?_⟩
  rcases run with walk | fault
  · left
    have regs : u.regs = s.regs := congrArg (·.regs) same
    have iu : ExecInvW W sX u :=
      readSame regs (congrArg (·.mem) same) (congrArg (·.tags) same) inv
    have desc (tag : Bool) : accSVEV2 .MemOp_STORE false true tag seed s.regs =
        accSVEV2 .MemOp_STORE false true tag seed u.regs := by rw [regs]
    rw [desc] at walk ⊢
    exact storeRunExit ram iu memory wb host walk
  · exact .inr fault

end CertiFFI.Card.Rules.Std.SveV1
