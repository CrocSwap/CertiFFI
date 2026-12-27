/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SynStpOffW
public import CertiFFI.Card.Rules.Release.Export.KitStpHalf
public import CertiFFI.Card.Rules.Release.Export.WriteReadyNormalAF
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.HalfSite
public import CertiFFI.Card.Rules.Release.Export.SvebCycleTaken
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.HalfAF
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.Half
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.KitMem CertiFFI.Card.Rules.Release.Export.KitStore
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
set_option autoImplicit false


open IsaWitness.Std.Translate CertiFFI.Card.Rules.Release.Export.CardProgress
open IsaWitness.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.CodeFetchView
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3 (cclF s4F)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.SynStpOff (stS)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open IsaWitness.Release.Export.ReadReadyView
open CertiFFI.Card.Rules.Release.Export.ReadReadyView
open CertiFFI.Card.Rules.Release.Export.WriteReadyView
open Sail ArmFull
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

theorem storeAF :
    ∃ _ : IsaWitness.ModelIface.ModelFacts.ForArch,
    IsaWitness.ModelIface.Arch.S3Fetch.Facts ∧
    IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts ∧
    IsaWitness.ModelIface.Step.S3ExecSet.Facts ∧
    IsaWitness.ModelIface.Step.S3ExecChain.Facts ∧
    IsaWitness.ModelIface.Step.S3MemHelpers.Facts ∧
    IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts ∧
    IsaWitness.ModelIface.Arch.S3Straddle.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts ∧
    IsaWitness.ModelIface.Step.S3Undef.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts ∧
    IsaWitness.Std.ArchFacts.CfgAtControlLocal ∧ IsaWitness.Std.Cycle.s4_fetchInstr_stmt ∧
    ∃ (canon inv : InventoryWitnesses) (s sF s0 st : State) (c : Translate.Cfg)
      (acc : AccessDescriptor) (drawn : ArmFull.__InstrEnc × BitVec 32) (w : BitVec 32) (see :
      Int),
    S3HypFullG canon inv s c acc ∧ ReachExec s sF s0 drawn w ∧
    st.regs = Register.SEE.set see s0.regs ∧ st.mem = s0.mem ∧
    ∃ (va : BitVec 64) (n : Nat), (∀ i < n, (el0Write? s (va + BitVec.ofNat 64 i)).isSome) ∧
    (∀ i < n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf st (va + BitVec.ofNat 64 i)) ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    ∃ pair : Bool, (pair = true → n = 8 ∨ n = 16) ∧ va.toNat + n ≤ 2 ^ 55 := by
  obtain ⟨c, acc, f, u, d, H, h⟩ := reach
  let st := { u with regs := Register.SEE.set SynStpOffW.seeP u.regs }
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, cclF, s4F,
    _, _, stS, f, u, st, c, acc, d, _, SynStpOffW.seeP, H, h, rfl, rfl,
    dst, 16, destination.2, ?_, by decide, true, by decide, by decide⟩
  intro i hi
  exact IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site (st := st) (see := SynStpOffW.seeP)
    cclF s4F H h rfl rfl (destination.1 i hi)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.HalfAF
