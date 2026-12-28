/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunStoreFrame
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.MemSet2D
public import IsaWitness.Release.Export.TwoRunFetchUpdateView
public import CertiFFI.Card.Rules.Release.Export.WriteReadyNormal
public import IsaWitness.Release.Export.KitStpHalf
public import CertiFFI.Card.Rules.Release.Export.KitStoreVec
public import IsaWitness.Release.Export.TwoRunCycleFetchS0

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
open IsaWitness.Release.TwoRun
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Leak
open IsaWitness.Std.UserView IsaWitness.ModelIface.Step.TwoRun
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 40000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr

abbrev Plan := List (Nat × Option LeafUpdate)

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet

open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open WriteReadyView

end CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
end
