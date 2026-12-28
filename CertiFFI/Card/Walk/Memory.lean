/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Step
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.WriteKeep
public import CertiFFI.Card.Bridge.Release.Export.UserSveReached
open IsaWitness.Release.Export.KitMem (InFootX OwnWritesView)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.KitMem (InFoot Untagged WriteNoAlias)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr

open KitMem
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)

variable {s t : State} {q b : BitVec 64} {n : Nat}

theorem Walks.normal (p : Walks s t) (h : NormalLeaf s q) : NormalLeaf t q := by
  induction p with
  | refl => exact h
  | snoc _ e ih => exact IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken e.1 e.2 ih

theorem Walks.writable (p : Walks s t) (h : (el0Write? s q).isSome) :
    (el0Write? t q).isSome := by
  induction p with
  | refl => exact h
  | snoc _ e ih => exact e.writable ih

theorem Walks.alias (p : Walks s t) (h : WriteNoAlias s b n) : WriteNoAlias t b n := by
  induction p with
  | refl => exact h
  | snoc _ e ih => exact e.wna ih

/-- Only permissions for this store are required at entry. -/
structure StoreAccess (s : State) (b : BitVec 64) (n : Nat) : Prop where
  alias : WriteNoAlias (seeReset s) b n
  wr : ∀ j < n, (el0Write? (seeReset s) (b + BitVec.ofNat 64 j)).isSome
  low : b.toNat + n ≤ 2^55

theorem StoreAccess.carry (h : StoreAccess s b n) (p : Walks (seeReset s) (seeReset t)) :
    StoreAccess t b n := ⟨p.alias h.alias,fun j hj => p.writable (h.wr j hj),h.low⟩

def View (s : State) (V : Bytes) : Prop :=
  ∀ q, Untagged q → el0ReadByte? (seeReset s) q = V q

def Outside (s t : State) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot b n q →
    el0ReadByte? t q = el0ReadByte? (seeReset s) q

theorem Outside.frame {W : BitVec 64 → Prop} (h : Outside s t b n)
    (incl : ∀ q, InFootX b n q → W q) : OwnWritesView s t (TagClosed W) := by
  intro q lo out
  rw [h q lo ?_,el0ReadByte_seeReset]
  rintro ⟨j,hj,eq⟩
  exact out ⟨_,incl _ ⟨j,hj,rfl⟩,eq⟩

theorem Outside.view {V : Bytes} {f : Nat → BitVec 8}
    (h : Outside s t b n) (pre : View s V) (low : b.toNat + n ≤ 2^55)
    (bytes : ∀ j < n, el0ReadByte? t (b + BitVec.ofNat 64 j) = some (f j)) :
    View t (patch V b n f) := by
  intro q hq
  rw [el0ReadByte_seeReset,patch]
  split
  · rename_i hit
    have e := bytes (q-b).toNat hit
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel] at e
    exact e
  · rename_i miss
    rw [h q hq.low ?_,pre q hq]
    unfold Untagged at hq
    rw [inFoot_iff_inFootX (by omega) (by omega)]
    rintro ⟨j,hj,eq⟩
    rw [eq,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at miss
    omega

end CertiFFI.Card.Walk
end
