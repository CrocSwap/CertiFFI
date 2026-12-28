/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Branch
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Point
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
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
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.ModelIface.Step.S3ExecChain (userMidFp)

def ClearPage (s : State) (v : BitVec 64) : Prop :=
  ∀ c, cfgAt s v = some c → ∀ a ∈ (translate c (memOf s) fetchAccess v).alts,
    ∀ pa attr ng gp, a.outcome = .ok pa attr ng gp → gp = false

theorem ClearPage.hop {s t : State} {v : BitVec 64} (h : ClearPage s v)
    (k : Step.Hop s t) : ClearPage t v := by
  intro c cfg a ha pa attr ng gp e
  rw [k.2] at cfg
  obtain ⟨b,hb,eq⟩ := (takenInv_translate' k.1 cfg fetchAccess).2 a ha pa attr ng gp e
  exact h c cfg b hb pa attr ng gp eq

theorem ClearPage.walk {s t : State} {v : BitVec 64} (h : ClearPage s v)
    (k : Walks s t) : ClearPage t v := by
  induction k with
  | refl => exact h
  | snoc _ e ih => exact ih.hop e

theorem ClearPage.guard {s : State} {v : BitVec 64} (h : ClearPage s v) :
    fetchGuarded s v = false := by
  unfold fetchGuarded el0FetchGuarded?
  cases cfg : cfgAt s v with
  | none => rfl
  | some c =>
    specialize h c cfg
    simp only [Option.bind_eq_bind, Option.bind_some]
    generalize translate c (memOf s) fetchAccess v = result at h ⊢
    rcases result with ⟨rs,leaf,alts,res⟩
    rcases alts with _ | ⟨⟨out,upd⟩,tail⟩
    · rfl
    cases out <;> cases tail <;> first | rfl | exact h _ (.head _) _ _ _ _ rfl

private theorem midGP (r t : Regs) (fr : Footprint.restore userMidFp r t = r) :
    Register.InGuardedPage.get t = Register.InGuardedPage.get r := by
  have eq := congrArg Register.InGuardedPage.get fr
  simp only [userMidFp,Footprint.restore,List.foldl_cons,List.foldl_nil,Loc.copy] at eq
  exact eq

theorem ClearPage.bti {s f x : State} {drawn : __InstrEnc × BitVec 32}
    {pc : BitVec 64} {w : BitVec 32} (h : ClearPage (seeReset s) pc)
    (r : Ready s pc w) (reach : ReachExec (seeReset s) f x drawn w) (see : Int) :
    btiFault { x with regs := Register.SEE.set see x.regs } = false := by
  obtain ⟨_,_,_,B⟩ := r.start
  obtain ⟨m,rf,fetch,mid⟩ := reach
  obtain ⟨fr,rd,_,mr,mm,_,mc,_⟩ :=
    IsaWitness.Std.SveV1.fetchInstrOk IsaWitness.ModelIface.Arch.S3Fetch.Facts.singleAlt
      IsaWitness.Export.S4.s4_fetchInstr (reachFetchHyp B.H) rf fetch
  obtain ⟨y,run,_,_,_,_,_,restore⟩ :=
    IsaWitness.ModelIface.Step.S3ExecChain.Facts.userMid_step f .__A64 w rd
  rw [mid] at run
  cases run
  have ig := midGP _ _ restore
  rw [fr] at ig
  change Register.InGuardedPage.get x.regs = fetchGuarded m m.regs._PC at ig
  have pc' : m.regs._PC = pc := by rw [mr]; exact r.atPC
  have cp : ClearPage m pc := by
    intro c cfg
    rw [mc] at cfg
    have mem : memOf m = memOf (seeReset s) := by unfold memOf; rw [mm]
    rw [mem]
    exact h c cfg
  rw [pc',cp.guard] at ig
  change btiFault x = false
  unfold btiFault
  rw [ig]
  rfl
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
