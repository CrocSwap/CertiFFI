/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunKitStoreVecFacts
public import IsaWitness.Release.Export.KitStoreVec
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.PlanLocality
public import CertiFFI.Card.Bridge.Sail.AbstractRealRat
public import CertiFFI.Card.Rules.Release.Export.WriteReadyNormalAF
public import CertiFFI.Card.Rules.Release.Export.WriteReadyViewAF
public import IsaWitness.ModelIface.Step.Export.UserFetchPayload
public import IsaWitness.Release.Export.DrawsPure
public import IsaWitness.Release.Export.SvebLeafFlags
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
public import IsaWitness.Release.Export.MemWriteCallOk
public import CertiFFI.Card.Rules.Release.Export.MemReadCallOk
public import IsaWitness.Release.Export.KitStoreUMem
public import IsaWitness.Release.Export.KitLoadUFacts
public import IsaWitness.Release.Export.KitLdpPostFacts
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
public import IsaWitness.Release.Export.SveV1ClosedFacts
public import IsaWitness.Release.Export.KitBranchFrame
public import IsaWitness.Release.Export.WriteEntry

/-!
# `KitStoreVec`: Card-level helpers for SIMD&FP single and pair stores (D2675 B4)

Wraps `IsaWitness` internal store/footprint/SIMD lemmas (`memSet2_plan_plain`, `PlanProof.storeFold_at`,
`PlanProof.storeFold_away`, `writeAt?`, `mapM_some_getD`, `speSIMDFPTail`, `SimdReg.readV`, `Stur.program`)
behind clean Card-boundary theorems so `CertiFFI.Programs.*` store-path modules stay C-card clean.
-/

open IsaWitness.Release.Export.KitStoreVec (Ok15Agree)
open IsaWitness.Release.Export.CycleKeepsUser (answers_unique census_of_agree keepLocs kmc_of_agree midLocs nonSecure_of_agree secEnc_of_agree)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (avoidLocs)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.KitMem (InFoot WriteNoAlias)
open IsaWitness.Release.Export.KitStoreVec (CleanW)
open IsaWitness.Release.Export.SvebM1b (run_bump run_choose run_peek run_skip run_test)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitStoreVec
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.ModelIface.ModelFacts
open IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Release.Export.KitStore IsaWitness.Release.Export.KitMem IsaWitness.Release.Export.KitLdpPost
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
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
local instance : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts :=
  IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StoreLocal_Facts
local instance : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
  IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts

theorem vectorWriteReadyNormal
    {canon inv : InventoryWitnesses} {s sF s0 st : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32} {see : Int}
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF s0 drawn w)
    (hr : st.regs = Register.SEE.set see s0.regs) (hm : st.mem = s0.mem)
    {va : BitVec 64} {n : Nat} (hw : ∀ i < n, (el0Write? s (va + BitVec.ofNat 64 i)).isSome)
    (hn : ∀ i < n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf s (va + BitVec.ofNat 64 i))
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    {pair : Bool} (hpair : pair = true → n = 8 ∨ n = 16)
    (hlow : va.toNat + n ≤ 2 ^ 55) (tc : Bool) (D : AccessDescriptor) :
    IsaWitness.Std.Leak.WriteReady st va
      (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_STORE false tc D st.regs) n pair false := by
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  let U : State := { s0 with regs := Register.SEE.set see s0.regs }
  have hrU : st.regs = U.regs := hr
  have hmU : st.mem = U.mem := hm
  obtain ⟨bu, mu, eu, -, -⟩ := IsaWitness.Release.Export.SvebM1b.site_mem see H reach
  obtain ⟨-, cfg, alt, ha, hm0⟩ :=
    IsaWitness.Std.SveV1.fetchTaken hCL hS4 (IsaWitness.Release.Export.SvebM1b.reachFetchHyp H) reach
  have hfa : accessOf acc true = fetchAccess :=
    IsaWitness.ModelIface.Arch.S3Fetch.Facts.ifetchAcc_access H.hacc
  have halt : alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts := hfa ▸ ha
  have hc₀ : cfgAt s s.regs._PC = some c := by
    rcases H.tr with ⟨hIn, _, _⟩ | ⟨_, _, hIn, _⟩ <;> exact hIn.cfg
  have cU : ∀ q, cfgAt U q = cfgAt s q := fun q =>
    (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt s0 see q).trans (cfg q)
  have hwU : ∀ i < n, (el0Write? U (va + BitVec.ofNat 64 i)).isSome := fun i hi =>
    IsaWitness.Release.Export.WriteReadyViewAF.el0Write?_of_afOnly_fetch hc₀ halt cU hm0 (hw i hi)
  have hnSt : ∀ i < n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf st
      (va + BitVec.ofNat 64 i) := fun i hi =>
    IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site
      hCL hS4 H reach hr hm (hn i hi)
  have cst : ∀ x, cfgAt st x = cfgAt U x := fun x =>
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only U st x hrU
  have mo : memOf st = memOf U := by unfold memOf; rw [hmU]
  have hnU : ∀ i < n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf U
      (va + BitVec.ofNat 64 i) := fun i hi c' hc' => by
    rw [← cst] at hc'
    have h := hnSt i hi c' hc'
    rwa [mo] at h
  have hNonSec : IsaWitness.Std.UserView.NonSecureCycle U.regs := eu.1.1.1.2
  have hTme : featureAt U.regs .FEAT_TME = false := eu.1.1.2.1.1.2.1
  have hss : IsaWitness.Std.Mem.security0 U.regs = SecurityState.SS_NonSecure := by
    have h1 := hNonSec.1
    have h2 := hNonSec.2.1
    have h3 := hNonSec.2.2
    unfold IsaWitness.Std.Mem.security0
    rw [h1, h2, h3]
    rfl
  have htme : IsaWitness.Std.Mem.tmeFlag U.regs = false := by simp [IsaWitness.Std.Mem.tmeFlag, hTme]
  have A : ArchExport.Mem.Store.DataStoreAcc
      (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_STORE false tc D U.regs) :=
    ⟨Or.inr rfl, rfl, rfl, rfl, rfl, rfl⟩
  have S : IsaWitness.Release.Export.ReadReadyView.AccScope
      (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_STORE false tc D U.regs) :=
    ⟨eu.1.1.1.1.user.el0, hss, Or.inr rfl, htme, rfl, rfl, rfl, rfl, rfl⟩
  have M : IsaWitness.Release.Export.ReadReadyView.MachineScope U
      (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_STORE false tc D U.regs) := by
    obtain ⟨c1, sc⟩ := IsaWitness.Std.Cycle.Proof.S3V2Surge.inScope_of_execInvW' bu eu va _
      S.el0 S.nonsecure S.kind S.plain
    refine ⟨?_, sc.execEL0, sc.aarch64, sc.aa64el0, sc.noA32, sc.curSS, sc.noSPE, sc.debugQuiet⟩
    intro x c' hc'
    obtain ⟨c2, sc2⟩ := IsaWitness.Std.Cycle.Proof.S3V2Surge.inScope_of_execInvW' bu eu x _
      S.el0 S.nonsecure S.kind S.plain
    rw [sc2.cfg] at hc'
    cases hc'
    exact sc2.s1on
  have R := WriteReadyView.writeReady_normal (pair := pair) (hi := false) bu mu A S M hwU hnU
    rfl size (fun h => ⟨hpair h, rfl⟩) hlow
  rw [hrU]
  exact IsaWitness.Release.Export.WriteReadyView.writeReady_congr hrU hmU R

theorem ok15_refl (r : Regs) : Ok15Agree r r := fun _ _ =>
  IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_refl

theorem ok15_btypeNext {r1 r2 : Regs} (h : Ok15Agree r1 r2) : r2.BTypeNext = r1.BTypeNext := by
  have := congrArg (fun r : Regs => r.BTypeNext) (h (.field .BTypeNext) (by decide) (.field .BTypeNext) (List.mem_singleton_self _))
  simpa [Loc.copy] using this.symm

private theorem memReadOkWrites15_disj_cfgLocs :
    ∀ l ∈ cfgLocs, ∀ x ∈ IsaWitness.Std.Mem.CallFootprintOk.memReadOkWrites15,
      x.overlaps l = false := fun l hl x hx =>
  IsaWitness.Release.Export.MemReadCallOk.memReadOkWrites15_avoids_cfgLocs x hx l hl

theorem ok15_cfgLocs {r1 r2 : Regs} (h : Ok15Agree r1 r2) : Agree cfgLocs r1 r2 :=
  fun l hl => h l (memReadOkWrites15_disj_cfgLocs l hl) l (List.mem_singleton_self l)

end CertiFFI.Card.Rules.Release.Export.KitStoreVec
end
