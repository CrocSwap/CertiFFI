/- SPDX-License-Identifier: Apache-2.0 -/
module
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
public import CertiFFI.Card.Rules.Release.Export.KitStoreUMem
public import CertiFFI.Card.Rules.Release.Export.KitLoadU
public import CertiFFI.Card.Rules.Release.Export.KitLdpPost
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Card.Rules.Release.Export.KitBranchFrame
public import CertiFFI.Card.Execution.Release.Export.WriteEntry

/-!
# `KitStoreVec`: Card-level helpers for SIMD&FP single and pair stores (D2675 B4)

Wraps `IsaWitness` internal store/footprint/SIMD lemmas (`memSet2_plan_plain`, `PlanProof.storeFold_at`,
`PlanProof.storeFold_away`, `writeAt?`, `mapM_some_getD`, `speSIMDFPTail`, `SimdReg.readV`, `Stur.program`)
behind clean Card-boundary theorems so `CertiFFI.Programs.*` store-path modules stay C-card clean.
-/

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
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.ModelIface.ModelFacts
open IsaWitness.Std.Cycle.InstrFrame
open KitStore KitMem KitLdpPost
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

theorem readV_eq_of_Z (rt : Fin 32) (bits : Nat) {r1 r2 : Regs} (h : r1._Z = r2._Z) :
    IsaWitness.Forms.Impl.SimdReg.readV rt bits r1 =
      IsaWitness.Forms.Impl.SimdReg.readV rt bits r2 :=
  congrArg (fun z => (Sail.BitVec.castWidth (Sail.BitVec.extractLsb z[rt] (bits - 1) 0) : BitVec bits)) h

theorem sturVec_shape (x : Forms.SimdFpImmediate.Stur.Fields)
    (sz : IsaWitness.Forms.Impl.LdstKit.VectorTransferSize)
    (hsz : Forms.SimdFpUnsigned.transferSize x.high x.size = some sz) :
    ∀ k ∈ Forms.SimdFpImmediate.Stur.data.cases,
      ∃ b : Bool, k.prog Rat x =
        IsaWitness.Std.BtiStep.decodePrefix Forms.SimdFpImmediate.Stur.form.seeIndex []
          (IsaWitness.Forms.Impl.EodCases.eodW b
            (IsaWitness.Forms.Impl.LdstKit.vectorImmediatePrefix
              IsaWitness.Forms.Impl.LdstKit.VectorImmediateMode.unscaled.first
              IsaWitness.Forms.Impl.LdstKit.VectorImmediateMode.unscaled.second .MemOp_STORE x.rn
              (x.rn.toNat != 31)
              (fun acc base => IsaWitness.Forms.Impl.LdstKit.storeVectorThen sz
                (Forms.SimdFpImmediate.target x.rt) (base + sign_extend x.imm 64) acc
                IsaWitness.Forms.Impl.LdstKit.speSIMDFPTail))) := by
  intro k hk
  have hprog : Forms.SimdFpImmediate.Stur.program x =
      IsaWitness.Forms.Impl.LdstKit.vectorImmediatePrefix
        IsaWitness.Forms.Impl.LdstKit.VectorImmediateMode.unscaled.first
        IsaWitness.Forms.Impl.LdstKit.VectorImmediateMode.unscaled.second .MemOp_STORE x.rn
        (x.rn.toNat != 31)
        (fun acc base => IsaWitness.Forms.Impl.LdstKit.storeVectorThen sz
          (Forms.SimdFpImmediate.target x.rt) (base + sign_extend x.imm 64) acc
          IsaWitness.Forms.Impl.LdstKit.speSIMDFPTail) := by
    unfold Forms.SimdFpImmediate.Stur.program Forms.SimdFpImmediate.immediateProg
    rw [hsz]
    rfl
  rcases List.mem_cons.mp hk with rfl | h
  · exact ⟨false, congrArg (IsaWitness.Std.BtiStep.decodePrefix _ [])
      (congrArg (IsaWitness.Forms.Impl.EodCases.eodW false) hprog)⟩
  · rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, congrArg (IsaWitness.Std.BtiStep.decodePrefix _ [])
        (congrArg (IsaWitness.Forms.Impl.EodCases.eodW true) hprog)⟩
    · cases h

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
    WriteReadyViewAF.el0Write?_of_afOnly_fetch hc₀ halt cU hm0 (hw i hi)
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
  exact WriteReadyView.writeReady_congr hrU hmU R

/-- Register frame agreement outside the 19-location OK-path write footprint `memReadOkWrites15`. -/
def Ok15Agree (r1 r2 : Regs) : Prop :=
  ∀ l : Loc, (∀ x ∈ IsaWitness.Std.Mem.CallFootprintOk.memReadOkWrites15, x.overlaps l = false) →
    Agree [l] r1 r2

theorem ok15_refl (r : Regs) : Ok15Agree r r := fun _ _ =>
  IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_refl

theorem ok15_trans {r1 r2 r3 : Regs} (h1 : Ok15Agree r1 r2) (h2 : Ok15Agree r2 r3) :
    Ok15Agree r1 r3 := fun l hl =>
  IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans (h1 l hl) (h2 l hl)

theorem ok15_userKeptV1 {r1 r2 : Regs} (h : Ok15Agree r1 r2) (hpst : r2.PSTATE = r1.PSTATE) :
    UserKeptV1 r1 r2 := by
  have h1 : ∀ l : Loc,
      (∀ x ∈ IsaWitness.Std.Mem.CallFootprintOk.memReadOkWrites15, x.overlaps l = false) →
      Loc.copy l r1 r2 = r2 := fun l hl => h l hl l (List.mem_singleton_self l)
  have hsp : r2.SP_EL0 = r1.SP_EL0 := by
    have := congrArg (fun r : Regs => r.SP_EL0) (h1 (.field .SP_EL0) (by decide))
    simpa [Loc.copy] using this.symm
  have hzv : ∀ i : Fin 32, (r2._Z[i]).extractLsb' 0 128 = (r1._Z[i]).extractLsb' 0 128 := by
    intro i
    have hi : ∀ x ∈ IsaWitness.Std.Mem.CallFootprintOk.memReadOkWrites15,
        x.overlaps (.z i) = false := by
      intro x hx
      simp only [IsaWitness.Std.Mem.CallFootprintOk.memReadOkWrites15, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hzi : r2._Z[i] = r1._Z[i] := by
      have := congrArg (fun r : Regs => r._Z[i]) (h1 (.z i) hi)
      simpa [Loc.copy] using this.symm
    exact congrArg (fun v => v.extractLsb' 0 128) hzi
  have hFPCR : r2.FPCR = r1.FPCR := by
    have := congrArg (fun r : Regs => r.FPCR) (h1 (.field .FPCR) (by decide))
    simpa [Loc.copy] using this.symm
  have hT0 : r2.bank_BitVec_64 .TPIDR_EL0 = r1.bank_BitVec_64 .TPIDR_EL0 := by
    have := congrArg (fun r : Regs => r.bank_BitVec_64 .TPIDR_EL0) (h1 (.bBitVec_64 .TPIDR_EL0) (by decide))
    simpa [Loc.copy] using this.symm
  have hTR : r2.bank_BitVec_64 .TPIDRRO_EL0 = r1.bank_BitVec_64 .TPIDRRO_EL0 := by
    have := congrArg (fun r : Regs => r.bank_BitVec_64 .TPIDRRO_EL0) (h1 (.bBitVec_64 .TPIDRRO_EL0) (by decide))
    simpa [Loc.copy] using this.symm
  exact ⟨⟨hsp, by rw [hpst], by rw [hpst], by rw [hpst], by rw [hpst], by rw [hpst], hzv⟩,
    ⟨hFPCR, by rw [hpst], by rw [hpst], hT0, hTR⟩⟩

theorem ok15_gpr {r1 r2 : Regs} (h : Ok15Agree r1 r2) : r2.gpr = r1.gpr := by
  apply Vector.ext; intro i hi
  have hdisj : ∀ x ∈ IsaWitness.Std.Mem.CallFootprintOk.memReadOkWrites15,
      x.overlaps (.gpr ⟨i, hi⟩) = false := by
    intro x hx
    simp only [IsaWitness.Std.Mem.CallFootprintOk.memReadOkWrites15, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have := congrArg (fun r : Regs => r.gpr[i]'hi) (h (.gpr ⟨i, hi⟩) hdisj (.gpr ⟨i, hi⟩) (List.mem_singleton_self _))
  simpa [Loc.copy] using this.symm

theorem ok15_pc {r1 r2 : Regs} (h : Ok15Agree r1 r2) : r2._PC = r1._PC := by
  have := congrArg (fun r : Regs => r._PC) (h (.field .«_PC») (by decide) (.field .«_PC») (List.mem_singleton_self _))
  simpa [Loc.copy] using this.symm

theorem ok15_btypeNext {r1 r2 : Regs} (h : Ok15Agree r1 r2) : r2.BTypeNext = r1.BTypeNext := by
  have := congrArg (fun r : Regs => r.BTypeNext) (h (.field .BTypeNext) (by decide) (.field .BTypeNext) (List.mem_singleton_self _))
  simpa [Loc.copy] using this.symm

theorem ok15_branchTaken {r1 r2 : Regs} (h : Ok15Agree r1 r2) :
    r2.Branchtypetaken = r1.Branchtypetaken := by
  have := congrArg (fun r : Regs => r.Branchtypetaken)
    (h (.field .Branchtypetaken) (by decide) (.field .Branchtypetaken) (List.mem_singleton_self _))
  simpa [Loc.copy] using this.symm

theorem ok15_branchTakenBit {r1 r2 : Regs} (h : Ok15Agree r1 r2) :
    Register.__BranchTaken.get r2 = Register.__BranchTaken.get r1 := by
  have := congrArg (fun r : Regs => r.«__BranchTaken»)
    (h (.field .«__BranchTaken») (by decide) (.field .«__BranchTaken») (List.mem_singleton_self _))
  simpa [Loc.copy, Register.__BranchTaken] using this.symm

theorem ok15_speInFlight {r1 r2 : Regs} (h : Ok15Agree r1 r2) :
    Register.SPESampleInFlight.get r2 = Register.SPESampleInFlight.get r1 := by
  have := congrArg (fun r : Regs => r.bank_Bool .SPESampleInFlight)
    (h (.bBool .SPESampleInFlight) (by decide) (.bBool .SPESampleInFlight) (List.mem_singleton_self _))
  simpa [Loc.copy, Register.SPESampleInFlight, Regs.ref_Bool] using this.symm

theorem ok15_debugCounts {r1 r2 : Regs} (h : Ok15Agree r1 r2) :
    r2.bank_Int .NUM_BREAKPOINTS = r1.bank_Int .NUM_BREAKPOINTS ∧
      r2.bank_Int .NUM_WATCHPOINTS = r1.bank_Int .NUM_WATCHPOINTS ∧
      r2.bank_Int .«__num_ctx_breakpoints» = r1.bank_Int .«__num_ctx_breakpoints» := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (fun r : Regs => r.bank_Int .NUM_BREAKPOINTS)
      (h (.bInt .NUM_BREAKPOINTS) (by decide) (.bInt .NUM_BREAKPOINTS) (List.mem_singleton_self _))
    simpa [Loc.copy] using this.symm
  · have := congrArg (fun r : Regs => r.bank_Int .NUM_WATCHPOINTS)
      (h (.bInt .NUM_WATCHPOINTS) (by decide) (.bInt .NUM_WATCHPOINTS) (List.mem_singleton_self _))
    simpa [Loc.copy] using this.symm
  · have := congrArg (fun r : Regs => r.bank_Int .«__num_ctx_breakpoints»)
      (h (.bInt .«__num_ctx_breakpoints») (by decide) (.bInt .«__num_ctx_breakpoints») (List.mem_singleton_self _))
    simpa [Loc.copy] using this.symm

/-- Postcondition of a plain `Mem.Call.write` (GPR or ASIMD, any alignment, any `n ∈ {1,2,4,8,16}`):
OK-path register frame (`Ok15Agree`), unchanged translation config, and exact byte replay/frame. -/
def VecWriteCallPost (s : State) (va : BitVec 64) (n : Nat) (w : BitVec (n * 8)) (t : State) :
    Prop :=
  Ok15Agree s.regs t.regs ∧
  t.regs.PSTATE = s.regs.PSTATE ∧
  (∀ x, cfgAt t x = cfgAt s x) ∧
  (IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s → WriteNoAlias s va n →
    (∀ x : BitVec 64, x.getLsbD 55 = false → ¬ InFoot va n x →
      el0ReadByte? t x = el0ReadByte? s x) ∧
    (∀ j < n, el0ReadByte? t (va + BitVec.ofNat 64 j) = some (w.extractLsb' (8 * j) 8)))

/-- **General plain `Mem.Call.write` postcondition** via `memSet2_plan_plain` +
`memWritePO_ok15_agree`: works for GPR or ASIMD, any `n ∈ {1,2,4,8,16}`, any alignment (including
8-byte aligned 16-byte ASIMD stores), requiring only distinct footprint PAs (`huniq`). -/
theorem vecWriteCall_post {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    (hW : IsaWitness.Std.Leak.WriteReady s va acc n false false)
    (hplain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (hbp : s.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hwp : s.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hcb : s.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (huniq : ∀ i < n, ∀ k < n, ∀ pa,
      el0ReadPA? s (va + BitVec.ofNat 64 i) = some pa →
      el0ReadPA? s (va + BitVec.ofNat 64 k) = some pa → i = k)
    (w : BitVec (n * 8)) :
    ∃ t, (Mem.Call.write va n acc w).run s = .ok () t ∧ VecWriteCallPost s va n w t := by
  obtain ⟨C, plan, I, A, M, size, -, scope, planEq, planOk, little, -, -, hlow⟩ := hW
  -- Specify the cast in the elimination motive so it depends only on the public interface.
  have post : ∃ t, Mem_set__2 va n acc false false w s = .ok () t ∧
      (∀ l : { l : Loc // ∀ x ∈ IsaWitness.Std.Mem.CallFootprintFrames.memCallWrites,
          x.overlaps l = false },
        IsaWitness.Std.Mem.CallFootprintFrames.memOutside t l =
          IsaWitness.Std.Mem.CallFootprintFrames.memOutside s l) ∧
      t.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt t x = cfgAt s x) ∧
      t.mem = plan.zipIdx.foldl (fun m (p, i) =>
        (applyUpdate C.ee m p.2).insert p.1
          ((w.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8)) s.mem ∧
      t.choiceState = s.choiceState ∧ t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput :=
    IsaWitness.Std.Mem.Store.memSet2_plan_plain s va acc n false false w C plan I
      (IsaWitness.Std.Mem.Store.storeAcc_of_data ⟨A.data, A.write, A.read, A.plain⟩ hplain) M
      size (fun h => Bool.noConfusion h) scope planEq planOk little
  obtain ⟨t, hok, -, hpst, hcfgT, hmem, -⟩ := post
  have hrun : (Mem.Call.write va n acc w).run s = .ok () t := by
    simpa only [Mem.Call.run, Mem_set, Sail.BitVec.castWidth_eq] using hok
  have hok15 : Ok15Agree s.regs t.regs := fun l hl =>
    IsaWitness.Std.Mem.CallFootprintOk.memWritePO_ok15_agree va n acc false false w s t ()
      hbp hwp hcb hok l hl
  refine ⟨t, hrun, hok15, hpst, hcfgT, fun hsep hna => ?_⟩
  obtain ⟨hA1, hA2, hA3⟩ := hna
  have hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some C := fun i hi => (scope i hi).cfg
  have len := IsaWitness.Std.Leak.PlanProof.write_length planEq
  have entry (p) (hp : p ∈ plan) : ∃ j < n, p = plan[j]! := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    exact ⟨j, by omega, by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl⟩
  have view (j : Nat) (hj : j < n) :=
    CertiFFI.Card.Execution.Std.Leak.TypedMem.Recovered.entryView planEq hcfg hj
  have away : ∀ p ∈ plan, ∀ (y : BitVec 64) (c' : Cfg) (ac : Access), cfgAt s y = some c' →
      ∀ d ∈ (translate c' (memOf s) ac y).reads, ∀ i < 8, p.1 ≠ d + i := by
    intro p hp y c' ac hc d hd i hi he
    obtain ⟨j, hj, rfl⟩ := entry p hp
    exact hA2 j hj _ (view j hj).1 y c' ac hc d hd ⟨by omega, by omega⟩
  have uniq : ∀ i < plan.length, ∀ k < plan.length, plan[i]!.1 = plan[k]!.1 → i = k := by
    intro i hi k hk heq
    have h1 := (view i (by omega)).1
    have h2 := (view k (by omega)).1
    rw [heq] at h1
    exact huniq i (by omega) k (by omega) plan[k]!.1 h1 h2
  let values : Nat → BitVec 8 := fun i => (w.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8
  have hvalU : IsaWitness.Std.Mem.Store.ValidUpdates (memOf s) C (plan.filterMap Prod.snd) :=
    IsaWitness.Std.Mem.Store.writePlan_validUpdates planEq hcfg
  have hokEq : ∀ (y : BitVec 64) (ac : Access), cfgAt s y = some C →
      (translate C (memOf t) ac y).reads = (translate C (memOf s) ac y).reads ∧
      (okResult (translate C (memOf t) ac y)).map Prod.fst =
        (okResult (translate C (memOf s) ac y)).map Prod.fst := by
    intro y ac hc
    have htau := IsaWitness.Std.Mem.Store.translate_after_updates C (memOf s)
      (plan.filterMap Prod.snd) hvalU ac y
    have hloc : translate C (memOf t) ac y =
        translate C (IsaWitness.Std.Mem.Store.applyUs C.ee (memOf s) (plan.filterMap Prod.snd)) ac y := by
      apply IsaWitness.Std.Translate.readSetLocal
      intro a ha i hi
      rw [htau.1] at ha
      have e := IsaWitness.Std.Mem.Store.storeFold_outside_data C.ee values plan (a + i) s.mem
        (fun p hp he => away p hp y C ac hc a ha i hi he)
      have hmf := IsaWitness.Std.Mem.Store.memOf_fold C.ee (plan.filterMap Prod.snd) s.mem
      have hmf_at := congrFun hmf (a + i)
      unfold memOf
      rw [← hmf_at, hmem]
      simp only [Std.ExtHashMap.getD_eq_getD_getElem?]
      simp only [Std.ExtHashMap.get?_eq_getElem?] at e
      exact congrArg (fun o => o.getD 0) e.symm
    rw [hloc]
    exact htau
  have hvalEq : ∀ j < n, values j = w.extractLsb' (8 * j) 8 := by
    intro j _
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [values, BitVec.getLsbD_cast, hk]
  have hrb_eq : ∀ (y : BitVec 64), cfgAt s y = some C →
      el0ReadByte? t y = (el0ReadPA? s y).bind (fun pa => if isMMIO pa then none else t.mem.get? pa) := by
    intro y hy
    obtain ⟨hreads, hok⟩ := hokEq y { fetch := false, read := true, write := false, aligned := true } hy
    unfold el0ReadByte? el0ReadPA?
    rw [hcfgT y, hy]
    simp only [bind, Option.bind]
    generalize htR : okResult (translate C (memOf t)
        { fetch := false, read := true, write := false, aligned := true } y) = ot at hok ⊢
    generalize hsR : okResult (translate C (memOf s)
        { fetch := false, read := true, write := false, aligned := true } y) = os at hok ⊢
    cases ot with
    | none =>
      cases os with
      | none => rfl
      | some _ => cases hok
    | some rt =>
      obtain ⟨pa1, u1⟩ := rt
      cases os with
      | none => cases hok
      | some rs =>
        obtain ⟨pa2, _⟩ := rs
        simp only [Option.map_some] at hok
        injection hok with hpaEq
        subst hpaEq
        simp only [pure, need]
        by_cases hmm : isMMIO pa1 = true
        · simp [hmm]
        · simp only [hmm, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
          have hpaS : el0ReadPA? s y = some pa1 := by
            unfold el0ReadPA?; rw [hy]; simp only [bind, Option.bind, hsR, pure]
          have hout : UserView.OutsideLeafWrite u1 pa1 := by
            cases u1 with
            | none => intro _ h; cases h
            | some U =>
              intro U' hU' k hk; injection hU' with hU'; subst hU'
              have hmemR := IsaWitness.Std.Mem.Store.readUpdate_in_reads C (memOf t) _ y htR
              rw [hreads] at hmemR
              exact (hsep y y C pa1 hy hpaS U.addr hmemR k hk).symm
          have hk := IsaWitness.Std.Mem.Store.applyUpdate_get?_keep C.ee t.mem u1 pa1 hout
          simpa only [Std.ExtHashMap.get?_eq_getElem?] using hk
  have hrb_s : ∀ (y : BitVec 64), cfgAt s y = some C →
      el0ReadByte? s y = (el0ReadPA? s y).bind (fun pa => if isMMIO pa then none else s.mem.get? pa) := by
    intro y hy
    unfold el0ReadByte? el0ReadPA?
    rw [hy]
    simp only [bind, Option.bind]
    generalize hsR : okResult (translate C (memOf s)
        { fetch := false, read := true, write := false, aligned := true } y) = os
    cases os with
    | none => rfl
    | some rs =>
      obtain ⟨pa, u⟩ := rs
      simp only [pure, need]
      by_cases hmm : isMMIO pa = true
      · simp [hmm]
      · simp only [hmm, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
        have hpaS : el0ReadPA? s y = some pa := by
          unfold el0ReadPA?; rw [hy]; simp only [bind, Option.bind, hsR, pure]
        have hout : UserView.OutsideLeafWrite u pa := by
          cases u with
          | none => intro _ h; cases h
          | some U =>
            intro U' hU' k hk; injection hU' with hU'; subst hU'
            exact hsep y y C pa hy hpaS U.addr
              (IsaWitness.Std.Mem.Store.readUpdate_in_reads C (memOf s) _ y hsR) k hk |>.symm
        have hk := IsaWitness.Std.Mem.Store.applyUpdate_get?_keep C.ee s.mem u pa hout
        simpa only [Std.ExtHashMap.get?_eq_getElem?] using hk
  obtain ⟨hmmio, -, -⟩ := planOk
  refine ⟨fun x hx hnot => ?_, fun j hj => ?_⟩
  · have hxC : cfgAt s x = some C := by
      rw [UserView.cfgAt_sameVARange s x va (by rw [hx, hlow])]
      exact I.cfg
    rw [hrb_eq x hxC, hrb_s x hxC]
    generalize hpa : el0ReadPA? s x = opa; cases opa with
    | none => rfl
    | some pa =>
      simp only [Option.bind_some]
      by_cases hmm : isMMIO pa = true
      · simp [hmm]
      · simp only [hmm, Bool.false_eq_true, ↓reduceIte]
        have hmemEq : t.mem[pa]? = s.mem[pa]? := by
          rw [hmem]
          apply IsaWitness.Std.Leak.PlanProof.storeFold_away C.ee values pa plan 0 s.mem
          · intro p hp he
            obtain ⟨j, hj, rfl⟩ := entry p hp
            exact hnot (hA1 x hx j hj pa (by rw [← he]; exact (view j hj).1) hpa)
          · intro p hp u hpu k hk
            obtain ⟨j, hj, rfl⟩ := entry p hp
            exact hA3 x pa hx hpa j hj C _ (hcfg j hj) u.addr ((view j hj).2.2 u hpu) k hk
        simp only [Std.ExtHashMap.get?_eq_getElem?, hmemEq]
  · rw [hrb_eq (va + BitVec.ofNat 64 j) (hcfg j hj), (view j hj).1]
    simp only [Option.bind_some]
    have hmm : isMMIO plan[j]!.1 = false :=
      hmmio plan[j]! (by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact List.getElem_mem (by omega))
    have hmemAt : t.mem[plan[j]!.1]? = some (values j) := by
      rw [hmem]
      have h1 := IsaWitness.Std.Leak.PlanProof.storeFold_at C.ee values plan 0 s.mem plan[j]!.1 j
        (by omega) rfl
        (fun k hk hne he => hne (uniq j (by omega) k hk he.symm).symm)
        (fun p hp u hpu k hk he => by
          obtain ⟨i, hi, rfl⟩ := entry p hp
          exact hA2 j hj plan[j]!.1 (view j hj).1 (va + BitVec.ofNat 64 i) C _ (hcfg i hi) u.addr
            ((view i hi).2.2 u hpu) ⟨by omega, by omega⟩)
      simpa only [Nat.zero_add] using h1
    simp only [hmm, Bool.false_eq_true, ↓reduceIte, Std.ExtHashMap.get?_eq_getElem?, hmemAt, hvalEq j hj]

/-- Guard for a single SIMD&FP store (`STUR_fpsimd`, `STR_imm_fpsimd`): same as `WriteGuard`
except `al` is relaxed to `normal` + `uniq` (so 8-byte aligned 16-byte `STUR Q` is covered). -/

theorem storeVectorRun (b1 b2 : Nat) (sz : IsaWitness.Forms.Impl.LdstKit.VectorTransferSize)
    (rn : BitVec 5) (rt : Fin 32) (off : BitVec 64) (s : State)
    (hpref : ∀ p, ∃ s0, (IsaWitness.Forms.Impl.SimdAccess.checkFpen p).run s = p.run s0 ∧ s0.regs = s.regs ∧ s0.mem = s.mem)
    (hsp : rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (idle : Register.SPESampleInFlight.get s.regs = false)
    (P : State → State → Prop)
    (write : ∀ (st : State) (D : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ t, (Call.mem (Mem.Call.write (baseVal rn st.regs + off) sz.bytes
        (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_STORE false (rn.toNat != 31) D st.regs)
        (IsaWitness.Forms.Impl.SimdReg.readV rt sz.bits st.regs))).run st = .ok () t ∧
        Ok15Agree st.regs t.regs ∧ t.regs.PSTATE = st.regs.PSTATE ∧ P st t) :
    ∃ st u b, st.regs = s.regs ∧ st.mem = s.mem ∧ P st u ∧
      (IsaWitness.Forms.Impl.LdstKit.vectorImmediatePrefix b1 b2 .MemOp_STORE rn (rn.toNat != 31)
        fun acc base => IsaWitness.Forms.Impl.LdstKit.storeVectorThen sz rt (base + off) acc
          IsaWitness.Forms.Impl.LdstKit.speSIMDFPTail).run s = .ok () b ∧
      b.mem = u.mem ∧ Ok15Agree s.regs b.regs ∧ b.regs.PSTATE = s.regs.PSTATE := by
  unfold IsaWitness.Forms.Impl.LdstKit.vectorImmediatePrefix
    IsaWitness.Forms.Impl.LdstKit.vectorMemoryBaseProg
  generalize hx : Prog.bump b1 _ = p
  obtain ⟨s0, h0, e0, m0⟩ := hpref p
  rw [h0, ← hx]
  obtain ⟨s1, h1, e1, m1⟩ := run_bump b1 s0
  obtain ⟨s2, h2, e2, m2⟩ := run_bump b2 s1
  obtain ⟨D, s3, h3, e3, m3⟩ :=
    run_choose 769 _ IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor s2
  obtain ⟨s4, h4, e4, m4⟩ := run_skip IsaWitness.Forms.Impl.Mem.accVectorSites s3
  have r4 : s4.regs = s.regs := e4.trans (e3.trans (e2.trans (e1.trans e0)))
  have mm4 : s4.mem = s.mem := m4.trans (m3.trans (m2.trans (m1.trans m0)))
  obtain ⟨s5, h5, e5, m5⟩ := IsaWitness.Release.Export.KitLdpPost.run_baseProg rn s4 (fun h => by rw [r4]; exact hsp h)
  have r5 : s5.regs = s.regs := e5.trans r4
  have mm5 : s5.mem = s.mem := m5.trans mm4
  obtain ⟨u, hu, hok15, hpst, hP⟩ := write s5 D r5 mm5
  have hi : Register.SPESampleInFlight.get u.regs = false := by
    rw [ok15_speInFlight hok15, r5]; exact idle
  refine ⟨s5, u, u, r5, mm5, hP, ?_, rfl, r5 ▸ hok15, hpst.trans (congrArg Regs.PSTATE r5)⟩
  rw [h1, h2]
  unfold IsaWitness.Forms.Impl.Mem.accASIMDProg
  rw [h3, h4, run_peek, h5]
  unfold IsaWitness.Forms.Impl.LdstKit.storeVectorThen
  rw [run_peek]
  have hcall : (Call.mem (Mem.Call.write (baseVal rn s4.regs + off) sz.bytes
      (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_STORE false (rn.toNat != 31) D s4.regs)
      (IsaWitness.Forms.Impl.SimdReg.readV rt sz.bits s5.regs))).run s5 = .ok () u := by
    rw [← e5]; exact hu
  rw [run_call _ _ _ () u hcall]
  unfold IsaWitness.Forms.Impl.LdstKit.speSIMDFPTail
  rw [run_test, hi]
  rfl

private theorem memReadOkWrites15_disj_cfgLocs :
    ∀ l ∈ cfgLocs, ∀ x ∈ IsaWitness.Std.Mem.CallFootprintOk.memReadOkWrites15,
      x.overlaps l = false := fun l hl x hx =>
  CertiFFI.Card.Rules.Release.Export.MemReadCallOk.memReadOkWrites15_avoids_cfgLocs x hx l hl

private theorem memReadOkWrites15_disj_keepLocs :
    ∀ l ∈ keepLocs, ∀ x ∈ IsaWitness.Std.Mem.CallFootprintOk.memReadOkWrites15,
      x.overlaps l = false := fun l hl x hx =>
  CertiFFI.Card.Rules.Release.Export.MemReadCallOk.memReadOkWrites15_avoids_avoidLocs x hx l
    ((by decide +kernel : ∀ l ∈ keepLocs, l ∈ avoidLocs) l hl)

private theorem memReadOkWrites15_disj_midLocs :
    ∀ l ∈ midLocs, ∀ x ∈ IsaWitness.Std.Mem.CallFootprintOk.memReadOkWrites15,
      x.overlaps l = false := fun l hl x hx =>
  CertiFFI.Card.Rules.Release.Export.MemReadCallOk.memReadOkWrites15_avoids_avoidLocs x hx l
    (List.mem_append_left _ (List.mem_append_right _ hl))

private theorem memReadOkWrites15_disj_rebuildLocs :
    ∀ l ∈ rebuildLocs, ∀ x ∈ IsaWitness.Std.Mem.CallFootprintOk.memReadOkWrites15,
      x.overlaps l = false := by
  intro l hl x hx
  simp only [rebuildLocs, rLocs, List.mem_append] at hl
  rcases hl with ((hl | hl) | hl) | hl
  · exact CertiFFI.Card.Rules.Release.Export.MemReadCallOk.memReadOkWrites15_avoids_cfgLocs x hx l hl
  · exact memReadOkWrites15_disj_midLocs l hl x hx
  · rw [List.mem_singleton.mp hl]
    have hEl : ∀ w ∈ IsaWitness.Std.Mem.CallFootprintOk.memReadOkWrites15,
        w.overlaps (.pstate .EL) = false := by decide
    exact hEl x hx
  · exact CertiFFI.Card.Rules.Release.Export.MemReadCallOk.memReadOkWrites15_avoids_rebuildExtra x hx l hl

theorem ok15_rebuildLocs {r1 r2 : Regs} (h : Ok15Agree r1 r2) : Agree rebuildLocs r1 r2 :=
  fun l hl => h l (memReadOkWrites15_disj_rebuildLocs l hl) l (List.mem_singleton_self l)

theorem ok15_cfgLocs {r1 r2 : Regs} (h : Ok15Agree r1 r2) : Agree cfgLocs r1 r2 :=
  fun l hl => h l (memReadOkWrites15_disj_cfgLocs l hl) l (List.mem_singleton_self l)

theorem ok15_keepLocs {r1 r2 : Regs} (h : Ok15Agree r1 r2) : Agree keepLocs r1 r2 :=
  fun l hl => h l (memReadOkWrites15_disj_keepLocs l hl) l (List.mem_singleton_self l)

theorem ok15_midLocs {r1 r2 : Regs} (h : Ok15Agree r1 r2) : Agree midLocs r1 r2 :=
  fun l hl => h l (memReadOkWrites15_disj_midLocs l hl) l (List.mem_singleton_self l)

private theorem s1Enabled_asimd_eq_gpr {r : Regime} (hv1 : Translate.isV1Regime r = true)
    (u : State) :
    Translate.runVal (AArch64_S1Enabled r .AccessType_ASIMD) u =
      Translate.runVal (AArch64_S1Enabled r .AccessType_GPR) u := by
  cases r <;> simp only [Translate.isV1Regime] at hv1
  all_goals try cases hv1
  all_goals rfl

private theorem storeFold_mem_isSome {ee : Bool} {values : Nat → BitVec 8}
    {plan : List (Nat × Option LeafUpdate)}
    (hclean : ∀ p ∈ plan, p.2 = none) (m : Std.ExtHashMap Nat (BitVec 8)) (a : Nat)
    (hs : (m.get? a).isSome) :
    ((plan.zipIdx.foldl (fun m (p, i) =>
      let m := applyUpdate ee m p.2
      m.insert p.1 (values i)) m).get? a).isSome := by
  suffices aux : ∀ (xs : List (Nat × Option LeafUpdate)) (k : Nat) (m0 : Std.ExtHashMap Nat (BitVec 8)),
      (∀ p ∈ xs, p.2 = none) → (m0.get? a).isSome →
      (((xs.zipIdx k).foldl (fun m (p, i) =>
        let m := applyUpdate ee m p.2
        m.insert p.1 (values i)) m0).get? a).isSome from aux plan 0 m hclean hs
  intro xs
  induction xs with
  | nil => intro k m0 _ h; exact h
  | cons hd tl ih =>
    intro k m0 hc h0
    simp only [List.zipIdx_cons, List.foldl_cons]
    apply ih (k + 1) _ (fun p hp => hc p (List.mem_cons_of_mem _ hp))
    have hnone : hd.2 = none := hc hd List.mem_cons_self
    rw [hnone]
    simp only [applyUpdate, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    split
    · rfl
    · simpa [Std.ExtHashMap.get?_eq_getElem?] using h0

/-- Clean single `Mem.Call.write` postcondition: in addition to `VecWriteCallPost`, every
translation walk and memory-backing predicate is preserved (when `CleanW s va n` and
`WriteNoAlias s va n`). -/
private theorem mapM_some_getD_local {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (bs : List β) (d : β), l.mapM f = some bs →
      ∀ (i : Nat) (hi : i < l.length), f l[i] = some (bs.getD i d)
  | [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: l, bs, d, h, i, hi => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hfa : f a with
    | none => rw [hfa] at h; cases h
    | some b =>
      rw [hfa] at h
      cases hfl : l.mapM f with
      | none => rw [hfl] at h; cases h
      | some tl =>
        rw [hfl] at h
        injection h with hbs; subst hbs
        cases i with
        | zero => simpa using hfa
        | succ i => exact mapM_some_getD_local f l tl d hfl i (Nat.lt_of_succ_lt_succ hi)

theorem vecWriteCall_post_clean {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    (hW : IsaWitness.Std.Leak.WriteReady s va acc n false false)
    (hplain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (hbp : s.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hwp : s.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hcb : s.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (huniq : ∀ i < n, ∀ k < n, ∀ pa,
      el0ReadPA? s (va + BitVec.ofNat 64 i) = some pa →
      el0ReadPA? s (va + BitVec.ofNat 64 k) = some pa → i = k)
    (hna : WriteNoAlias s va n)
    (hclean : CleanW s va n)
    (w : BitVec (n * 8)) :
    ∃ t, (Mem.Call.write va n acc w).run s = .ok () t ∧
      VecWriteCallPost s va n w t ∧
      (∀ (y : BitVec 64) (c' : Translate.Cfg) (ac : Access), cfgAt s y = some c' →
        translate c' (memOf t) ac y = translate c' (memOf s) ac y) ∧
      (∀ a, (s.mem.get? a).isSome → (t.mem.get? a).isSome) := by
  obtain ⟨t, hrun, hpost⟩ := vecWriteCall_post hW hplain hbp hwp hcb huniq w
  obtain ⟨C, plan, I, A, M, size, -, scope, planEq, planOk, little, -, -, hlow⟩ := hW
  have hmem' : t.mem = (plan.zipIdx).foldl (fun m (p, i) =>
      let m := applyUpdate C.ee m p.2
      m.insert p.1 ((w.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8)) s.mem :=
    IsaWitness.Std.Mem.Store.storePlanMem I A M size (fun h => Bool.noConfusion h) scope
      planEq planOk little (fun h => by rw [hplain] at h; cases h) (Or.inr (Or.inr ⟨rfl, rfl, hrun⟩))
  have hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some C := fun i hi => (scope i hi).cfg
  have len := IsaWitness.Std.Leak.PlanProof.write_length planEq
  have entry (p) (hp : p ∈ plan) : ∃ j < n, p = plan[j]! := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    exact ⟨j, by omega, by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl⟩
  have hplanClean : ∀ p ∈ plan, p.2 = none := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := entry p hp
    have hget := mapM_some_getD_local _ (List.range n) plan (0, none)
      planEq j (by simpa using hj)
    simp only [List.getElem_range] at hget
    have hc := hclean j hj
    have hget' : ArchExport.Mem.Store.writeAt? s (va + BitVec.ofNat 64 j)
        (IsaWitness.Std.Mem.Store.isAligned va n) = some (plan.getD j (0, none)) := hget
    cases hwj : ArchExport.Mem.Store.writeAt? s (va + BitVec.ofNat 64 j)
        (IsaWitness.Std.Mem.Store.isAligned va n) with
    | none => rw [hwj] at hget'; cases hget'
    | some q =>
      rw [hwj] at hget' hc
      injection hget' with hq
      have hq' : plan[j]! = q := by
        rw [List.getElem!_eq_getElem?_getD]
        have hdef : (default : Nat × Option LeafUpdate) = (0, none) := rfl
        rw [hdef, ← List.getD_eq_getElem?_getD]
        exact hq.symm
      rw [hq']; simpa using hc
  have hfilter : plan.filterMap Prod.snd = [] := by
    cases h : plan.filterMap Prod.snd with
    | nil => rfl
    | cons u us =>
      have hu : u ∈ plan.filterMap Prod.snd := h ▸ List.mem_cons_self
      obtain ⟨p, hp, hpu⟩ := List.mem_filterMap.mp hu
      rw [hplanClean p hp] at hpu; cases hpu
  have view (j : Nat) (hj : j < n) :=
    CertiFFI.Card.Execution.Std.Leak.TypedMem.Recovered.entryView planEq hcfg hj
  have away : ∀ p ∈ plan, ∀ (y : BitVec 64) (c' : Cfg) (ac : Access), cfgAt s y = some c' →
      ∀ d ∈ (translate c' (memOf s) ac y).reads, ∀ i < 8, p.1 ≠ d + i := by
    intro p hp y c' ac hc d hd i hi he
    obtain ⟨j, hj, rfl⟩ := entry p hp
    exact hna.2.1 j hj _ (view j hj).1 y c' ac hc d hd ⟨by omega, by omega⟩
  refine ⟨t, hrun, hpost, fun y c' ac hc => ?_, fun a ha => ?_⟩
  · apply IsaWitness.Std.Translate.readSetLocal
    intro a ha i hi
    have e := IsaWitness.Std.Mem.Store.storeFold_outside_data C.ee
      (fun i => (w.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8)
      plan (a + i) s.mem (fun p hp he => away p hp y c' ac hc a ha i hi he)
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, hmem']
    simp only [Std.ExtHashMap.get?_eq_getElem?] at e
    rw [e, hfilter]
    rfl
  · rw [hmem']
    exact storeFold_mem_isSome (ee := C.ee) (values := fun i => (w.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8) hplanClean s.mem a ha

/-- Transport `CycleExecReady` across `Ok15Agree` + `PSTATE` equality (using `ExecInvW` and
`CensusReady` at `st`). -/
theorem cycleExecReady_of_ok15 {st u1 : State}
    (hExec : ExecInvW [] st st) (hCen : CensusReady st.regs)
    (hok15 : Ok15Agree st.regs u1.regs) (hpst : u1.regs.PSTATE = st.regs.PSTATE) :
    CycleExecReady u1 := by
  have hS : Agree keepLocs st.regs u1.regs := ok15_keepLocs hok15
  have hM : Agree midLocs st.regs u1.regs := ok15_midLocs hok15
  have hED : u1.regs.bank_BitVec_32 ._EDSCR = st.regs.bank_BitVec_32 ._EDSCR := by
    have := congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR)
      (hok15 (.bBitVec_32 ._EDSCR) (by decide) (.bBitVec_32 ._EDSCR) (List.mem_singleton_self _))
    simpa [Loc.copy] using this.symm
  have hOff : Debug.Off st := hExec.1.1.1.1.off
  have hUser : Debug.UserCtx st := hExec.1.1.1.1.user
  have hCyc : CycleReady st.regs := hExec.1.1.1.1.cycle
  have hBtt : BttNotReset st.regs := hExec.1.1.1.1.btt
  have hNS : NonSecureCycle st.regs := hExec.1.1.1.2
  have hKMC : KernelMaintainedCfg st.regs := hExec.1.1.2.2.1
  have eF := featureAt_of_agree hS (by decide)
  have hNSt : NonSecureCycle u1.regs := nonSecure_of_agree hM hNS
  have hcensus : CensusReady u1.regs := census_of_agree hS hCen
  have hKMCt : KernelMaintainedCfg u1.regs :=
    kmc_of_agree hM hED.symm hKMC hcensus.encoding.mairEncodings
  have hNA : featureAt u1.regs .FEAT_AA32EL1 = false ∧ featureAt u1.regs .FEAT_AA32EL2 = false ∧
      featureAt u1.regs .FEAT_AA32EL3 = false :=
    ⟨(eF _).symm.trans hUser.noAArch32Above.1, (eF _).symm.trans hUser.noAArch32Above.2.1,
      (eF _).symm.trans hUser.noAArch32Above.2.2⟩
  have hUserT : Debug.UserCtx u1 :=
    ⟨hpst ▸ hUser.el0, hpst ▸ hUser.aarch64, hNA, secEnc_of_agree hM hUser.securityEncoding,
      (eF _).symm.trans hUser.aa64el0, hcensus.pmuCounters⟩
  have hOffT : Debug.Off u1 := by
    obtain ⟨wv, hw, hde, tda, st0⟩ := hOff.noHalt.edscr
    have ew := answers_unique hw (IsaWitness.Std.Debug.edscr_answers st)
    have eB : Exception.edscrB u1.regs = Exception.edscrB st.regs := by
      unfold Exception.edscrB
      simp only [Register._EDSCR, Register.MDCCSR_EL0, Regs.ref_BitVec_32, Regs.ref_BitVec_64,
        hED, ← agree_b64' hM .MDCCSR_EL0 (by decide)]
    have e0 := answers_unique hOff.noHalt.edeccr (IsaWitness.Std.Debug.edeccr_answers st)
    have eO := agree_b64' hM .OSECCR_EL1 (by decide)
    have hecc := IsaWitness.Std.Debug.edeccr_answers u1
    rw [show BitVec.slice (Register.OSECCR_EL1.get u1.regs) 0 32 = 0#32 by
      show BitVec.slice (u1.regs.bank_BitVec_64 .OSECCR_EL1) 0 32 = 0#32
      rw [← eO]; exact e0.symm] at hecc
    refine ⟨?_, ⟨⟨Exception.edscrB u1.regs, IsaWitness.Std.Debug.edscr_answers u1, ?_, ?_, ?_⟩,
      hecc, ?_⟩, IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs hUserT hNSt
      hKMCt, ?_, IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs hUserT hNSt
      hKMCt⟩
    · show _get_MDSCR_EL1_Type_SS (u1.regs.bank_BitVec_64 .MDSCR_EL1) = 0#1 ∧
        _get_MDSCR_EL1_Type_MDE (u1.regs.bank_BitVec_64 .MDSCR_EL1) = 0#1
      rw [← agree_b64' hM .MDSCR_EL1 (by decide)]; exact hOff.mdscr
    · rw [eB, ← ew]; exact hde
    · rw [eB, ← ew]; exact tda
    · rw [eB, ← ew]; exact st0
    · show _get_EDECR_Type_RCE (u1.regs.bank_BitVec_32 .EDECR) = 0#1 ∧
        _get_EDECR_Type_OSUCE (u1.regs.bank_BitVec_32 .EDECR) = 0#1 ∧
        _get_EDECR_Type_SS (u1.regs.bank_BitVec_32 .EDECR) = 0#1 ∧
        _get_EDECR_Type_PME (u1.regs.bank_BitVec_32 .EDECR) = 0#1
      rw [← agree_b32' hM .EDECR (by decide)]; exact hOff.noHalt.edecr
    · show u1.regs.bank_Bool .SPESampleInFlight = false
      rw [← agree_bBool' hM .SPESampleInFlight (by decide)]; exact hOff.speIdle
  have hEmu : u1.regs.__emulator_termination_opcode = none := by
    have := congrArg (fun r : Regs => r.__emulator_termination_opcode)
      (hok15 (.field .__emulator_termination_opcode) (by decide)
        (.field .__emulator_termination_opcode) (List.mem_singleton_self _))
    have h0 : u1.regs.__emulator_termination_opcode = st.regs.__emulator_termination_opcode := by
      simpa [Loc.copy] using this.symm
    rw [h0]; exact hCyc.emulatorOff
  have hEdesr : Register.EDESR.get u1.regs = 0#32 := by
    show u1.regs.bank_BitVec_32 .EDESR = 0#32
    rw [← agree_b32' hM .EDESR (by decide)]; exact hCyc.edesrZero
  have hBtt' : BttNotReset u1.regs := by
    unfold BttNotReset at hBtt ⊢
    rw [ok15_branchTaken hok15]; exact hBtt
  exact ⟨⟨hOffT, hUserT, ⟨hEmu, hEdesr⟩, hBtt'⟩, hNSt⟩

/-- Transport `WriteReady` across a clean first write (`u1`) preserving `rebuildLocs`, `PSTATE`,
`cfgAt`, translations, and memory backing. -/
theorem writeReady_after_cleanWrite {U st u1 : State} {va2 : BitVec 64} {acc : AccessDescriptor}
    {n : Nat}
    (hW : IsaWitness.Std.Leak.WriteReady st va2 acc n false false)
    (hvec : acc.acctype = .AccessType_ASIMD)
    (hU : st.regs = U.regs)
    (hExec : ExecInvW [] U U) (hCen : CensusReady U.regs)
    (hleU : ∀ k : AccessType, runVal (BigEndian k) U = some false)
    (hok15 : Ok15Agree st.regs u1.regs)
    (hpst : u1.regs.PSTATE = st.regs.PSTATE)
    (hcfg : ∀ x, cfgAt u1 x = cfgAt st x)
    (htr : ∀ (y : BitVec 64) (c' : Translate.Cfg) (ac : Access), cfgAt st y = some c' →
      translate c' (memOf u1) ac y = translate c' (memOf st) ac y)
    (hmem : ∀ a, (st.mem.get? a).isSome → (u1.mem.get? a).isSome) :
    IsaWitness.Std.Leak.WriteReady u1 va2 acc n false false := by
  obtain ⟨C, plan, I, A, M, size, hp, scope, planEq, planOk, little, hord, hwrap, hlow⟩ := hW
  have hAg : Agree rebuildLocs st.regs u1.regs := ok15_rebuildLocs hok15
  have hAgU : Agree rebuildLocs U.regs u1.regs := hU ▸ hAg
  have eF : ∀ f, featureAt u1.regs f = featureAt st.regs f := fun f =>
    (featureAt_of_agree hAg (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, cfgLocs])) f).symm
  have hCE_u1 : CycleExecReady u1 := cycleExecReady_of_ok15 hExec hCen (hU ▸ hok15) (hpst.trans (congrArg Regs.PSTATE hU))
  have hIn : ∀ y, InScope st y acc C → InScope u1 y acc C := by
    intro y Iy
    have hcy : cfgAt u1 y = some C := (hcfg y).trans Iy.cfg
    obtain ⟨_, hFacts⟩ :=
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts.cfgAt_facts hcy
    have hss : IsaWitness.Std.Mem.security0 u1.regs = .SS_NonSecure := by
      unfold IsaWitness.Std.Mem.security0
      simp only [hCE_u1.2.1, hCE_u1.2.2.1, hCE_u1.2.2.2, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true]
      rfl
    refine {
      cfg := hcy, el0 := Iy.el0, nonsecure := Iy.nonsecure, kind := Iy.kind, plain := Iy.plain
      s1on := by rw [hvec, s1Enabled_asimd_eq_gpr hFacts.v1]; exact hFacts.s1
      execEL0 := hpst ▸ Iy.execEL0
      aarch64 := hpst ▸ Iy.aarch64
      aa64el0 := (eF .FEAT_AA64EL0).trans Iy.aa64el0
      noA32 := ⟨(eF _).trans Iy.noA32.1, (eF _).trans Iy.noA32.2.1, (eF _).trans Iy.noA32.2.2⟩
      curSS := by
        rw [Iy.nonsecure]
        exact IsaWitness.Std.Leak.FetchND.V3.currentSecurity u1 hCE_u1 hss
      noSPE := hCE_u1.1.off.speIdle
      debugQuiet :=
        IsaWitness.ModelIface.Step.S3MemHelpers.Facts.el0_scope_debug
          hCE_u1.1.user hCE_u1.1.off hCE_u1.2.1 hss
      descMem := by
        intro a ha i hi
        rw [htr y C _ Iy.cfg] at ha
        obtain ⟨h1, h2⟩ := Iy.descMem a ha i hi
        exact ⟨hmem _ h1, h2⟩ }
  have hMu1 : Mem.Store.MemPremises u1 :=
    ⟨(eF .FEAT_LSE2).trans M.lse2, (eF .FEAT_MTE2).trans M.noMTE2,
      S3RebuildCfg.noAlignCheck_of_agree hAg I.execEL0 I.noA32 ⟨va2, by rw [I.cfg]; rfl⟩
        M.noAlignCheck⟩
  have hplanU1 : ArchExport.Mem.Store.writePlan u1 va2 n = some plan := by
    have hwa : ∀ j < n, ArchExport.Mem.Store.writeAt? u1 (va2 + BitVec.ofNat 64 j)
        (IsaWitness.Std.Mem.Store.isAligned va2 n) =
        ArchExport.Mem.Store.writeAt? st (va2 + BitVec.ofNat 64 j)
          (IsaWitness.Std.Mem.Store.isAligned va2 n) := by
      intro j hj
      have hc := (scope j hj).cfg
      unfold ArchExport.Mem.Store.writeAt?
      rw [hcfg, hc]
      change (Translate.okResult (translate C (memOf u1) _ _)) =
        (Translate.okResult (translate C (memOf st) _ _))
      rw [htr _ C _ hc]
    have hmap : ∀ (xs : List Nat), (∀ i ∈ xs, i < n) →
        xs.mapM (fun i => ArchExport.Mem.Store.writeAt? u1
          (va2 + BitVec.ofNat 64 i) (IsaWitness.Std.Mem.Store.isAligned va2 n)) =
        xs.mapM (fun i => ArchExport.Mem.Store.writeAt? st
          (va2 + BitVec.ofNat 64 i) (IsaWitness.Std.Mem.Store.isAligned va2 n)) := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons a tl ih =>
        intro h
        simp only [List.mapM_cons, hwa a (h a List.mem_cons_self),
          ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have hEq := hmap (List.range n) (fun i hi => List.mem_range.mp hi)
    exact hEq.trans planEq
  have hokU1 : ArchExport.Mem.Store.PlanOk u1 va2 acc n plan := by
    obtain ⟨hmmio, hwp, hdesc⟩ := planOk
    refine ⟨hmmio, hwp, fun i hi c' hc' a ha j hj p hp => ?_⟩
    rw [hcfg] at hc'
    rw [htr _ c' _ hc'] at ha
    exact hdesc i hi c' hc' a ha j hj p hp
  have hleU1 : runVal (BigEndian acc.acctype) u1 = some false :=
    S3RebuildMem.littleEndian_of_agree hAgU
      ⟨hExec.1.1.1.1.user.el0, hExec.1.1.1.1.user.aarch64, hExec.1.1.1.1.user.noAArch32Above,
        hExec.1.1.1.1.user.aa64el0⟩
      ⟨hCE_u1.1.user.el0, hCE_u1.1.user.aarch64, hCE_u1.1.user.noAArch32Above, hCE_u1.1.user.aa64el0⟩
      hleU acc.acctype
  exact ⟨C, plan, hIn va2 I, A, hMu1, size, hp, fun i hi => hIn _ (scope i hi),
    hplanU1, hokU1, hleU1, hord, hwrap, hlow⟩

theorem cleanW_of_regs_mem {s1 s2 : State} {va : BitVec 64} {n : Nat}
    (hc : CleanW s1 va n) (hr : s2.regs = s1.regs) (hm : s2.mem = s1.mem) :
    CleanW s2 va n := by
  intro i hi
  have hci := hc i hi
  have hcfg : cfgAt s2 (va + BitVec.ofNat 64 i) = cfgAt s1 (va + BitVec.ofNat 64 i) :=
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only s1 s2 _ hr
  unfold ArchExport.Mem.Store.writeAt? at hci ⊢
  rw [hcfg]; unfold memOf; rw [hm]; exact hci

theorem storeVectorPairRun (sz : IsaWitness.Forms.Impl.LdstKit.VectorPairSize)
    (rn : BitVec 5) (rt rt2 : Fin 32) (off : BitVec 64) (s : State)
    (hpref : ∀ p, ∃ s0, (IsaWitness.Forms.Impl.SimdAccess.checkFpen p).run s = p.run s0 ∧ s0.regs = s.regs ∧ s0.mem = s.mem)
    (hsp : rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (idle : Register.SPESampleInFlight.get s.regs = false)
    (P1 : State → State → Prop) (P2 : State → State → Prop)
    (write1 : ∀ (st : State) (D : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ u1, (Call.mem (Mem.Call.write (Sail.BitVec.addInt (baseVal rn st.regs + off) 0)
        sz.transfer.bytes
        (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_STORE false (rn.toNat != 31) D st.regs)
        (IsaWitness.Forms.Impl.SimdReg.readV rt sz.transfer.bits st.regs))).run st = .ok () u1 ∧
        Ok15Agree st.regs u1.regs ∧ u1.regs.PSTATE = st.regs.PSTATE ∧ P1 st u1)
    (write2 : ∀ (st u1 : State) (D : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      P1 st u1 →
      ∃ u2, (Call.mem (Mem.Call.write
        (Sail.BitVec.addInt (baseVal rn st.regs + off) (sz.transfer.bytes : Int))
        sz.transfer.bytes
        (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_STORE false (rn.toNat != 31) D st.regs)
        (IsaWitness.Forms.Impl.SimdReg.readV rt2 sz.transfer.bits st.regs))).run u1 = .ok () u2 ∧
        Ok15Agree u1.regs u2.regs ∧ u2.regs.PSTATE = u1.regs.PSTATE ∧ P2 u1 u2) :
    ∃ st u1 u2 b, st.regs = s.regs ∧ st.mem = s.mem ∧ P1 st u1 ∧ P2 u1 u2 ∧
      (IsaWitness.Forms.Impl.LdstKit.strVectorPairProg .offset sz rn rt rt2 off).run s = .ok () b ∧
      b.mem = u2.mem ∧ Ok15Agree s.regs b.regs ∧ b.regs.PSTATE = s.regs.PSTATE := by
  unfold IsaWitness.Forms.Impl.LdstKit.strVectorPairProg IsaWitness.Forms.Impl.LdstKit.pairPrefix
  have htag : (IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.offset.writeback ||
      rn.toNat != 31) = (rn.toNat != 31) := rfl
  rw [htag]
  generalize hx : IsaWitness.Forms.Impl.BtiStep.bumps
    IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.offset.sites _ = p
  obtain ⟨s0, h0, e0, m0⟩ := hpref p
  rw [h0, ← hx]
  obtain ⟨s1, h1, e1, m1⟩ := IsaWitness.Release.Export.KitLoad.bumps_run
    IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.offset.sites s0
  obtain ⟨D, s2, h2, e2, m2⟩ :=
    run_choose 769 _ IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor s1
  obtain ⟨s3, h3, e3, m3⟩ := run_skip IsaWitness.Forms.Impl.Mem.accVectorSites s2
  have r3 : s3.regs = s.regs := e3.trans (e2.trans (e1.trans e0))
  have mm3 : s3.mem = s.mem := m3.trans (m2.trans (m1.trans m0))
  obtain ⟨s4, h4, e4, m4⟩ := IsaWitness.Release.Export.KitLdpPost.run_baseProg rn s3 (fun h => by rw [r3]; exact hsp h)
  have r4 : s4.regs = s.regs := e4.trans r3
  have mm4 : s4.mem = s.mem := m4.trans mm3
  obtain ⟨u1, hu1, hok1, hp1, hP1⟩ := write1 s4 D r4 mm4
  obtain ⟨u2, hu2, hok2, hp2, hP2⟩ := write2 s4 u1 D r4 mm4 hP1
  have hok12 : Ok15Agree s.regs u2.regs := ok15_trans (r4 ▸ hok1) hok2
  have hp12 : u2.regs.PSTATE = s.regs.PSTATE :=
    hp2.trans (hp1.trans (congrArg Regs.PSTATE r4))
  have hi : Register.SPESampleInFlight.get u2.regs = false := by
    rw [ok15_speInFlight hok12]; exact idle
  refine ⟨s4, u1, u2, u2, r4, mm4, hP1, hP2, ?_, rfl, hok12, hp12⟩
  rw [h1]
  unfold IsaWitness.Forms.Impl.Mem.accASIMDProg
  rw [h2, h3, run_peek, h4]
  unfold IsaWitness.Forms.Impl.LdstKit.storeVectorPair
  rw [run_peek, run_peek]
  have hcall1 : (Call.mem (Mem.Call.write (Sail.BitVec.addInt (baseVal rn s3.regs + off) 0)
      sz.transfer.bytes
      (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_STORE false (rn.toNat != 31) D s3.regs)
      (IsaWitness.Forms.Impl.SimdReg.readV rt sz.transfer.bits s4.regs))).run s4 = .ok () u1 := by
    rw [← e4]; exact hu1
  have hcall2 : (Call.mem (Mem.Call.write
      (Sail.BitVec.addInt (baseVal rn s3.regs + off) (sz.transfer.bytes : Int))
      sz.transfer.bytes
      (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_STORE false (rn.toNat != 31) D s3.regs)
      (IsaWitness.Forms.Impl.SimdReg.readV rt2 sz.transfer.bits s4.regs))).run u1 = .ok () u2 := by
    rw [← e4]; exact hu2
  rw [run_call _ _ _ () u1 hcall1, run_call _ _ _ () u2 hcall2]
  change IsaWitness.Forms.Impl.LdstKit.speSIMDFPTail.run u2 = .ok () u2
  unfold IsaWitness.Forms.Impl.LdstKit.speSIMDFPTail
  rw [run_test, hi]
  rfl

end CertiFFI.Card.Rules.Release.Export.KitStoreVec
end
