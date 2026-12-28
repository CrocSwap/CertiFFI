/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SynStpOffW
public import CertiFFI.Card.Rules.Release.Export.KitStpW
public import CertiFFI.Card.Rules.Release.Export.WriteReadyNormalAF
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.HalfSite
public import CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
open IsaWitness.Release.Export.WriteReadyView (accScope_accGPR0 dataStoreAcc_accGPR0)
open IsaWitness.Release.Export.WriteReadyViewAF (el0Write?_of_afOnly_fetch)
open IsaWitness.Release.Export.ReadReadyView (AccScope MachineScope)
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Open_Translate_IgpCongr)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.HalfReady
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.Half
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store
open CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.KitMem IsaWitness.Release.Export.KitStore
open IsaWitness.Release.Export.SveV1Closed
set_option autoImplicit false


open IsaWitness.Std.Translate CertiFFI.Card.Rules.Release.Export.CardProgress
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.CodeFetchView
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3 (cclF s4F)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.SynStpOff (stS)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open IsaWitness.Release.Export.ReadReadyView
open IsaWitness.Release.Export.ReadReadyView
open CertiFFI.Card.Rules.Release.Export.WriteReadyView
open Sail ArmFull
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

open CertiFFI.Card.Rules.Release.Export.WriteReadyViewAF
open IsaWitness.Release.TwoRun

theorem wPlan :
    ∃ (s : State) (va : BitVec 64) (n : Nat),
    (∀ i < n, NormalLeaf s (va + BitVec.ofNat 64 i)) ∧
    (∀ i < n, (el0Write? s (va + BitVec.ofNat 64 i)).isSome) :=
  ⟨stS, dst, 16, destination.1, destination.2⟩

theorem wTranslate :
    ∃ (c : Translate.Cfg) (m : PhysMem) (x : BitVec 64),
    ∀ (level a : Nat) (d : BitVec 64) (t : TablePerms),
      (translate c m ⟨false, true, false, true⟩ x).leaf = some (level, a, d, t) →
        (c.attrs ⟨false, true, false, true⟩ d.toNat).device = false := by
  have h := SynStpOff.total (dst + BitVec.ofNat 64 0)
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
  exact ⟨c, memOf stS, _, destination.1 0 (by decide) c hc⟩

theorem wReady :
    ∃ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (pair hi : Bool),
    DataMemoryBacked s ∧ MemPremises s ∧ ArchExport.Mem.Store.DataStoreAcc acc ∧
    AccScope acc ∧ MachineScope s acc ∧
    (∀ i < n, (el0Write? s (va + BitVec.ofNat 64 i)).isSome) ∧
    (∀ i < n, NormalLeaf s (va + BitVec.ofNat 64 i)) ∧
    (acc.acqsc || acc.acqpc || acc.relsc) = false ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    (pair = true → (n = 8 ∨ n = 16) ∧ hi = false) ∧ va.toNat + n ≤ 2 ^ 55 := by
  obtain ⟨c, acc, f, s0, d, H, hx⟩ := reach
  let see := SynStpOffW.seeP
  let U : State := { s0 with regs := Register.SEE.set see s0.regs }
  let tc := true
  let D := acc
  let va := dst
  let n := 16
  obtain ⟨bu, mu, eu, -, -⟩ := IsaWitness.Release.Export.SvebM1b.site_mem see H hx
  obtain ⟨-, cfg, alt, ha, hm0⟩ :=
    IsaWitness.Std.SveV1.fetchTaken cclF s4F (IsaWitness.Release.Export.SvebM1b.reachFetchHyp H) hx
  have hfa : accessOf acc true = fetchAccess :=
    IsaWitness.ModelIface.Arch.S3Fetch.Facts.ifetchAcc_access H.hacc
  have halt : alt ∈ (translate c (memOf stS) fetchAccess stS.regs._PC).alts := hfa ▸ ha
  have hc₀ : cfgAt stS stS.regs._PC = some c := by
    rcases H.tr with ⟨hIn, _, _⟩ | ⟨_, _, hIn, _⟩ <;> exact hIn.cfg
  have cU : ∀ q, cfgAt U q = cfgAt stS q := fun q =>
    (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt s0 see q).trans (cfg q)
  have hwU : ∀ i < n, (el0Write? U (va + BitVec.ofNat 64 i)).isSome := fun i hi =>
    el0Write?_of_afOnly_fetch hc₀ halt cU hm0 (destination.2 i hi)
  have hnU : ∀ i < n, NormalLeaf U (va + BitVec.ofNat 64 i) :=
    fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site (st := U) (see := see) cclF s4F H hx rfl rfl
      (destination.1 i hi)
  have hNonSec : IsaWitness.Std.UserView.NonSecureCycle U.regs := eu.1.1.1.2
  have hTme : featureAt U.regs .FEAT_TME = false := eu.1.1.2.1.1.2.1
  have hss : Mem.security0 U.regs = SecurityState.SS_NonSecure := by
    have h1 := hNonSec.1
    have h2 := hNonSec.2.1
    have h3 := hNonSec.2.2
    unfold Mem.security0
    rw [h1, h2, h3]
    rfl
  have htme : Mem.tmeFlag U.regs = false := by simp [Mem.tmeFlag, hTme]
  have A := dataStoreAcc_accGPR0 tc D U.regs
  have S := accScope_accGPR0 tc D U.regs hss htme
  have M :
      IsaWitness.Release.Export.ReadReadyView.MachineScope U
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false tc D U.regs) := by
    obtain ⟨c1, sc⟩ := IsaWitness.Std.Cycle.Proof.S3V2Surge.inScope_of_execInvW' bu eu va _
      S.el0 S.nonsecure S.kind S.plain
    refine ⟨?_, sc.execEL0, sc.aarch64, sc.aa64el0, sc.noA32, sc.curSS, sc.noSPE, sc.debugQuiet⟩
    intro x c' hc'
    obtain ⟨c2, sc2⟩ := IsaWitness.Std.Cycle.Proof.S3V2Surge.inScope_of_execInvW' bu eu x _
      S.el0 S.nonsecure S.kind S.plain
    rw [sc2.cfg] at hc'
    cases hc'
    exact sc2.s1on
  exact ⟨U, va, _, 16, true, false, bu, mu, A, S, M, hwU, hnU, rfl, by decide, by decide,
    by decide⟩

theorem wCall :
    IsaWitness.ModelIface.Step.StepFacts ∧
    IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts ∧
    ∃ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat),
    IsaWitness.Std.Leak.WriteReady s va acc n true false ∧
    acc.acctype = AccessType.AccessType_GPR ∧
    (acc.acqsc || acc.acqpc || acc.relsc) = false ∧ isAligned va (n / 2) = true := by
  obtain ⟨c, acc, f, u, d, H, hx⟩ := reach
  let st := { u with regs := Register.SEE.set SynStpOffW.seeP u.regs }
  have hn : ∀ i < 16, NormalLeaf st (dst + BitVec.ofNat 64 i) :=
    fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site (st := st) (see := SynStpOffW.seeP)
      cclF s4F H hx rfl rfl (destination.1 i hi)
  have hw := store_writeReady_normal_af (st := st) (see := SynStpOffW.seeP) (pair := true)
    cclF s4F H hx rfl rfl destination.2 hn (by decide) (by decide) (by decide) true acc
  exact ⟨inferInstance, inferInstance, arch_ArchFacts_Open_Translate_IgpCongr, inferInstance,
    st, dst, _, 16, hw, rfl, rfl, by decide⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.HalfReady
