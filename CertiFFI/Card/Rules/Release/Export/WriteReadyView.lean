/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.WriteReadyView
public import IsaWitness.Release.Export.WriteReadyViewDefs
public import IsaWitness.Release.Export.ReadReadyViewFacts
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep
public import IsaWitness.Release.Export.SvebSiteMemFacts

/-!
# `Release.Export.WriteReadyView`: `WriteReady` from view-level facts (the store analogue of
`ReadReadyView.readReady_of_view`)

`writeReady_of_view`: the store kits' premise `WriteReady s va acc n pair hi` from
* `DataMemoryBacked s` (its `pageBacked` gives the plan's PAs backed RAM below `2 ^ 56`, its
  `tablesProtected` keeps them off every walked descriptor), `MemPremises s`;
* `DataStoreAcc acc`, `AccScope acc`, `MachineScope s acc`;
* every byte EL0-writable: `∀ i < n, (el0Write? s (va + i)).isSome`;
* natural alignment (`isAligned va n = true`: the store kits take aligned stores only), size,
  pair size, ordered ⇒ aligned, and `va.toNat + n ≤ 2 ^ 55`.
Unlike the read side there is no disjointness premise: `DataMemoryBacked.tablesProtected` already
says an EL0-writable page holds no walked descriptor.
`store_writeReady` (a store Site at every reachable SEE-set state) takes one premise the read side
does not: `hnu`, the cycle's fetch walk makes no hardware update (AF/DBM). That is NOT generally
true under Linux: with hardware AF management (`TCR.HA`) the kernel's page aging clears AF, and the
next fetch from that code page updates it (reviewer-3). Consumers must carry `hnu` as a named
hypothesis, or discharge it from a premise with an argument (`HA = 0` in the deployment's TCR, or
code pages kept young) with a premises row; the alternative is C2 `TranslationStable`.
-/

open IsaWitness.Release.Export.WriteReadyView (accScope_accGPR0 access_store dataStoreAcc_accGPR0 planOk_of_view wPlan writePlan_of_view writeReady_congr)
open IsaWitness.Release.Export.ReadReadyView (AccScope MachineScope bit55_of byte_toNat)
@[expose] public noncomputable section
open IsaWitness.Release.Export.ReadReadyView
open IsaWitness.Release.Export.ReadReadyView.AccScope
open IsaWitness.Release.Export.ReadReadyView.MachineScope
open IsaWitness.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.SvebViewKeep
namespace CertiFFI.Card.Rules.Release.Export.WriteReadyView
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.ReadReadyView IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- Every byte of the range is in scope with the configuration of its first byte (as
`ReadReadyView.inScope_of_view`, for a store). -/
theorem inScope_of_view {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    {c : Translate.Cfg} (hb : DataMemoryBacked s) (hk : AccScope acc) (hm : MachineScope s acc)
    (A : ArchExport.Mem.Store.DataStoreAcc acc) (hc : cfgAt s va = some c)
    (hn : va.toNat + n ≤ 2 ^ 55) :
    ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c := by
  intro i hi
  have hcfg : cfgAt s (va + BitVec.ofNat 64 i) = some c := by
    rw [SvebViewKeep.cfgAt_sameHalf s _ va
      (by rw [bit55_of (by rw [byte_toNat hn hi]; omega), bit55_of (by omega)])]
    exact hc
  refine ⟨hcfg, hk.el0, hk.nonsecure, hk.kind.imp id Or.inr, hk.plain, hm.s1on _ c hcfg,
    hm.execEL0, hm.aarch64, hm.aa64el0, hm.noA32, hm.curSS, hm.noSPE, hm.debugQuiet, ?_⟩
  intro a ha j hj
  obtain ⟨hmem, hmm⟩ := hb.walkBacked _ c hcfg (accessOf acc true) (by rw [access_store A]) a ha
    j hj
  refine ⟨hmem, ?_, ?_⟩ <;> intro h <;> simp [isMMIO, h] at hmm

/-- **`writeReady_of_view`**: `WriteReady` from view-level and configuration facts. -/
theorem writeReady_of_view {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    {pair hi : Bool} (hb : DataMemoryBacked s) (M : MemPremises s)
    (A : ArchExport.Mem.Store.DataStoreAcc acc) (hk : AccScope acc) (hm : MachineScope s acc)
    (hw : ∀ i < n, (el0Write? s (va + BitVec.ofNat 64 i)).isSome)
    (hal : isAligned va n = true)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (pairSize : pair = true → (n = 8 ∨ n = 16) ∧ hi = false)
    (hn : va.toNat + n ≤ 2 ^ 55) :
    Leak.WriteReady s va acc n pair hi := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hb.cfg va)
  have scope := inScope_of_view hb hk hm A hc hn
  have scope0 : InScope s va acc c := by
    simpa using scope 0 (by rcases size with h|h|h|h|h <;> omega)
  exact ⟨c, wPlan s va n, scope0, A, M, size, pairSize, scope, writePlan_of_view hal hw,
    planOk_of_view hb hw, hb.littleEndian _, fun _ => hal, by omega, bit55_of (by omega)⟩

/-! ## Transport: the same registers and memory -/

section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
variable [hBE : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
variable [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
variable [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
variable [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]

end

/-! ## A store site -/

theorem store_writeReady [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    {canon inv : InventoryWitnesses} {s sF s0 st : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32} {see : Int}
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF s0 drawn w)
    (hnu : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      alt.update = none)
    (hr : st.regs = Register.SEE.set see s0.regs) (hm : st.mem = s0.mem)
    {va : BitVec 64} {n : Nat} (hw : ∀ i < n, (el0Write? s (va + BitVec.ofNat 64 i)).isSome)
    (hal : isAligned va n = true) (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    {pair : Bool} (hpair : pair = true → n = 8 ∨ n = 16)
    (hlow : va.toNat + n ≤ 2 ^ 55) (tc : Bool) (D : AccessDescriptor) :
    IsaWitness.Std.Leak.WriteReady st va
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false tc D st.regs) n pair false := by
  let U : State := { s0 with regs := Register.SEE.set see s0.regs }
  have hrU : st.regs = U.regs := hr
  have hmU : st.mem = U.mem := hm
  obtain ⟨bu, mu, eu, -, -⟩ := IsaWitness.Release.Export.SvebM1b.site_mem see H reach
  obtain ⟨-, cfg, alt, ha, hm0⟩ :=
    IsaWitness.Std.SveV1.fetchTaken hCL hS4 (IsaWitness.Release.Export.SvebM1b.reachFetchHyp H) reach
  rw [hnu alt ha] at hm0
  have cU : ∀ q, cfgAt U q = cfgAt s q := fun q =>
    (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt s0 see q).trans (cfg q)
  have hwU : ∀ i < n, (el0Write? U (va + BitVec.ofNat 64 i)).isSome := fun i hi => by
    rw [IsaWitness.Cycle.Proof.User.Translation.el0Write_of_cfg cU hm0]; exact hw i hi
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
      MachineScope U (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false tc D U.regs) := by
    obtain ⟨c1, sc⟩ := IsaWitness.Std.Cycle.Proof.S3V2Surge.inScope_of_execInvW' bu eu va _
      S.el0 S.nonsecure S.kind S.plain
    refine ⟨?_, sc.execEL0, sc.aarch64, sc.aa64el0, sc.noA32, sc.curSS, sc.noSPE, sc.debugQuiet⟩
    intro x c' hc'
    obtain ⟨c2, sc2⟩ := IsaWitness.Std.Cycle.Proof.S3V2Surge.inScope_of_execInvW' bu eu x _
      S.el0 S.nonsecure S.kind S.plain
    rw [sc2.cfg] at hc'
    cases hc'
    exact sc2.s1on
  have R := writeReady_of_view (pair := pair) (hi := false) bu mu A S M hwU hal size
    (fun h => ⟨hpair h, rfl⟩) hlow
  rw [hrU]
  exact writeReady_congr hrU hmU R

end CertiFFI.Card.Rules.Release.Export.WriteReadyView
