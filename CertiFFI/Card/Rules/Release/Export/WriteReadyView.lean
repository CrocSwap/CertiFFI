/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.ReadReadyView
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep
public import CertiFFI.Card.Rules.Release.Export.SvebSiteMem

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

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.ReadReadyView
open CertiFFI.Card.Rules.Release.Export.ReadReadyView.AccScope
open CertiFFI.Card.Rules.Release.Export.ReadReadyView.MachineScope
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.SvebViewKeep
namespace CertiFFI.Card.Rules.Release.Export.WriteReadyView
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export.ReadReadyView IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- The plan of an EL0-writable range: entry `i` is the byte's EL0 write translation. -/
def wPlan (s : State) (va : BitVec 64) (n : Nat) : List (Nat × Option LeafUpdate) :=
  (List.range n).map fun i => (el0Write? s (va + BitVec.ofNat 64 i)).getD (0, none)

theorem access_store {acc : AccessDescriptor} (A : ArchExport.Mem.Store.DataStoreAcc acc) :
    accessOf acc true = ⟨false, false, true, true⟩ := by
  rcases A.data with h | h <;> simp only [accessOf, h, A.read, A.write] <;> rfl

theorem okResult_alt' {r : Result} {pa : Nat} {u : Option LeafUpdate}
    (h : okResult r = some (pa, u)) :
    ∃ alt ∈ r.alts, ∃ x y z, alt.outcome = .ok pa x y z := by
  unfold okResult at h
  split at h
  · next pa' a g p u' heq =>
    cases h
    exact ⟨_, by rw [heq]; exact List.mem_singleton_self _, a, g, p, rfl⟩
  · cases h

/-- One byte: an EL0-writable byte's configuration and translation. -/
theorem writeAt_of_view {s : State} {x : BitVec 64} (hw : (el0Write? s x).isSome) :
    ∃ (c : Translate.Cfg) (pa : Nat) (u : Option LeafUpdate), cfgAt s x = some c ∧
      el0Write? s x = some (pa, u) ∧
      okResult (translate c (memOf s) ⟨false, false, true, true⟩ x) = some (pa, u) := by
  unfold el0Write? at hw ⊢
  cases hc : cfgAt s x with
  | none => simp [hc] at hw
  | some c =>
    cases ho : okResult (translate c (memOf s) ⟨false, false, true, true⟩ x) with
    | none => simp [hc, ho] at hw
    | some y =>
      obtain ⟨pa, u⟩ := y
      exact ⟨c, pa, u, rfl, by simpa [hc] using ho, ho⟩

theorem wPlan_mem {s : State} {va : BitVec 64} {n : Nat} {q : Nat × Option LeafUpdate}
    (hq : q ∈ wPlan s va n) :
    ∃ i < n, q = (el0Write? s (va + BitVec.ofNat 64 i)).getD (0, none) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  exact ⟨i, List.mem_range.mp hi, rfl⟩

/-- The write plan of an aligned EL0-writable range. -/
theorem writePlan_of_view {s : State} {va : BitVec 64} {n : Nat} (hal : isAligned va n = true)
    (hw : ∀ i < n, (el0Write? s (va + BitVec.ofNat 64 i)).isSome) :
    ArchExport.Mem.Store.writePlan s va n = some (wPlan s va n) := by
  have one (i : Nat) (hi : i < n) :
      ArchExport.Mem.Store.writeAt? s (va + BitVec.ofNat 64 i) (isAligned va n) =
        some ((el0Write? s (va + BitVec.ofNat 64 i)).getD (0, none)) := by
    rw [hal]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hw i hi)
    change el0Write? s (va + BitVec.ofNat 64 i) = _
    rw [hv]
    rfl
  have aux (xs : List Nat) (bound : ∀ i ∈ xs, i < n) :
      xs.mapM (fun i => ArchExport.Mem.Store.writeAt? s (va + BitVec.ofNat 64 i)
          (isAligned va n)) =
        some (xs.map fun i => (el0Write? s (va + BitVec.ofNat 64 i)).getD (0, none)) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.mapM_cons, one i (bound i List.mem_cons_self),
        ih (fun j hj => bound j (List.mem_cons_of_mem _ hj))]
      rfl
  exact aux _ (fun _ h => List.mem_range.mp h)

/-- The write plan meets `PlanOk`: backed RAM (`pageBacked`), below `2 ^ 56`, and off every walked
descriptor (`tablesProtected`). -/
theorem planOk_of_view {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    (hb : DataMemoryBacked s) (hw : ∀ i < n, (el0Write? s (va + BitVec.ofNat 64 i)).isSome) :
    ArchExport.Mem.Store.PlanOk s va acc n (wPlan s va n) := by
  have page (q : Nat × Option LeafUpdate) (hq : q ∈ wPlan s va n) :
      ∃ (x : BitVec 64) (c : Translate.Cfg), cfgAt s x = some c ∧
        ∃ alt ∈ (translate c (memOf s) ⟨false, false, true, true⟩ x).alts,
          ∃ a g p, alt.outcome = .ok q.1 a g p := by
    obtain ⟨k, hk, rfl⟩ := wPlan_mem hq
    obtain ⟨c, pa, u, hc, hwk, ho⟩ := writeAt_of_view (hw k hk)
    rw [hwk]
    exact ⟨_, c, hc, okResult_alt' ho⟩
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨x, c, hc, alt, halt, a, g, p, hout⟩ := page q hq
    have hpg := (hb.pageBacked x c hc _ rfl alt halt q.1 a g p hout).2 (q.1 % 4096)
      (Nat.mod_lt _ (by decide))
    have e : pageBase q.1 + q.1 % 4096 = q.1 := by unfold pageBase; omega
    rw [e] at hpg
    exact hpg.2
  · intro q hq
    obtain ⟨x, c, hc, alt, halt, a, g, p, hout⟩ := page q hq
    have hpg := (hb.pageBacked x c hc _ rfl alt halt q.1 a g p hout).1
    unfold pageBase at hpg
    omega
  · intro i _ c' hc' d hd j hj q hq
    obtain ⟨x, c, hc, alt, halt, a, g, p, hout⟩ := page q hq
    have ht := hb.tablesProtected x c hc _ rfl rfl alt halt q.1 a g p hout _ c' hc' _ d hd
    unfold pageBase at ht
    omega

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

/-- The EL0 GPR store descriptor is a data store, whatever descriptor `D` the model draws. -/
theorem dataStoreAcc_accGPR0 (tc : Bool) (D : AccessDescriptor) (r : Regs) :
    ArchExport.Mem.Store.DataStoreAcc (Mem.accGPR0 .MemOp_STORE false false tc D r) :=
  ⟨Or.inl rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩

/-- The EL0 GPR store descriptor is in scope when the EL0 security state is Non-secure and no
transaction is open. -/
theorem accScope_accGPR0 (tc : Bool) (D : AccessDescriptor) (r : Regs)
    (hss : Mem.security0 r = SecurityState.SS_NonSecure) (htme : Mem.tmeFlag r = false) :
    AccScope (Mem.accGPR0 .MemOp_STORE false false tc D r) :=
  ⟨rfl, hss, Or.inl rfl, htme, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Transport: the same registers and memory -/

section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
variable [hBE : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
variable [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
variable [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
variable [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]

/-- **`writeReady_congr`**: `WriteReady` depends on the registers and memory only (as
`ReadReadyView.readReady_congr`). -/
theorem writeReady_congr {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    {pair hi : Bool} (hr : t.regs = s.regs) (hm : t.mem = s.mem)
    (h : Leak.WriteReady s va acc n pair hi) : Leak.WriteReady t va acc n pair hi := by
  obtain ⟨C, plan, I, A, M, size, pairSize, scope, planEq, ok, little, ordered, wrap, b55⟩ := h
  have hcfg : ∀ x, cfgAt t x = cfgAt s x := fun x => hFT.cfgAt_regs_only s t x hr
  have hmem : memOf t = memOf s := by unfold memOf; rw [hm]
  have tr : ∀ {x : BitVec 64} {c : Translate.Cfg}, InScope s x acc c → InScope t x acc c :=
    fun hs => hSP.inScope_transport hs hr (by rw [hmem]) (fun y hy => by rwa [hm])
  have hplan : ArchExport.Mem.Store.writePlan t va n = ArchExport.Mem.Store.writePlan s va n := by
    simp only [ArchExport.Mem.Store.writePlan, ArchExport.Mem.Store.writeAt?, hcfg, hmem]
  have endian (u : State) (hu : u.regs = s.regs) :
      runVal (ArmFull.Functions.BigEndian acc.acctype) u =
        some (LdstKit.BigEnd.bigEnd0 s.regs) := by
    have hp : LdstKit.BigEnd.bigEndPre u.regs := by
      rw [hu]; exact ⟨I.execEL0, I.aarch64, I.noA32, I.aa64el0⟩
    unfold runVal
    rw [hBE.bigEndian_run' _ (by rcases A.data with e | e <;> rw [e] <;> rfl) u hp, hu]
  refine ⟨C, plan, tr I, A, ⟨by rw [hr]; exact M.lse2, by rw [hr]; exact M.noMTE2,
    (hSP.runVal_regs (hSU.alignmentEnforced_det s I.execEL0) hr).trans M.noAlignCheck⟩,
    size, pairSize, fun i hi => tr (scope i hi), hplan.trans planEq, ?_,
    (endian t hr).trans ((endian s rfl).symm.trans little), ordered, wrap, b55⟩
  obtain ⟨o1, o2, o3⟩ := ok
  refine ⟨o1, o2, fun i hi c' hc' => ?_⟩
  rw [hmem]
  exact o3 i hi c' (by rw [← hcfg]; exact hc')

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
  obtain ⟨bu, mu, eu, -, -⟩ := SvebM1b.site_mem see H reach
  obtain ⟨-, cfg, alt, ha, hm0⟩ :=
    IsaWitness.Std.SveV1.fetchTaken hCL hS4 (SvebM1b.reachFetchHyp H) reach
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
