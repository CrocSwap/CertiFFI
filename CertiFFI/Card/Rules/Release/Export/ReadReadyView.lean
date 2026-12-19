/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.ReadCondition
public import CertiFFI.Card.Rules.Release.Export.ReadPlan
public import IsaWitness.Release.Interface.NormalLeaf
public import IsaWitness.Release.Export.UserReadFlat
public import IsaWitness.ModelIface.Arch.Export.UserReadPlanView
public import IsaWitness.ModelIface.Arch.Export.S3Straddle

/-!
# `Release.Export.ReadReadyView`: the statement of `readReady_of_view` (M1b B1b-2)

`ReadReady s va acc n pair` (the premise of the flat-read contract `flatRead`) from view-level and
configuration facts, every one a function of `(s.regs, s.mem)` only:

* `AccScope acc`: the descriptor is an EL0, Non-secure, plain GPR/SIMD data access;
* `MachineScope s acc`: the state part of `InScope` (EL0 in AArch64, no AArch32 above, no SPE,
  debug quiet, stage 1 enabled for every configuration, current security state is `acc.ss`);
* `ReadDescDisjoint s`: no EL0-readable physical byte lies in a walked descriptor (the
  page-table invariant required by the read and store lemmas);
* `DataMemoryBacked s`, `MemPremises s`, `DataLoadAcc acc`;
* the bytes are EL0-readable: `∀ i < n, (el0ReadByte? s (va + i)).isSome`;
* an unaligned access also needs `UnalignedReadOk` per byte: the EL0 unaligned data read
  translates (Normal memory; an unaligned access to a Device page takes an alignment fault, so
  `readPlan` fails there although `el0ReadByte?`, an aligned translation, succeeds);
* size, pair size, ordered ⇒ aligned, and `va.toNat + n ≤ 2 ^ 55` (no wrap, and every byte in
  the lower VA range, so one configuration covers all of them). Top-byte-tagged pointers (TBI,
  bits 56..63 nonzero) are out of scope; a card untags first.

`ReadReadyOfView` is the theorem's statement as a `Prop`, so a consumer can take it as a named
hypothesis before the proof lands.
-/

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.ReadReadyView
open IsaWitness.Release.Export.ReadReadyView
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
set_option autoImplicit false

/-- The EL0 GPR load descriptor is a data load, whatever descriptor `D` the model draws. -/
theorem dataLoadAcc_accGPR0 (D : AccessDescriptor) (r : Regs) :
    DataLoadAcc (Mem.accGPR0 .MemOp_LOAD false false true D r) :=
  ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The EL0 GPR load descriptor is in scope, whatever descriptor `D` the model draws, when the EL0
security state is Non-secure and no transaction is open (both functions of the registers). -/
theorem accScope_accGPR0 (D : AccessDescriptor) (r : Regs)
    (hss : Mem.security0 r = SecurityState.SS_NonSecure) (htme : Mem.tmeFlag r = false) :
    AccScope (Mem.accGPR0 .MemOp_LOAD false false true D r) :=
  ⟨rfl, hss, Or.inl rfl, htme, rfl, rfl, rfl, rfl, rfl⟩

/-! ## P3: the plan's side conditions -/

private theorem okResult_alt {r : Result} {pa : Nat} {u : Option LeafUpdate}
    (h : okResult r = some (pa, u)) : ∃ alt ∈ r.alts, ∃ x y z, alt.outcome = .ok pa x y z := by
  unfold okResult at h
  split at h
  · next pa' a g p u' heq =>
    cases h
    exact ⟨_, by rw [heq]; exact List.mem_singleton_self _, a, g, p, rfl⟩
  · cases h

private theorem access_load {acc : AccessDescriptor} (A : DataLoadAcc acc) :
    accessOf acc true = ⟨false, true, false, true⟩ := by
  rcases A.data with h | h <;> simp only [accessOf, h, A.read, A.write] <;> rfl

private theorem viewPlan_mem {s : State} {va : BitVec 64} {n : Nat} {q : Nat × Option LeafUpdate}
    (hq : q ∈ viewPlan s va n) :
    ∃ i < n, q = (readAt? s (va + BitVec.ofNat 64 i) (isAligned va n)).getD (0, none) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  exact ⟨i, List.mem_range.mp hi, rfl⟩

private theorem viewPlan_getD {s : State} {va : BitVec 64} {n i : Nat} (hi : i < n) :
    (viewPlan s va n).getD i (0, none) =
      (readAt? s (va + BitVec.ofNat 64 i) (isAligned va n)).getD (0, none) := by
  unfold viewPlan
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem readPA_of {s : State} {x : BitVec 64} {c : Translate.Cfg} {pa : Nat}
    {u : Option LeafUpdate} (hc : cfgAt s x = some c)
    (ho : okResult (translate c (memOf s) ⟨false, true, false, true⟩ x) = some (pa, u)) :
    el0ReadPA? s x = some pa := by
  simp [el0ReadPA?, hc, ho]

theorem bit55_of {x : BitVec 64} (h : x.toNat < 2 ^ 55) : x.getLsbD 55 = false := by
  rw [← BitVec.testBit_toNat]
  exact Nat.testBit_lt_two_pow h

theorem byte_toNat {va : BitVec 64} {n i : Nat} (hn : va.toNat + n ≤ 2 ^ 55) (hi : i < n) :
    (va + BitVec.ofNat 64 i).toNat = va.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show va.toNat + i < 2 ^ 64 by omega)]

section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
variable [hTranslateInternalL2TopAddr :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
variable [hTranslateInternalL2TopFull :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
variable [hTranslateInternalL2TopFrame :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
variable [hTranslateInternalWpDet :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
variable [hTranslateInternalL2Loop :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
variable [hTranslateInternalL2Pre :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
variable [hTranslateInternalL2AFDB :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
variable [hTranslateInternalL2Igp :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
variable [hTranslateInternalL2S1Top :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
variable [hTranslateInternalL2Tail :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
variable [hFetchFetchTransport :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
variable [hFetchFetchControl :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
variable [hFetchFetchWord :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]

/-! ## P2: the read plan from the view -/

/-- One byte: an EL0-readable byte (plus, for an unaligned access, the unaligned translation)
gives the plan entry `readAt?`, equal to the view's aligned translation, outside MMIO and present
after its own leaf update. -/
theorem readAt_of_view {s : State} {x : BitVec 64} {al : Bool}
    (hb : (el0ReadByte? s x).isSome) (hu : al = false → UnalignedReadOk s x) :
    ∃ (c : Translate.Cfg) (pa : Nat) (u : Option LeafUpdate), cfgAt s x = some c ∧
      readAt? s x al = some (pa, u) ∧
      okResult (translate c (memOf s) ⟨false, true, false, true⟩ x) = some (pa, u) ∧
      isMMIO pa = false ∧ ((applyUpdate c.ee s.mem u).get? pa).isSome := by
  unfold el0ReadByte? at hb
  cases hc : cfgAt s x with
  | none => simp [hc] at hb
  | some c =>
    cases ho : okResult (translate c (memOf s) ⟨false, true, false, true⟩ x) with
    | none => simp [hc, ho] at hb
    | some y =>
      obtain ⟨pa, u⟩ := y
      cases hm : isMMIO pa
      · refine ⟨c, pa, u, rfl, ?_, ho, hm, ?_⟩
        · unfold readAt?
          cases al
          · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hu rfl c hc)
            have e := readTranslate_aligned_irrel c (memOf s) false true false x z true hz
            simp only [hc, Option.bind_eq_bind, Option.bind_some]
            rw [← e]
            exact ho
          · simpa [hc] using ho
        · simpa [hc, ho, hm, need] using hb
      · simp [hc, ho, hm, need] at hb

/-- The read plan of an EL0-readable range: every entry is the byte's `readAt?`. -/
theorem readPlan_of_view {s : State} {va : BitVec 64} {n : Nat}
    (hb : ∀ i < n, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome)
    (hu : isAligned va n = false → ∀ i < n, UnalignedReadOk s (va + BitVec.ofNat 64 i)) :
    readPlan s va n = some (viewPlan s va n) := by
  have one (i : Nat) (hi : i < n) : readAt? s (va + BitVec.ofNat 64 i) (isAligned va n) =
      some ((readAt? s (va + BitVec.ofNat 64 i) (isAligned va n)).getD (0, none)) := by
    obtain ⟨_, _, _, _, h, -⟩ := readAt_of_view (hb i hi) (fun h => hu h i hi)
    rw [h]
    rfl
  have aux (xs : List Nat) (bound : ∀ i ∈ xs, i < n) :
      xs.mapM (fun i => readAt? s (va + BitVec.ofNat 64 i) (isAligned va n)) =
        some (xs.map fun i =>
          (readAt? s (va + BitVec.ofNat 64 i) (isAligned va n)).getD (0, none)) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.mapM_cons, one i (bound i List.mem_cons_self),
        ih (fun j hj => bound j (List.mem_cons_of_mem _ hj))]
      rfl
  exact aux _ (fun _ h => List.mem_range.mp h)

/-! ## P3: PlanOk -/

/-- No plan entry's leaf update writes an EL0-readable byte of the range. -/
theorem viewPlan_outside {s : State} {va : BitVec 64} {n : Nat} (hdis : ReadDescDisjoint s)
    (hr : ∀ i < n, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome)
    (hu : isAligned va n = false → ∀ i < n, UnalignedReadOk s (va + BitVec.ofNat 64 i))
    {x : BitVec 64} {pa : Nat} (hpa : el0ReadPA? s x = some pa) :
    ∀ q ∈ viewPlan s va n, UserView.OutsideLeafWrite q.2 pa := by
  intro q hq U hU j _
  obtain ⟨k, hk, rfl⟩ := viewPlan_mem hq
  obtain ⟨ck, pak, uk, hck, hrk, hok, -, -⟩ :=
    readAt_of_view (al := isAligned va n) (hr k hk) (fun h => hu h k hk)
  rw [hrk] at hU
  simp only [Option.getD_some] at hU
  subst hU
  have hin := readUpdate_in_reads ck (memOf s) _ _ hok
  exact fun h => hdis x _ ck pa hck hpa U.addr hin j (by omega) h.symm

/-- **P3.** The view plan meets `PlanOk`, and every planned byte is present when it is read. -/
theorem planOk_of_view {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    (hb : DataMemoryBacked s) (hdis : ReadDescDisjoint s) (A : DataLoadAcc acc)
    (hr : ∀ i < n, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome)
    (hu : isAligned va n = false → ∀ i < n, UnalignedReadOk s (va + BitVec.ofNat 64 i)) :
    ArchExport.Mem.Store.PlanOk s va acc n (viewPlan s va n) ∧
      ∀ (ee : Bool), ∀ i < n,
        ((planUpd ee (viewPlan s va n) s.mem (i + 1)).get?
          ((viewPlan s va n).getD i (0, none)).1).isSome := by
  have ent (i : Nat) (hi : i < n) :=
    readAt_of_view (al := isAligned va n) (hr i hi) (fun h => hu h i hi)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨k, hk, rfl⟩ := viewPlan_mem hq
    obtain ⟨_, pa, u, _, hrk, _, hm, _⟩ := ent k hk
    rw [hrk]
    exact hm
  · intro q hq
    obtain ⟨k, hk, rfl⟩ := viewPlan_mem hq
    obtain ⟨c, pa, u, hc, hrk, ho, _, _⟩ := ent k hk
    rw [hrk]
    obtain ⟨alt, halt, x, y, z, hout⟩ := okResult_alt ho
    have hpg := (hb.pageBacked _ c hc ⟨false, true, false, true⟩ rfl alt halt pa x y z hout).1
    show pa + 1 ≤ 2 ^ 56
    unfold pageBase at hpg
    omega
  · intro i _ c' hc' a ha j hj q hq
    rw [access_load A] at ha
    obtain ⟨k, hk, rfl⟩ := viewPlan_mem hq
    obtain ⟨ck, pa, u, hck, hrk, hok, _, _⟩ := ent k hk
    rw [hrk]
    exact hdis _ _ c' pa hc' (readPA_of hck hok) a ha j hj
  · intro ee i hi
    rw [viewPlan_getD hi]
    obtain ⟨c, pa, u, hc, hri, ho, _, hpres⟩ := ent i hi
    rw [hri]
    simp only [Option.getD_some]
    have out := viewPlan_outside hdis hr hu (readPA_of hc ho)
    have own : UserView.OutsideLeafWrite u pa :=
      out (pa, u) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, by rw [hri]; rfl⟩)
    rw [Std.ExtHashMap.get?_eq_getElem?, planUpd_get?_outside ee _ s.mem (i + 1) pa out]
    rw [Std.ExtHashMap.get?_eq_getElem?, applyUpdate_get?_keep c.ee s.mem u pa own] at hpres
    exact hpres


/-! ## P4: per-byte scope, and the assembly -/

omit hPR hTranslateInternalL2TopAddr hTranslateInternalL2TopFull hTranslateInternalL2TopFrame
    hTranslateInternalWpDet hTranslateInternalL2Loop hTranslateInternalL2Pre
    hTranslateInternalL2AFDB hTranslateInternalL2Igp hTranslateInternalL2S1Top
    hTranslateInternalL2Tail hFetchFetchTransport hFetchFetchControl hFetchFetchWord in
/-- **P4.** Every byte of the range is in scope with the configuration of its first byte. -/
theorem inScope_of_view {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    {c : Translate.Cfg} (hb : DataMemoryBacked s) (hk : AccScope acc) (hm : MachineScope s acc)
    (A : DataLoadAcc acc) (hc : cfgAt s va = some c) (hn : va.toNat + n ≤ 2 ^ 55) :
    ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c := by
  intro i hi
  have hcfg : cfgAt s (va + BitVec.ofNat 64 i) = some c := by
    rw [IsaWitness.ModelIface.Arch.S3Straddle.Facts.cfgAt_sameVARange (hMF := inferInstance) s va _
      (by rw [bit55_of (by rw [byte_toNat hn hi]; omega), bit55_of (by omega)])]
    exact hc
  refine ⟨hcfg, hk.el0, hk.nonsecure, hk.kind.imp id Or.inr, hk.plain, hm.s1on _ c hcfg,
    hm.execEL0, hm.aarch64, hm.aa64el0, hm.noA32, hm.curSS, hm.noSPE, hm.debugQuiet, ?_⟩
  intro a ha j hj
  obtain ⟨hmem, hmm⟩ := hb.walkBacked _ c hcfg (accessOf acc true) (by rw [access_load A]) a ha
    j hj
  refine ⟨hmem, ?_, ?_⟩ <;> intro h <;> simp [isMMIO, h] at hmm

/-- **`readReady_of_view`** (M1b B1b-2): `ReadReady` from view-level and configuration facts. -/
theorem readReady_of_view : ReadReadyOfView := by
  intro s va acc n pair hb M hdis A hk hm hr hu size pairSize ordered hn
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hb.cfg va)
  have scope := inScope_of_view hb hk hm A hc hn
  have scope0 : InScope s va acc c := by simpa using scope 0 (by omega)
  obtain ⟨ok, pres⟩ := planOk_of_view hb hdis A hr hu
  exact ⟨c, viewPlan s va n, scope0, A, M, size, pairSize, scope, readPlan_of_view hr hu, ok,
    pres c.ee, hb.littleEndian _, ordered, by omega, bit55_of (by omega)⟩

end

/-! ## Transport: the same registers and memory -/

section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
variable [hBE : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
variable [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
variable [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
variable [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]

omit hBE hSU hSP in
/-- `ReadDescDisjoint` depends on the registers and memory only. -/
theorem readDescDisjoint_congr {s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem)
    (h : ReadDescDisjoint s) : ReadDescDisjoint t := by
  have hcfg : ∀ x, cfgAt t x = cfgAt s x := fun x => hFT.cfgAt_regs_only s t x hr
  have hmem : memOf t = memOf s := by unfold memOf; rw [hm]
  intro x y c pa hc hpa a ha i hi
  rw [hcfg] at hc
  have hpa' : el0ReadPA? s x = some pa := by simpa only [el0ReadPA?, hcfg, hmem] using hpa
  rw [hmem] at ha
  exact h x y c pa hc hpa' a ha i hi

/-- **`readReady_congr`**: `ReadReady` depends on the registers and memory only (the decode
prefix and the access-descriptor draw change only the oracle state). -/
theorem readReady_congr {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    {pair : Bool} (hr : t.regs = s.regs) (hm : t.mem = s.mem)
    (h : Leak.ReadReady s va acc n pair) : Leak.ReadReady t va acc n pair := by
  obtain ⟨C, plan, I, A, M, size, pairSize, scope, planEq, ok, pres, little, ordered, wrap,
    b55⟩ := h
  have hcfg : ∀ x, cfgAt t x = cfgAt s x := fun x => hFT.cfgAt_regs_only s t x hr
  have hmem : memOf t = memOf s := by unfold memOf; rw [hm]
  have tr : ∀ {x : BitVec 64} {c : Translate.Cfg}, InScope s x acc c → InScope t x acc c :=
    fun hs => hSP.inScope_transport hs hr (by rw [hmem]) (fun y hy => by rwa [hm])
  have hplan : readPlan t va n = readPlan s va n := by
    simp only [readPlan, readAt?, hcfg, hmem]
  have endian (u : State) (hu : u.regs = s.regs) :
      runVal (ArmFull.Functions.BigEndian acc.acctype) u =
        some (LdstKit.BigEnd.bigEnd0 s.regs) := by
    have hp : LdstKit.BigEnd.bigEndPre u.regs := by
      rw [hu]; exact ⟨I.execEL0, I.aarch64, I.noA32, I.aa64el0⟩
    unfold runVal
    rw [hBE.bigEndian_run' _ (by rcases A.data with e | e <;> rw [e] <;> rfl) u hp, hu]
  refine ⟨C, plan, tr I, A, ⟨by rw [hr]; exact M.lse2, by rw [hr]; exact M.noMTE2,
    (hSP.runVal_regs (hSU.alignmentEnforced_det s I.execEL0) hr).trans M.noAlignCheck⟩,
    size, pairSize, fun i hi => tr (scope i hi), hplan.trans planEq, ?_, ?_,
    (endian t hr).trans ((endian s rfl).symm.trans little), ordered, wrap, b55⟩
  · obtain ⟨o1, o2, o3⟩ := ok
    refine ⟨o1, o2, fun i hi c' hc' => ?_⟩
    rw [hmem]
    exact o3 i hi c' (by rw [← hcfg]; exact hc')
  · simpa only [hm] using pres

end

/-! ## The Normal-memory bridge for `UnalignedReadOk` -/

/-- With a non-Device leaf the unaligned data read translates exactly as the aligned one: the
alignment flag only enters the Device alignment check. -/
theorem translate_unaligned_eq (c : Translate.Cfg) (m : PhysMem) (x : BitVec 64)
    (hn : ∀ (level a : Nat) (d : BitVec 64) (t : TablePerms),
      (translate c m ⟨false, true, false, true⟩ x).leaf = some (level, a, d, t) →
        (c.attrs ⟨false, true, false, true⟩ d.toNat).device = false) :
    translate c m ⟨false, true, false, false⟩ x = translate c m ⟨false, true, false, true⟩ x := by
  have hv : c.vaOutOfRange ⟨false, true, false, false⟩ x =
      c.vaOutOfRange ⟨false, true, false, true⟩ x := rfl
  have ha : ∀ dn, c.attrs ⟨false, true, false, false⟩ dn = c.attrs ⟨false, true, false, true⟩ dn :=
    fun _ => rfl
  unfold translate at hn ⊢
  rw [hv]
  simp only [ha]
  split
  · rfl
  · rename_i hif
    rw [ite_eq_right hif] at hn
    generalize c.walkFrom m x 4 c.startLevel c.tableBase0 {} = W at hn ⊢
    obtain ⟨reads, w⟩ := W
    cases w with
    | error e => rfl
    | ok q =>
      obtain ⟨level, a, d, t⟩ := q
      have hd := hn level a d t rfl
      simp only [hd, Bool.and_false, Bool.false_and]

/-- **The bridge**: an EL0-readable byte on a non-Device (Normal) leaf meets `UnalignedReadOk`. -/
theorem unalignedReadOk_of_normal {s : State} {x : BitVec 64}
    (hb : (el0ReadByte? s x).isSome) (hn : NormalLeaf s x) : UnalignedReadOk s x := by
  intro c hc
  rw [translate_unaligned_eq c (memOf s) x (hn c hc)]
  unfold el0ReadByte? at hb
  rw [hc] at hb
  cases ho : okResult (translate c (memOf s) ⟨false, true, false, true⟩ x) with
  | none => simp [ho] at hb
  | some _ => rfl

end CertiFFI.Card.Rules.Release.Export.ReadReadyView
