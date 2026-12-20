/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeSites
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocWrap
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.Words

/-! D2712. The direct free as a walk table: its 30 rows are the entry record's trajectory with the
branch flags as the row test, every admitted entry state starts the walk at row 0, and a returned
walk with its last row gives the contract's conclusion. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.CalleeSummary (AbiFrame SysFrame Resumes)
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Walk
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch

/-- The direct free's rows. -/
@[expose] def freeTable (e : FreeObj.Ent) : Table where
  len := 30
  pc := e.pcAt
  word := FreeObj.words
  gpr := e.gAt
  sp := e.spAt
  view := e.viewAt
  region := freeRegion e
  writes := e.foot
  ret := e.g0[30]
  test := FreeObj.Conds

/-- A path word lies in one of the two code images. -/
theorem pathWord (e : FreeObj.Ent) {k : Nat} (hk : k < 30) :
    (e.pcAt k = e.b + FreeObj.foEntry + BitVec.ofNat 64 (4 * FreeObj.idx k) ∧
      4 * FreeObj.idx k + 3 < FreeObj.foLen ∧
      codeWord (FreeObj.foImg (4 * FreeObj.idx k)) (FreeObj.foImg (4 * FreeObj.idx k + 1))
        (FreeObj.foImg (4 * FreeObj.idx k + 2)) (FreeObj.foImg (4 * FreeObj.idx k + 3)) =
        FreeObj.words k) ∨
    (e.pcAt k = e.b + FreeObj.mfEntry + BitVec.ofNat 64 (4 * (FreeObj.idx k - 100)) ∧
      4 * (FreeObj.idx k - 100) + 3 < FreeObj.mfLen ∧
      codeWord (FreeObj.mfImg (4 * (FreeObj.idx k - 100)))
        (FreeObj.mfImg (4 * (FreeObj.idx k - 100) + 1))
        (FreeObj.mfImg (4 * (FreeObj.idx k - 100) + 2))
        (FreeObj.mfImg (4 * (FreeObj.idx k - 100) + 3)) = FreeObj.words k) := by
  have hk' : k < FreeObj.fastLen := hk
  rcases FreeObj.region k hk' with ⟨h100, hl, hw⟩ | ⟨h100, hl, hw⟩
  · exact .inl ⟨by simp only [FreeObj.Ent.pcAt, hk', ↓reduceIte, FreeObj.pcOf, h100,
      BitVec.add_assoc], hl, hw⟩
  · have hn : ¬ FreeObj.idx k < 100 := by omega
    exact .inr ⟨by simp only [FreeObj.Ent.pcAt, hk', ↓reduceIte, FreeObj.pcOf, hn,
      BitVec.add_assoc], hl, hw⟩

/-- Every store byte of the direct free is untagged. -/
theorem freeFootUntagged {e : FreeObj.Ent} (ok : e.Ok) {v : BitVec 64} (h : e.foot v) :
    KitMem.Untagged v := by
  obtain ⟨r, hr, j, hj, rfl⟩ := h
  have al := ok.aLo
  have pl := ok.pgLo
  unfold KitMem.Untagged
  simp only [FreeObj.Ent.stores, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> dsimp only at hj ⊢ <;> bv_omega

variable {r : LaunchRecord} {P : VA → Prop} {e : FreeObj.Ent} {k : LinuxK} {s t : State}

theorem XF.fetch (x : XF r P e k s) {i : Nat} (hi : i < 30) :
    FetchAt s (e.pcAt i) (FreeObj.words i) := by
  obtain ⟨_, _, _, _, _, _, _, _, al⟩ := FreeObj.pcAt_code x.ok x.entry i hi
  rcases pathWord e hi with ⟨hp, hl, hw⟩ | ⟨hp, hl, hw⟩
  · rw [hp] at al ⊢
    exact ⟨al, FreeObj.fo_static i hi, _,
      codeSlice x.entry.codeFo (k := 4 * FreeObj.idx i) (by omega), hw⟩
  · rw [hp] at al ⊢
    exact ⟨al, FreeObj.fo_static i hi, _,
      codeSlice x.entry.codeMf (k := 4 * (FreeObj.idx i - 100)) (by omega), hw⟩

theorem XF.valid (x : XF r P e k s) : (freeTable e).Valid where
  region := fun i hi => ⟨i, hi, by
    have hi' : i < FreeObj.fastLen := hi
    show e.pcAt i = _
    unfold FreeObj.Ent.pcAt
    rw [ite_eq_left hi']⟩
  miss := by
    intro i hi h
    have hi' : i < FreeObj.fastLen := hi
    refine x.link.2.2.1 ⟨i, hi', ?_⟩
    rw [← show e.pcAt i = e.g0[30] from h]
    simp only [FreeObj.Ent.pcAt, hi', ↓reduceIte]
  low := by
    intro i hi
    have hb := x.ok.bLo
    show (e.pcAt i).toNat + 4 ≤ 2 ^ 55
    rcases pathWord e hi with ⟨hp, hl, _⟩ | ⟨hp, hl, _⟩
    · rw [hp, FreeObj.fo_toNat x.ok _ (by omega)]
      have : FreeObj.foLen = 116 := rfl
      omega
    · rw [hp, FreeObj.mf_toNat x.ok _ (by omega)]
      have : FreeObj.mfLen = 84 := rfl
      omega
  clear := by
    intro i hi j hj
    show ¬ KitMem.TagClosed e.foot (e.pcAt i + BitVec.ofNat 64 j)
    rcases pathWord e hi with ⟨hp, hl, _⟩ | ⟨hp, hl, _⟩
    · have a : e.pcAt i + BitVec.ofNat 64 j =
          e.b + FreeObj.foEntry + BitVec.ofNat 64 (4 * FreeObj.idx i + j) := by
        rw [hp]; bv_omega
      rw [a]
      exact Table.clearOfUntagged (fun v hv => freeFootUntagged x.ok hv)
        (FreeObj.codeFo_untagged x.ok _ (by omega)) (x.ok.codeFo _ (by omega))
    · have a : e.pcAt i + BitVec.ofNat 64 j =
          e.b + FreeObj.mfEntry + BitVec.ofNat 64 (4 * (FreeObj.idx i - 100) + j) := by
        rw [hp]; bv_omega
      rw [a]
      exact Table.clearOfUntagged (fun v hv => freeFootUntagged x.ok hv)
        (FreeObj.codeMf_untagged x.ok _ (by omega)) (x.ok.codeMf _ (by omega))

/-- Every admitted entry state is at row 0. -/
theorem XF.start (x : XF r P e k s) : (freeTable e).At s 0 s := by
  have pc : s.regs._PC = e.pcAt 0 := by
    rw [x.pc]
    simp [FreeObj.Ent.pcAt, FreeObj.pcOf, FreeObj.idx]
  have gpr : s.regs.gpr = e.gAt 0 := x.entry.gpr
  have sp : s.regs.SP_EL0 = e.spAt 0 := x.entry.sp
  have view : ∀ q, KitMem.Untagged q → el0ReadByte? (seeReset s) q = e.viewAt 0 q := x.entry.view
  have conds : FreeObj.Conds 0 s := x.entry.conds
  have first : FetchAt s (e.pcAt 0) (FreeObj.words 0) := x.fetch (Nat.zero_lt_succ 29)
  have ready := x.system.ready x.env.level x.env.pending pc first
  have row : (freeTable e).Row 0 s := ⟨pc, gpr, sp, view, conds⟩
  exact Table.entry row ready x.system.small x.system.btype x.entry.rdd (fun j hj => x.fetch hj)

/-- Every store has its access at the entry. -/
theorem XF.store (x : XF r P e k s) {b : VA} {n : Nat} (h : (b, n) ∈ e.stores) :
    StoreAccess s b n := by
  refine ⟨x.entry.wna _ h, x.entry.wr _ h, ?_⟩
  have al := x.ok.aLo
  have pl := x.ok.pgLo
  simp only [FreeObj.Ent.stores, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> bv_omega

/-- Every load byte has a normal leaf at the entry. -/
theorem XF.leaf (x : XF r P e k s) {b : VA} {n : Nat} (h : (b, n) ∈ e.loads) :
    ∀ i < n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s)
      (b + BitVec.ofNat 64 i) := x.entry.nl _ h

/-- The return site of an admitted entry. -/
theorem XF.site (x : XF r P e k s) : (freeTable e).ReturnSite s where
  lr := show e.g0[30] = s.regs.gpr[30] by rw [x.entry.gpr]; rfl
  aligned := x.link.1
  low := x.link.2.1
  clear := by
    intro j hj
    have lo : e.g0[30].toNat + 4 ≤ 2 ^ 55 := x.link.2.1
    show ¬ KitMem.TagClosed e.foot (e.g0[30] + BitVec.ofNat 64 j)
    exact Table.clearOfUntagged (fun v hv => freeFootUntagged x.ok hv)
      (by unfold KitMem.Untagged; bv_omega) (x.link.2.2.2 j hj)

/-- D2712 (a) for the direct free, from a returned walk and its last row. -/
theorem XF.returned (x : XF r P e k s) (ret : (freeTable e).Returned s t)
    (gpr : t.regs.gpr = e.gAt 30) (sp : t.regs.SP_EL0 = e.spAt 30)
    (view : ∀ q, KitMem.Untagged q → el0ReadByte? (seeReset t) q = e.viewAt 30 q) :
    confined r.main FreeObj.fastLen e.g0[30] (freeRegion e) (fun _ => e.foot)
      (freePost r e k s) k s := by
  obtain ⟨xs, ks, os, path, len, each, writes⟩ := ret.run.bounded r.main k
  have abi : AbiFrame s t := by
    refine ⟨fun i h hi => ?_, ?_, ret.el⟩
    · rw [gpr, x.entry.gpr]; exact FreeSite.saved e i h hi
    · rw [sp, x.entry.sp]; rfl
  have fr := ret.run.frame
  refine ⟨xs, ks, os, t, path, Nat.le_of_eq len, ⟨ret.el, ret.pc⟩,
    fun st mem => ⟨fun h => (each st mem).1 h.2, (each st mem).2⟩, ?_, writes⟩
  refine ⟨view, ⟨abi, ret.run.sys, ret.bt, ret.quiet, ret.resumes, ret.run.vec, ret.run.extra,
    ret.run.walk, ?_⟩, cardFrame x.env.level abi ret.run.extra fr⟩
  intro q lo out
  rw [SvebM1b.el0_seeReset, SvebM1b.el0_seeReset]
  exact fr q lo out

/-- The contract follows from a returned walk with its last row at every admitted entry. -/
theorem freeObjProgress_of
    (walk : ∀ (r : LaunchRecord) (P : VA → Prop) (e : FreeObj.Ent) (k : LinuxK) (s : State),
      XF r P e k s → ∃ t, (freeTable e).Returned s t ∧ (freeTable e).Row 30 t) :
    FreeObjProgress := by
  intro r P e k s x
  obtain ⟨t, ret, row⟩ := walk r P e k s x
  exact x.returned ret row.gpr row.sp row.view

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
