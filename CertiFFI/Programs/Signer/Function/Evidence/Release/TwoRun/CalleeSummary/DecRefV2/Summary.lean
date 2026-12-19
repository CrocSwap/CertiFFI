/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Trajectory
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Site
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Words
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs

/-!
# `DecRefV2.Summary`: the K (`lean_dec_ref_cold` + `mi_free`) `CalleeSummary.Summary` on `d69f2a75` (D2609 K)

Defines `Region`, `EntryFetch`, `Pre`, `Post`, `Footprint`, and `summary b : Summary` for the
46-step Local fast path of `lean_dec_ref_cold` (`decEntry`) + `mi_free` (`mfEntry`):
- `Pre b`: machine facts + Local fast-path guards only (`e.Ok ∧ Inv e s 0 s`, EL0, `EntryFetch`);
  no `HeapAt` or `Ready` premises (`Ready` stays in `Hyp`, `EntryFacts` derived from `Pre`).
- `Post b`: exact 3 `mi_free` heap stores (`pg+24 := a`, `a := head`, `pg+16 := used - 1`) in
  `el0ReadByte? (seeReset t)` retaining initial `pg`/`a` identifiers across state (ABI/Sys/Mem
  frames and `Resumes` are part of `CalleeSummary.Holds`).
-/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.Export.CalleeSummary
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Ent (le)
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

/-- The PCs the 46-step Local fast path visits at load base `b`. -/
def Region (b pc : BitVec 64) : Prop :=
  ∃ k < fastLen, pc = b + pcOf (idx k)

/-- The entry word's fetch translation is in scope at `seeReset s`. -/
def EntryFetch (s : State) : Prop :=
  ∃ (c : IsaWitness.Std.Translate.Cfg) (acc : AccessDescriptor),
    IsaWitness.Std.UserView.ifetchAcc (seeReset s) = some acc ∧
    IsaWitness.Std.Translate.InScope (seeReset s) (seeReset s).regs._PC acc c ∧ c.oaBits < 56

/-- Machine fast-path precondition at load base `b` (no `HeapAt` or `Ready` premise). -/
def Pre (b : BitVec 64) (s : State) : Prop :=
  s.regs.PSTATE.EL = 0#2 ∧ EntryFetch s ∧
    ∃ e : Ent, e.b = b ∧ e.Ok ∧ e.RetOk ∧ Inv e s 0 s

/-- Exact postcondition: the 3 `mi_free` heap stores (`pg+24 := a`, `a := head`, `pg+16 := used-1`)
as EL0-visible read bytes plus low-128 SIMD/FP (`D8`–`D15`) preservation, retaining the initial
`e.pg` and `e.a` identifiers across state. -/
def Post (b : BitVec 64) (s t : State) : Prop :=
  ∃ e : Ent, e.b = b ∧ e.Ok ∧ e.RetOk ∧ Inv e s 0 s ∧
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
    (∀ j < 8, el0ReadByte? (seeReset t) ((e.pg + 24#64) + BitVec.ofNat 64 j) = some (le e.a j)) ∧
    (∀ j < 8, el0ReadByte? (seeReset t) (e.a + BitVec.ofNat 64 j) = some (le e.head j)) ∧
    (∀ j < 4, el0ReadByte? (seeReset t) ((e.pg + 16#64) + BitVec.ofNat 64 j) = some (le (e.used - 1#32) j))

/-- The EL0 virtual bytes the 46-step Local fast path may modify (64B stack frame + 3 heap stores). -/
def Footprint (b : BitVec 64) (s : State) (x : BitVec 64) : Prop :=
  ∃ e : Ent, e.b = b ∧ e.Ok ∧ e.RetOk ∧ Inv e s 0 s ∧ e.foot x

/-- **The v2 `lean_dec_ref_cold` Local fast-path `CalleeSummary.Summary`** at load base `b`. -/
def summary (b : BitVec 64) : Summary where
  entry := b + decEntry
  words := words
  Site := Site
  Region := Region b
  Pre := Pre b
  fuel := fun _ => fastLen
  Post := Post b
  Footprint := Footprint b

/-- Entry PC belongs to `Region b`. -/
theorem entry_mem_region (b : BitVec 64) : Region b (b + decEntry) := by
  refine ⟨0, by decide, ?_⟩
  simp [idx, pcOf]

/-- Post-state `Inv e s0 46 t` immediately implies `Post b s0 t` (connecting `post_stores_readback`
to `el0ReadByte? (seeReset t)` via `Inv.view` on untagged low VAs, plus `vlow`). -/
theorem post_of_inv46 {b : BitVec 64} {e : Ent} {s0 t : State}
    (hb : e.b = b) (hok : e.Ok) (hro : e.RetOk) (hInv0 : Inv e s0 0 s0) (hInv46 : Inv e s0 46 t) :
    Post b s0 t := by
  obtain ⟨hpg24, ha, hpg16⟩ := e.post_stores_readback hok
  have haLo := hok.aLo
  have hpgLo := hok.pgLo
  refine ⟨e, hb, hok, hro, hInv0, hInv46.vlow, ?_, ?_, ?_⟩
  · intro j hj
    have hu : KitMem.Untagged ((e.pg + 24#64) + BitVec.ofNat 64 j) := by
      unfold KitMem.Untagged; bv_omega
    rw [hInv46.view _ hu]
    exact hpg24 j (by omega)
  · intro j hj
    have hu : KitMem.Untagged (e.a + BitVec.ofNat 64 j) := by
      unfold KitMem.Untagged; bv_omega
    rw [hInv46.view _ hu]
    exact ha j (by omega)
  · intro j hj
    have hu : KitMem.Untagged ((e.pg + 16#64) + BitVec.ofNat 64 j) := by
      unfold KitMem.Untagged; bv_omega
    rw [hInv46.view _ hu]
    exact hpg16 j (by omega)

/-- Post-state `Inv e s0 46 t` immediately implies `AbiFrame s0 t` (given `t.regs.PSTATE.EL = 0#2`). -/
theorem abiFrame_of_inv46 {e : Ent} {s0 t : State}
    (hInv0 : Inv e s0 0 s0) (hInv46 : Inv e s0 46 t) (hel : t.regs.PSTATE.EL = 0#2) :
    AbiFrame s0 t := by
  refine ⟨?_, ?_, hel⟩
  · intro i hi h19
    rw [hInv46.gpr, hInv0.gpr]
    exact e.gAt_46_abi i hi h19
  · rw [hInv46.sp, hInv0.sp]
    rfl


/-! ## Entry Determinacy (`Ent.det_of_inv0`)

Every witness field (`g0`, `sp`, `a`, `l1`, `l2`, `pg`, `head`, `used`, `hi`, `own`, `tls`) is
uniquely determined by `(b, s)` whenever `e.b = b ∧ e.Ok ∧ Inv e s 0 s`. Consequently `Footprint`
and `Post` are deterministic for callers regardless of which witness `e` is chosen. -/

private theorem mapSlot_bound : mapSlot.toNat + 8 ≤ mapLimit := by decide

private theorem le_inj {n : Nat} {x y : BitVec (8 * n)} (h : ∀ j < n, le x j = le y j) :
    x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj := congrArg (fun b => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  simp only [le, BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true,
    Bool.true_and, show 8 * (i / 8) + i % 8 = i by omega] at hj
  exact hj

private theorem le64_inj {x y : BitVec 64} (h : ∀ j < 8, le x j = le y j) : x = y :=
  le_inj (n := 8) h

private theorem le32_inj {x y : BitVec 32} (h : ∀ j < 4, le x j = le y j) : x = y :=
  le_inj (n := 4) h

private theorem wr_congr {v1 v2 : BitVec 64 → Option (BitVec 8)} {base : BitVec 64} {n : Nat}
    {f : Nat → BitVec 8} {q : BitVec 64} (hv : v1 q = v2 q) :
    Push.Ent.wr v1 base n f q = Push.Ent.wr v2 base n f q := by
  simp only [Push.Ent.wr]
  split
  · rfl
  · exact hv

private theorem stepView_congr_lt33 {e1 e2 : Ent} {k : Nat} (hk : k < 33)
    (hg0 : e1.g0 = e2.g0) (hsp : e1.sp = e2.sp)
    {v1 v2 : BitVec 64 → Option (BitVec 8)} {q : BitVec 64} (hv : v1 q = v2 q) :
    e1.stepView k v1 q = e2.stepView k v2 q := by
  have hspF : e1.spF = e2.spF := by simp [Ent.spF, hsp]
  match k with
  | 0 => simp only [Ent.stepView, hg0, hspF]; exact wr_congr hv
  | 1 => simp only [Ent.stepView, hg0, hspF]; exact wr_congr hv
  | 2 => simp only [Ent.stepView, hg0, hspF]; exact wr_congr hv
  | 3 => simp only [Ent.stepView, hg0, hspF]; exact wr_congr hv
  | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 => exact hv
  | k + 33 => omega

private theorem viewAt_congr_le33 {e1 e2 : Ent} (hg0 : e1.g0 = e2.g0) (hsp : e1.sp = e2.sp)
    {q : BitVec 64} (hV : e1.V q = e2.V q) :
    ∀ k ≤ 33, e1.viewAt k q = e2.viewAt k q
  | 0, _ => hV
  | k + 1, hk => stepView_congr_lt33 (by omega) hg0 hsp (viewAt_congr_le33 hg0 hsp hV k (by omega))

/-- Uniqueness of all observed witness fields (`g0`, `sp`, `l1`, `l2`, `pg`, `head`, `used`,
`hi`, `own`, `tls`) from `e.b = b ∧ e.Ok ∧ Inv e s 0 s`. -/
theorem Ent.det_of_inv0 {b : BitVec 64} {e1 e2 : Ent} {s : State}
    (hb1 : e1.b = b) (hok1 : e1.Ok) (hi1 : Inv e1 s 0 s)
    (hb2 : e2.b = b) (hok2 : e2.Ok) (hi2 : Inv e2 s 0 s) :
    e1.g0 = e2.g0 ∧ e1.sp = e2.sp ∧ e1.l1 = e2.l1 ∧ e1.l2 = e2.l2 ∧
    e1.pg = e2.pg ∧ e1.head = e2.head ∧ e1.used = e2.used ∧
    e1.hi = e2.hi ∧ e1.own = e2.own ∧ e1.tls = e2.tls := by
  have hg0 : e1.g0 = e2.g0 := hi1.gpr.symm.trans hi2.gpr
  have hsp : e1.sp = e2.sp := hi1.sp.symm.trans hi2.sp
  have htls : e1.tls = e2.tls := hi1.tls.symm.trans hi2.tls
  have ha : e1.a = e2.a := by simp [Ent.a, hg0]
  have hview : ∀ k ≤ 33, ∀ q : BitVec 64, KitMem.Untagged q → e1.viewAt k q = e2.viewAt k q := by
    intro k hk q hq
    exact viewAt_congr_le33 hg0 hsp ((hi1.view q hq).symm.trans (hi2.view q hq)) k hk
  have hl1 : e1.l1 = e2.l1 := le64_inj fun j hj => by
    have h1 := hok1.mapR j hj; have h2 := hok2.mapR j hj
    have hu : KitMem.Untagged ((e1.b + mapSlot) + BitVec.ofNat 64 j) := by
      have hbLo := hok1.bLo; have hm := mapSlot_bound
      unfold KitMem.Untagged; bv_omega
    have heq := hview 21 (by omega) _ hu
    have hbe : e1.b = e2.b := hb1.trans hb2.symm
    rw [← hbe] at h2
    exact Option.some.inj (h1.symm.trans (heq.trans h2))
  have hl1S : e1.l1Slot = e2.l1Slot := by simp [Ent.l1Slot, hl1, ha]
  have hl2 : e1.l2 = e2.l2 := le64_inj fun j hj => by
    have h1 := hok1.l1R j hj; have h2 := hok2.l1R j hj
    have hu : KitMem.Untagged (e1.l1Slot + BitVec.ofNat 64 j) := by
      have h := hok1.l1Lo; unfold KitMem.Untagged; bv_omega
    have heq := hview 24 (by omega) _ hu
    rw [← hl1S] at h2
    exact Option.some.inj (h1.symm.trans (heq.trans h2))
  have hl2S : e1.l2Slot = e2.l2Slot := by simp [Ent.l2Slot, hl2, ha]
  have hpg : e1.pg = e2.pg := le64_inj fun j hj => by
    have h1 := hok1.l2R j hj; have h2 := hok2.l2R j hj
    have hu : KitMem.Untagged (e1.l2Slot + BitVec.ofNat 64 j) := by
      have h := hok1.l2Lo; unfold KitMem.Untagged; bv_omega
    have heq := hview 25 (by omega) _ hu
    rw [← hl2S] at h2
    exact Option.some.inj (h1.symm.trans (heq.trans h2))
  have hhead : e1.head = e2.head := le64_inj fun j hj => by
    have h1 := hok1.headR j hj; have h2 := hok2.headR j hj
    have hu : KitMem.Untagged ((e1.pg + 24#64) + BitVec.ofNat 64 j) := by
      have h := hok1.pgLo; unfold KitMem.Untagged; bv_omega
    have heq := hview 31 (by omega) _ hu
    rw [← hpg] at h2
    exact Option.some.inj (h1.symm.trans (heq.trans h2))
  have hused : e1.used = e2.used := le32_inj fun j hj => by
    have h1 := hok1.usedR j hj; have h2 := hok2.usedR j hj
    have hu : KitMem.Untagged ((e1.pg + 16#64) + BitVec.ofNat 64 j) := by
      have h := hok1.pgLo; unfold KitMem.Untagged; bv_omega
    have heq := hview 32 (by omega) _ hu
    rw [← hpg] at h2
    exact Option.some.inj (h1.symm.trans (heq.trans h2))
  have hhi : e1.hi = e2.hi := le32_inj fun j hj => by
    have h1 := hok1.hiR j hj; have h2 := hok2.hiR j hj
    have hu : KitMem.Untagged ((e1.a + 4#64) + BitVec.ofNat 64 j) := by
      have h := hok1.aLo; unfold KitMem.Untagged; bv_omega
    have heq := hview 10 (by omega) _ hu
    rw [← ha] at h2
    exact Option.some.inj (h1.symm.trans (heq.trans h2))
  have hown : e1.own = e2.own := le64_inj fun j hj => by
    have h1 := hok1.ownR j hj; have h2 := hok2.ownR j hj
    have hu : KitMem.Untagged (e1.pg + BitVec.ofNat 64 j) := by
      have h := hok1.pgLo; unfold KitMem.Untagged; bv_omega
    have heq := hview 27 (by omega) _ hu
    rw [← hpg] at h2
    exact Option.some.inj (h1.symm.trans (heq.trans h2))
  exact ⟨hg0, hsp, hl1, hl2, hpg, hhead, hused, hhi, hown, htls⟩

/-- Any fixed valid witness `e` uniquely determines `Footprint b s`. -/
theorem footprint_iff_of_ent {b : BitVec 64} {e : Ent} {s : State}
    (hb : e.b = b) (hok : e.Ok) (hro : e.RetOk) (hInv : Inv e s 0 s) (x : BitVec 64) :
    Footprint b s x ↔ e.foot x := by
  constructor
  · rintro ⟨e', hb', hok', _, hInv', hx⟩
    obtain ⟨hg0, hsp, _, _, hpg, _, _, _, _, _⟩ := Ent.det_of_inv0 hb hok hInv hb' hok' hInv'
    have ha : e'.a = e.a := by simp [Ent.a, hg0]
    have hspF : e'.spF = e.spF := by simp [Ent.spF, hsp]
    simpa [Ent.foot, Ent.stores, ha, hspF, hpg] using hx
  · intro hx
    exact ⟨e, hb, hok, hro, hInv, hx⟩

/-- Any fixed valid witness `e` uniquely determines the post-state readbacks from `Post b s t`. -/
theorem post_readback_of_ent {b : BitVec 64} {e : Ent} {s t : State}
    (hb : e.b = b) (hok : e.Ok) (hInv : Inv e s 0 s) (hp : Post b s t) :
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
    (∀ j < 8, el0ReadByte? (seeReset t) ((e.pg + 24#64) + BitVec.ofNat 64 j) = some (le e.a j)) ∧
    (∀ j < 8, el0ReadByte? (seeReset t) (e.a + BitVec.ofNat 64 j) = some (le e.head j)) ∧
    (∀ j < 4, el0ReadByte? (seeReset t) ((e.pg + 16#64) + BitVec.ofNat 64 j) = some (le (e.used - 1#32) j)) := by
  obtain ⟨e', hb', hok', _, hInv', hv, h1, h2, h3⟩ := hp
  obtain ⟨hg0, _, _, _, hpg, hhead, hused, _, _, _⟩ := Ent.det_of_inv0 hb hok hInv hb' hok' hInv'
  have ha : e'.a = e.a := by simp [Ent.a, hg0]
  rw [hpg, ← ha, hhead, hused]
  exact ⟨hv, h1, h2, h3⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
