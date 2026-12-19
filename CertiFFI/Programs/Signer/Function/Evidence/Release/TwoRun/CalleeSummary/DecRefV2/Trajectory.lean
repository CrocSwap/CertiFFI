/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Code
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Inv
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.TraceInv
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsCycle
public import CertiFFI.Card.Rules.Release.Export.KitMem

/-!
# `DecRefV2.Trajectory`: 46-step Local fast-path trajectory, `Ent.Ok`, `Conds` & `Inv` (D2609 K)

Complete machine trajectory for `lean_dec_ref_cold` + `mi_free` on the released v2 image
(46 steps: 18 pre-`mi_free` + 21 `mi_free` + 7 epilogue), with zero tracked image literals:
- exact `gAt`, `spAt`, `pcAt`, `viewAt`;
- `Ent.Ok` (machine facts + Local fast-path guards only; no `HeapAt`);
- `Conds` (flag conditions at `b.eq` 7, `b.hi` 13, `b.ne` 30, `b.eq` 37 + carried `36`);
- `Inv` (matching `FreeObj.Inv` over `decImg` and `mfImg`, with 64-byte stack frame
  `[sp - 64, sp)` + 3 heap stores `[pg + 24, pg + 32)`, `[a, a + 8)`, `[pg + 16, pg + 20)`);
- exact epilogue ABI restoration (`gAt_46_abi`, `spAt_46`) and post-store readback
  (`post_stores_readback`).
-/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Ent (wr le)
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
set_option autoImplicit false

/-- Link address of path word `i` (`i < 100`: `lean_dec_ref_cold`; `100 + j`: `mi_free`). -/
def pcOf (i : Nat) : BitVec 64 :=
  if i < 100 then decEntry + BitVec.ofNat 64 (4 * i) else mfEntry + BitVec.ofNat 64 (4 * (i - 100))

/-- Entry data for the 46-step Local fast path of `lean_dec_ref_cold`. -/
structure Ent where
  /-- Load base (4 KiB-aligned; `0` for link addresses). -/
  b : BitVec 64
  /-- Entry GPRs (`X0` = object, `X30` = caller's return address, `X19..X29` callee-saved). -/
  g0 : Vector (BitVec 64) 31
  /-- Entry `SP_EL0` (16-byte aligned; frame is `[sp - 64, sp)`). -/
  sp : BitVec 64
  /-- Object header upper 32-bit word (`[X0 + 4]`: `m_cs_sz`, `m_other`, `m_tag`). -/
  hi : BitVec 32
  /-- 2-level `_mi_page_map` reads: L1 pointer (`[b + mapSlot]`), L2 pointer, `mi_page_t *pg`. -/
  l1 : BitVec 64
  l2 : BitVec 64
  pg : BitVec 64
  /-- `mi_free` page fields: `pg->xthread_id`, `TPIDR_EL0`, `pg->local_free`, `pg->used`. -/
  own : BitVec 64
  tls : BitVec 64
  head : BitVec 64
  used : BitVec 32
  /-- Entry EL0 byte view. -/
  V : BitVec 64 → Option (BitVec 8)

namespace Ent
variable (e : Ent)

/-- The target object address (`X0` at entry). -/
abbrev a : BitVec 64 := e.g0[0]

/-- The 64-byte stack frame base (`sp - 64`). -/
abbrev spF : BitVec 64 := e.sp - 64#64

/-- L1 and L2 page-map slot addresses. -/
abbrev l1Slot : BitVec 64 := e.l1 + ((e.a >>> 26) &&& 0x3ffffffff8#64)
abbrev l2Slot : BitVec 64 := e.l2 + (((e.a >>> 16) &&& 0x1fff#64) <<< 3)

/-- PC at the start of trace step `k` (`k = 46` is the caller's return address `X30`). -/
def pcAt (k : Nat) : BitVec 64 :=
  if k < fastLen then e.b + pcOf (idx k) else e.g0[30]

/-- `SP_EL0` at the start of trace step `k`. -/
def spAt (k : Nat) : BitVec 64 :=
  if 1 ≤ k ∧ k ≤ 44 then e.spF else e.sp

/-- GPR update performed by trace step `k`. -/
def stepG (k : Nat) (g : Vector (BitVec 64) 31) : Vector (BitVec 64) 31 :=
  match k with
  | 4  => g.setIfInBounds 29 e.spF
  | 5  => g.setIfInBounds 8 1#64
  | 8  => g.setIfInBounds 19 0#64
  | 9  => g.setIfInBounds 21 0xa0000000#64
  | 10 => g.setIfInBounds 8 (e.hi.setWidth 64)
  | 11 => g.setIfInBounds 9 ((e.hi >>> 26).setWidth 64)
  | 14 => g.setIfInBounds 8 ((e.hi.setWidth 64) >>> 13)
  | 15 => g.setIfInBounds 22 (((e.hi.setWidth 64) >>> 13) &&& 0x7f8#64)
  | 17 => g.setIfInBounds 30 (e.b + decEntry + BitVec.ofNat 64 (4 * 67))
  | 18 => g.setIfInBounds 8 (e.b + mapPage)
  | 19 => g.setIfInBounds 9 (e.a >>> 26)
  | 20 => g.setIfInBounds 10 ((e.a >>> 16) &&& 0x1fff#64)
  | 21 => g.setIfInBounds 8 e.l1
  | 22 => g.setIfInBounds 1 e.a
  | 23 => g.setIfInBounds 9 ((e.a >>> 26) &&& 0x3ffffffff8#64)
  | 24 => g.setIfInBounds 8 e.l2
  | 25 => g.setIfInBounds 0 e.pg
  | 27 => g.setIfInBounds 8 e.own
  | 28 => g.setIfInBounds 9 e.tls
  | 31 => g.setIfInBounds 8 e.head
  | 32 => g.setIfInBounds 9 (e.used.setWidth 64)
  | 35 => g.setIfInBounds 8 ((e.used - 1#32).setWidth 64)
  | 39 => g.setIfInBounds 0 0#64
  | 41 => (g.setIfInBounds 20 e.g0[20]).setIfInBounds 19 e.g0[19]
  | 42 => (g.setIfInBounds 22 e.g0[22]).setIfInBounds 21 e.g0[21]
  | 43 => (g.setIfInBounds 24 e.g0[24]).setIfInBounds 23 e.g0[23]
  | 44 => (g.setIfInBounds 29 e.g0[29]).setIfInBounds 30 e.g0[30]
  | _  => g

/-- GPRs at the start of trace step `k`. -/
def gAt (e : Ent) : Nat → Vector (BitVec 64) 31
  | 0 => e.g0
  | k + 1 => e.stepG k (gAt e k)

/-- Byte-view update performed by trace step `k`. -/
def stepView (e : Ent) (k : Nat) (v : BitVec 64 → Option (BitVec 8)) : BitVec 64 → Option (BitVec 8) :=
  match k with
  | 0  => wr v e.spF 16 (le (e.g0[30] ++ e.g0[29]))
  | 1  => wr v (e.spF + 16#64) 16 (le (e.g0[23] ++ e.g0[24]))
  | 2  => wr v (e.spF + 32#64) 16 (le (e.g0[21] ++ e.g0[22]))
  | 3  => wr v (e.spF + 48#64) 16 (le (e.g0[19] ++ e.g0[20]))
  | 33 => wr v (e.pg + 24#64) 8 (le e.a)
  | 34 => wr v e.a 8 (le e.head)
  | 36 => wr v (e.pg + 16#64) 4 (le (e.used - 1#32))
  | _  => v

/-- Byte-view at the start of trace step `k`. -/
def viewAt (e : Ent) : Nat → BitVec 64 → Option (BitVec 8)
  | 0 => e.V
  | k + 1 => stepView e k (viewAt e k)

/-- All 7 store spans of the Local fast path (4 stack-frame `stp`s + 3 `mi_free` heap `str`s). -/
def stores : List (BitVec 64 × Nat) :=
  [(e.spF, 16), (e.spF + 16#64, 16), (e.spF + 32#64, 16), (e.spF + 48#64, 16),
   (e.pg + 24#64, 8), (e.a, 8), (e.pg + 16#64, 4)]

/-- All 12 load spans of the Local fast path (8 header/map/page loads + 4 epilogue `ldp`s). -/
def loads : List (BitVec 64 × Nat) :=
  [(e.a, 4), (e.a + 4#64, 4), (e.b + mapSlot, 8), (e.l1Slot, 8), (e.l2Slot, 8),
   (e.pg, 8), (e.pg + 24#64, 8), (e.pg + 16#64, 4),
   (e.spF + 48#64, 16), (e.spF + 32#64, 16), (e.spF + 16#64, 16), (e.spF, 16)]

/-- Exact footprint (`x` lies in one of the 7 store spans). -/
def foot (x : BitVec 64) : Prop := ∃ r ∈ e.stores, InFootX r.1 r.2 x

/-- Exact byte-view read at step `k`. -/
def Reads {n : Nat} (k : Nat) (va : BitVec 64) (val : BitVec n) : Prop :=
  ∀ j < n / 8, e.viewAt k (va + BitVec.ofNat 64 j) = some (le val j)

/-- Entry side conditions (machine facts + Local fast-path guards only; no `HeapAt`). -/
structure Ok : Prop where
  /-- Local fast-path guards: `(hi >>> 26) ≤ 60` (`m_tag ≤ 243`, top 6 bits ≤ 60), `m_other = 0`, `pg ≠ 0`, `own = tls`, `used ≥ 2`. -/
  tag : (e.hi >>> 26).toNat ≤ 60
  other0 : ((e.hi.setWidth 64) >>> 13) &&& 0x7f8#64 = 0#64
  pgNz : e.pg ≠ 0#64
  owner : e.own = e.tls
  used2 : 2 ≤ e.used.toNat
  /-- Load base: 4 KiB-aligned, image span `[b, b + mapLimit)` low. -/
  bAl : e.b.toNat % 4096 = 0
  bLo : e.b.toNat + mapLimit ≤ 2 ^ 55
  /-- Entry `SP_EL0`: 16-byte aligned, `[sp - 64, sp)` low and non-wrapping. -/
  spAl : e.sp.toNat % 16 = 0
  spLo : 64 ≤ e.sp.toNat ∧ e.sp.toNat ≤ 2 ^ 55
  /-- Object header `[a, a + 8)`, page metadata `[pg, pg + 32)`, and map slots: 8-aligned, low. -/
  aAl : e.a.toNat % 8 = 0
  aLo : e.a.toNat + 8 ≤ 2 ^ 55
  pgAl : e.pg.toNat % 8 = 0
  pgLo : e.pg.toNat + 32 ≤ 2 ^ 55
  l1Al : e.l1Slot.toNat % 8 = 0
  l1Lo : e.l1Slot.toNat + 8 ≤ 2 ^ 55
  l2Al : e.l2Slot.toNat % 8 = 0
  l2Lo : e.l2Slot.toNat + 8 ≤ 2 ^ 55
  /-- Neither code image is written. -/
  codeDec : ∀ i < decLen, ¬ e.foot (e.b + decEntry + BitVec.ofNat 64 i)
  codeMf  : ∀ i < mfLen,  ¬ e.foot (e.b + mfEntry  + BitVec.ofNat 64 i)
  /-- Stack frame `[sp - 64, sp)` is disjoint from the 3 heap store spans (`pg+24`, `a`, `pg+16`). -/
  frameDisjPg24 : ∀ i < 64, ∀ j < 8, e.spF + BitVec.ofNat 64 i ≠ (e.pg + 24#64) + BitVec.ofNat 64 j
  frameDisjObj  : ∀ i < 64, ∀ j < 8, e.spF + BitVec.ofNat 64 i ≠ e.a + BitVec.ofNat 64 j
  frameDisjPg16 : ∀ i < 64, ∀ j < 4, e.spF + BitVec.ofNat 64 i ≠ (e.pg + 16#64) + BitVec.ofNat 64 j
  /-- The 3 heap store spans are pairwise disjoint (`a` is distinct from `pg + 16..32`). -/
  objDisjPg24 : ∀ i < 8, ∀ j < 8, e.a + BitVec.ofNat 64 i ≠ (e.pg + 24#64) + BitVec.ofNat 64 j
  objDisjPg16 : ∀ i < 8, ∀ j < 4, e.a + BitVec.ofNat 64 i ≠ (e.pg + 16#64) + BitVec.ofNat 64 j
  /-- Entry byte-view reads for all 8 non-stack loads (at their respective trace steps). -/
  rcR   : e.Reads 5  e.a 1#32
  hiR   : e.Reads 10 (e.a + 4#64) e.hi
  mapR  : e.Reads 21 (e.b + mapSlot) e.l1
  l1R   : e.Reads 24 e.l1Slot e.l2
  l2R   : e.Reads 25 e.l2Slot e.pg
  ownR  : e.Reads 27 e.pg e.own
  headR : e.Reads 31 (e.pg + 24#64) e.head
  usedR : e.Reads 32 (e.pg + 16#64) e.used

/-! ## ABI Restoration & Post-Store Readback Proofs -/

/-- Exact `SP_EL0` restoration at step 46. -/
theorem spAt_46 : e.spAt 46 = e.sp := rfl

/-- Exact caller `LR` return PC at step 46. -/
theorem pcAt_46 : e.pcAt 46 = e.g0[30] := rfl

/-- Helper: `stepG m` preserves `x23..x28` for every `m ≤ 40`. -/
private theorem stepG_untouched_23_28 {i : Nat} (hi : i < 31) (h1 : 23 ≤ i) (h2 : i ≤ 28)
    (g : Vector (BitVec 64) 31) : ∀ m ≤ 40, (e.stepG m g)[i]'hi = g[i]'hi
  | 0,  _ | 1,  _ | 2,  _ | 3,  _ | 6,  _ | 7,  _ | 12, _ | 13, _ | 16, _
  | 26, _ | 29, _ | 30, _ | 33, _ | 34, _ | 36, _ | 37, _ | 38, _ | 40, _ => rfl
  | 4,  _ => by simp [stepG, show 29 ≠ i by omega]
  | 5,  _ => by simp [stepG, show 8  ≠ i by omega]
  | 8,  _ => by simp [stepG, show 19 ≠ i by omega]
  | 9,  _ => by simp [stepG, show 21 ≠ i by omega]
  | 10, _ => by simp [stepG, show 8  ≠ i by omega]
  | 11, _ => by simp [stepG, show 9  ≠ i by omega]
  | 14, _ => by simp [stepG, show 8  ≠ i by omega]
  | 15, _ => by simp [stepG, show 22 ≠ i by omega]
  | 17, _ => by simp [stepG, show 30 ≠ i by omega]
  | 18, _ => by simp [stepG, show 8  ≠ i by omega]
  | 19, _ => by simp [stepG, show 9  ≠ i by omega]
  | 20, _ => by simp [stepG, show 10 ≠ i by omega]
  | 21, _ => by simp [stepG, show 8  ≠ i by omega]
  | 22, _ => by simp [stepG, show 1  ≠ i by omega]
  | 23, _ => by simp [stepG, show 9  ≠ i by omega]
  | 24, _ => by simp [stepG, show 8  ≠ i by omega]
  | 25, _ => by simp [stepG, show 0  ≠ i by omega]
  | 27, _ => by simp [stepG, show 8  ≠ i by omega]
  | 28, _ => by simp [stepG, show 9  ≠ i by omega]
  | 31, _ => by simp [stepG, show 8  ≠ i by omega]
  | 32, _ => by simp [stepG, show 9  ≠ i by omega]
  | 35, _ => by simp [stepG, show 8  ≠ i by omega]
  | 39, _ => by simp [stepG, show 0  ≠ i by omega]
  | m + 41, hm => by omega

/-- Helper: `gAt 41` preserves `x23..x28` (untouched in steps `0..40`). -/
private theorem gAt_41_untouched {k i : Nat} (hk : k ≤ 41) (hi : i < 31)
    (h1 : 23 ≤ i) (h2 : i ≤ 28) : (e.gAt k)[i]'hi = e.g0[i]'hi := by
  induction k with
  | zero => rfl
  | succ m ih =>
    exact (e.stepG_untouched_23_28 hi h1 h2 (e.gAt m) m (by omega)).trans (ih (by omega))

/-- Exact callee-saved ABI restoration at step 46 (`x19..x30` match entry `g0`). -/
theorem gAt_46_abi (i : Nat) (hi : i < 31) (h19 : 19 ≤ i) :
    (e.gAt 46)[i]'hi = e.g0[i]'hi := by
  change (e.stepG 45 (e.stepG 44 (e.stepG 43 (e.stepG 42 (e.stepG 41 (e.gAt 41))))))[i]'hi = e.g0[i]'hi
  have hi_cases : i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨
      i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 := by omega
  rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [stepG]
  · simp [stepG]
  · simp [stepG]
  · simp [stepG]
  · simp [stepG]
  · simp [stepG]
  · simp [stepG]; exact e.gAt_41_untouched (by decide) (by decide) (by decide) (by decide)
  · simp [stepG]; exact e.gAt_41_untouched (by decide) (by decide) (by decide) (by decide)
  · simp [stepG]; exact e.gAt_41_untouched (by decide) (by decide) (by decide) (by decide)
  · simp [stepG]; exact e.gAt_41_untouched (by decide) (by decide) (by decide) (by decide)
  · simp [stepG]
  · simp [stepG]

/-- Every store span lies below `2 ^ 56` (exact modulo-tag footprints). -/
theorem stores_bound (h : e.Ok) : ∀ r ∈ e.stores, r.1.toNat + r.2 ≤ 2 ^ 56 := by
  have hsp := h.spLo
  have ha := h.aLo
  have hpg := h.pgLo
  intro r hr
  simp only [stores, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [spF] <;> bv_omega

/-- Post-state view at step 46 reads back all 3 exact `mi_free` heap stores:
`[pg + 24] = e.a`, `[e.a] = e.head`, `[pg + 16] = e.used - 1`. -/
theorem post_stores_readback (h : e.Ok) :
    e.Reads 46 (e.pg + 24#64) e.a ∧
    e.Reads 46 e.a e.head ∧
    e.Reads 46 (e.pg + 16#64) (e.used - 1#32) := by
  have hhit : ∀ (V : BitVec 64 → Option (BitVec 8)) (p : BitVec 64) (n : Nat) (f : Nat → BitVec 8)
      (j : Nat), j < n → n ≤ 16 → wr V p n f (p + BitVec.ofNat 64 j) = some (f j) := by
    intro V p n f j hj hn
    have he : ((p + BitVec.ofNat 64 j) - p).toNat = j := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [wr, he, hj, ↓reduceIte]
  have hmiss : ∀ (V : BitVec 64 → Option (BitVec 8)) (p a : BitVec 64) (n : Nat) (f : Nat → BitVec 8),
      (∀ i < n, a ≠ p + BitVec.ofNat 64 i) → wr V p n f a = V a := by
    intro V p a n f hd
    unfold wr
    split
    · rename_i hlt
      exfalso
      apply hd (a - p).toNat hlt
      bv_omega
    · rfl
  have hv46 : ∀ x, e.viewAt 46 x =
      wr (wr (wr (e.viewAt 33) (e.pg + 24#64) 8 (le e.a)) e.a 8 (le e.head))
        (e.pg + 16#64) 4 (le (e.used - 1#32)) x := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    change e.viewAt 46 ((e.pg + 24#64) + BitVec.ofNat 64 j) = some (le e.a j)
    rw [hv46]
    rw [hmiss _ _ _ 4 _ (fun i hi => by bv_omega)]
    rw [hmiss _ _ _ 8 _ (fun i hi => fun heq => h.objDisjPg24 i hi j (by omega) heq.symm)]
    exact hhit _ _ 8 _ j (by omega) (by decide)
  · intro j hj
    change e.viewAt 46 (e.a + BitVec.ofNat 64 j) = some (le e.head j)
    rw [hv46]
    rw [hmiss _ _ _ 4 _ (fun i hi => h.objDisjPg16 j (by omega) i hi)]
    exact hhit _ _ 8 _ j (by omega) (by decide)
  · intro j hj
    change e.viewAt 46 ((e.pg + 16#64) + BitVec.ofNat 64 j) = some (le (e.used - 1#32) j)
    rw [hv46]
    exact hhit _ _ 4 _ j (by omega) (by decide)

/-- The caller's return address `X30`: 4-aligned, low, and its word outside `DecRefV2`'s writes. -/
def RetOk (e : Ent) : Prop :=
  e.g0[30].toNat % 4 = 0 ∧ e.g0[30].toNat + 4 ≤ 2 ^ 55 ∧
    ∀ j < 4, ¬ e.foot (e.g0[30] + BitVec.ofNat 64 j)

end Ent

/-! ## Branch Flag Conditions & Trace Invariant -/

/-- Flag conditions at the 4 `b.cond` steps (`b.eq` 7 taken, `b.hi` 13 not taken,
`b.ne` 30 not taken, `b.eq` 37 not taken + `Z = 0` carried over `str` at 36). -/
structure Conds (k : Nat) (s : State) : Prop where
  eq7  : k = 7  → IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = true
  hi13 : k = 13 → IsaWitness.Forms.Impl.Forms.Conditional.holds 8#4 s.regs.PSTATE = false
  ne30 : k = 30 → IsaWitness.Forms.Impl.Forms.Conditional.holds 1#4 s.regs.PSTATE = false
  eq36 : k = 36 → IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = false
  eq37 : k = 37 → IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = false

theorem Conds.off {k : Nat} {s : State}
    (h7 : k ≠ 7) (h13 : k ≠ 13) (h30 : k ≠ 30) (h36 : k ≠ 36) (h37 : k ≠ 37) : Conds k s :=
  ⟨fun h => absurd h h7, fun h => absurd h h13, fun h => absurd h h30,
   fun h => absurd h h36, fun h => absurd h h37⟩

/-- **Trace invariant for `DecRefV2` (`d69f2a75`, 46-step Local fast path)** at step `k` from
entry `s0` (mirrors `Push.Inv` + `FreeObj.Inv` over `decImg` + `mfImg` with the 64-byte stack frame). -/
structure Inv (e : Ent) (s0 : State) (k : Nat) (s : State) : Prop where
  gpr : s.regs.gpr = e.gAt k
  sp : s.regs.SP_EL0 = e.spAt k
  vlow : ∀ i : Fin 32, (s.regs._Z[i]).extractLsb' 0 128 = (s0.regs._Z[i]).extractLsb' 0 128
  extra : SvebM1b.ExtraKept s0.regs s.regs
  sys : Agree sysLocs (seeReset s0).regs (seeReset s).regs
  view : ∀ q : BitVec 64, KitMem.Untagged q → el0ReadByte? (seeReset s) q = e.viewAt k q
  codeDec : Step.CodeImg (seeReset s) (e.b + decEntry) decLen decImg
  codeMf  : Step.CodeImg (seeReset s) (e.b + mfEntry)  mfLen  mfImg
  rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  wna : ∀ r ∈ e.stores, WriteNoAlias (seeReset s) r.1 r.2
  wr  : ∀ r ∈ e.stores, ∀ i < r.2, (el0Write? (seeReset s) (r.1 + BitVec.ofNat 64 i)).isSome
  nl  : ∀ r ∈ e.loads,  ∀ i < r.2,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (r.1 + BitVec.ofNat 64 i)
  cfg : ∀ q, cfgAt (seeReset s) q = cfgAt (seeReset s0) q
  fgt : Step.FgtTpidrOff (seeReset s).regs
  tls : ArmFull.Register.TPIDR_EL0.get (seeReset s).regs = e.tls
  conds : Conds k s
  fr : ∀ q : BitVec 64, q.getLsbD 55 = false → (∀ r ∈ e.stores, ¬ KitMem.InFoot r.1 r.2 q) →
    el0ReadByte? (seeReset s) q = el0ReadByte? (seeReset s0) q

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
