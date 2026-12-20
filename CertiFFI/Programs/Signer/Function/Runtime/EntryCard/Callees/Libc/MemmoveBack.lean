/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.Memmove
public import CertiFFI.Card.Walk.FlagsHi

/-! The backward-copy path of `__wrap_memmove` (destination above source) as a looped walk
(scratch). -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Back
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove
open SvebM1b KitL1 S3RebuildCfg CycleKeepsUserSplitPL KitMem
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal storeData)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

variable (e : Ent)

/-- Static word index of trajectory row `k`. -/
def sidx (k : Nat) : Nat :=
  if k < 6 then k else if k < 6 + 6 * e.n then 6 + (k - 6) % 6 else 12

def pcAt (k : Nat) : BitVec 64 :=
  if k < 6 * e.n + 7 then e.entry + BitVec.ofNat 64 (4 * sidx e k) else e.g0[30]

/-- One iteration position. -/
def body (r : Nat) (p : Ent.Row) : Ent.Row :=
  match r with
  | 0 => (p.1.setIfInBounds 3 (p.1[3] - 1#64), p.2)
  | 1 => (p.1.setIfInBounds 4 (p.1[4] - 1#64), p.2)
  | 2 => (p.1.setIfInBounds 5 (loadVal (LdrbImmU.dsz ⟨0,4,5⟩) (LdrbImmU.regsz ⟨0,4,5⟩) false
      (Sail.BitVec.castWidth ((p.2 p.1[4]).getD 0#8))), p.2)
  | 3 => (p.1, patch p.2 p.1[3] (dbytes (StrbImmU.dsz ⟨0,3,5⟩)) (fun i =>
      (Sail.BitVec.castWidth (storeData (StrbImmU.dsz ⟨0,3,5⟩) 5#5 (onGpr p.1)) :
        BitVec (dbytes (StrbImmU.dsz ⟨0,3,5⟩) * 8)).extractLsb' (8 * i) 8))
  | 4 => (p.1.setIfInBounds 2 (p.1[2] - 1#64), p.2)
  | _ => p

def step (k : Nat) (p : Ent.Row) : Ent.Row :=
  if k = 4 then (p.1.setIfInBounds 3 (p.1[0] + p.1[2]), p.2)
  else if k = 5 then (p.1.setIfInBounds 4 (p.1[1] + p.1[2]), p.2)
  else if 6 ≤ k ∧ k < 6 + 6 * e.n then body ((k - 6) % 6) p else p

def rowAt : Nat → Ent.Row
  | 0 => (e.g0, e.V)
  | k + 1 => step e k (rowAt k)

/-- After the compare: not equal, and not lower. -/
def Conds (k : Nat) (t : State) : Prop :=
  (k = 2 ∨ k = 3) → t.regs.PSTATE.Z = 0#1 ∧ t.regs.PSTATE.C = 1#1

def table : Table where
  len := 6 * e.n + 7
  pc := pcAt e
  word := fun k => words (sidx e k)
  gpr := fun k => (rowAt e k).1
  sp := fun _ => e.sp
  view := fun k => (rowAt e k).2
  region := e.Region
  writes := e.foot
  ret := e.g0[30]
  test := Conds

variable {e} {s₀ : State}

theorem sidx_body {j r : Nat} (hj : j < e.n) (hr : r < 6) : sidx e (6 + 6 * j + r) = 6 + r := by
  unfold sidx
  have a : ¬ 6 + 6 * j + r < 6 := by omega
  have c : 6 + 6 * j + r < 6 + 6 * e.n := by omega
  have d : (6 + 6 * j + r - 6) % 6 = r := by omega
  simp only [a, c, d, ↓reduceIte]

theorem rowAt_succ (k : Nat) : rowAt e (k + 1) = step e k (rowAt e k) := rfl

theorem step_body {j r : Nat} (hj : j < e.n) (hr : r < 6) (p : Ent.Row) :
    step e (6 + 6 * j + r) p = body r p := by
  unfold step
  have a : ¬ 6 + 6 * j + r = 4 := by omega
  have b : ¬ 6 + 6 * j + r = 5 := by omega
  have c : 6 ≤ 6 + 6 * j + r ∧ 6 + 6 * j + r < 6 + 6 * e.n := by omega
  have d : (6 + 6 * j + r - 6) % 6 = r := by omega
  simp only [a, b, c, d, and_self, ↓reduceIte]

theorem word_body {j r : Nat} (hj : j < e.n) (hr : r < 6) :
    (table e).word (6 + 6 * j + r) = words (6 + r) := by
  show words (sidx e (6 + 6 * j + r)) = _
  rw [sidx_body hj hr]

theorem pc_body {j r : Nat} (hj : j < e.n) (hr : r < 6) :
    (table e).pc (6 + 6 * j + r) = e.entry + BitVec.ofNat 64 (4 * (6 + r)) := by
  show pcAt e (6 + 6 * j + r) = _
  unfold pcAt
  have lt : 6 + 6 * j + r < 6 * e.n + 7 := by omega
  simp only [lt, ↓reduceIte, sidx_body hj hr]

theorem row_pos {j r : Nat} (hj : j < e.n) (hr : r < 6) :
    rowAt e (6 + 6 * j + r + 1) = body r (rowAt e (6 + 6 * j + r)) := by
  rw [rowAt_succ, step_body hj hr]

/-- The five effects of one iteration. -/
def iter (p : Ent.Row) : Ent.Row := body 4 (body 3 (body 2 (body 1 (body 0 p))))

theorem pos5 {j : Nat} (hj : j < e.n) : rowAt e (6 + 6 * j + 5) = iter (rowAt e (6 + 6 * j)) := by
  have h0 : rowAt e (6 + 6 * j + 1) = _ := row_pos hj (r := 0) (by decide)
  have h1 : rowAt e (6 + 6 * j + 2) = _ := row_pos hj (r := 1) (by decide)
  have h2 : rowAt e (6 + 6 * j + 3) = _ := row_pos hj (r := 2) (by decide)
  have h3 : rowAt e (6 + 6 * j + 4) = _ := row_pos hj (r := 3) (by decide)
  have h4 : rowAt e (6 + 6 * j + 5) = _ := row_pos hj (r := 4) (by decide)
  rw [h4, h3, h2, h1, h0]
  rfl

theorem head_succ {j : Nat} (hj : j < e.n) : rowAt e (6 + 6 * (j + 1)) = iter (rowAt e (6 + 6 * j)) := by
  have h5 : rowAt e (6 + 6 * j + 6) = _ := row_pos hj (r := 5) (by decide)
  rw [show 6 + 6 * (j + 1) = 6 + 6 * j + 6 by omega, h5, pos5 hj]
  rfl

/-- Registers and bytes when `c` bytes remain: the bytes from offset `c` up are done. -/
structure Inv (e : Ent) (c : Nat) (p : Ent.Row) : Prop where
  x0 : p.1[0] = e.dst
  x1 : p.1[1] = e.src
  x2 : p.1[2] = BitVec.ofNat 64 c
  x3 : p.1[3] = e.dst + BitVec.ofNat 64 c
  x4 : p.1[4] = e.src + BitVec.ofNat 64 c
  x30 : p.1[30] = e.g0[30]
  out : ∀ q, ¬ (c ≤ (q - e.dst).toNat ∧ (q - e.dst).toNat < e.n) → p.2 q = e.V q
  done : ∀ i, c ≤ i → i < e.n →
    p.2 (e.dst + BitVec.ofNat 64 i) = e.V (e.src + BitVec.ofNat 64 i)

theorem rows_start {k : Nat} (hk : k ≤ 4) : rowAt e k = (e.g0, e.V) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rowAt_succ, ih (by omega)]
    unfold step
    have a : ¬ k = 4 := by omega
    have b : ¬ k = 5 := by omega
    have c : ¬ (6 ≤ k ∧ k < 6 + 6 * e.n) := by omega
    simp only [a, b, c, ↓reduceIte]

theorem at5 : rowAt e 5 = (e.g0.setIfInBounds 3 (e.g0[0] + e.g0[2]), e.V) := by
  show step e 4 (rowAt e 4) = _
  rw [rows_start (Nat.le_refl 4)]
  rfl

theorem row6 : rowAt e 6 = ((e.g0.setIfInBounds 3 (e.g0[0] + e.g0[2])).setIfInBounds 4
    (e.g0[1] + e.g0[2]), e.V) := by
  show step e 5 (rowAt e 5) = _
  rw [at5]
  simp [step]

theorem inv_zero (count : e.g0[2] = BitVec.ofNat 64 e.n) : Inv e e.n (rowAt e 6) := by
  rw [row6]
  refine ⟨?_,?_,?_,?_,?_,?_,fun _ _ => rfl,?_⟩ <;> simp [count]
  intro i h1 h2
  omega

theorem roundtrip (g : Vector (BitVec 64) 31) (b : BitVec 8) :
    ((Sail.BitVec.castWidth (storeData (StrbImmU.dsz ⟨0,3,5⟩) 5#5
        (onGpr (g.setIfInBounds 5 (loadVal (LdrbImmU.dsz ⟨0,4,5⟩) (LdrbImmU.regsz ⟨0,4,5⟩) false
          (Sail.BitVec.castWidth b))))) :
      BitVec (dbytes (StrbImmU.dsz ⟨0,3,5⟩) * 8)).extractLsb' (8 * 0) 8) = b := by
  show ((Sail.BitVec.castWidth (storeData 8 5#5
        (onGpr (g.setIfInBounds 5 (loadVal 8 32 false (Sail.BitVec.castWidth b))))) :
      BitVec 8).extractLsb' 0 8) = b
  simp [storeData, loadVal, onGpr, Sail.BitVec.castWidth, Sail.BitVec.zeroExtend]
  exact BitVec.eq_of_toNat_eq (by simp [BitVec.extractLsb, BitVec.extractLsb'])

theorem Inv.step {c : Nat} {p : Ent.Row} (h : Inv e (c + 1) p) (hc : c < e.n)
    (above : e.src.toNat < e.dst.toNat) (low : e.dst.toNat + e.n ≤ 2^55)
    (rd : ∃ b, e.V (e.src + BitVec.ofNat 64 c) = some b) :
    Inv e c (iter p) := by
  obtain ⟨g,V⟩ := p
  obtain ⟨h0,h1,h2,h3,h4,h30,out,dn⟩ := h
  simp only at h0 h1 h2 h3 h4 h30 out dn
  obtain ⟨b,hb⟩ := rd
  have m3 : g[3] - 1#64 = e.dst + BitVec.ofNat 64 c := by
    rw [h3, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  have m4 : g[4] - 1#64 = e.src + BitVec.ofNat 64 c := by
    rw [h4, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  have m2 : g[2] - 1#64 = BitVec.ofNat 64 c := by
    rw [h2, BitVec.ofNat_add, BitVec.add_sub_cancel]
  have d1 : dbytes (StrbImmU.dsz ⟨0,3,5⟩) = 1 := by decide
  have vw : (iter (g,V)).2 = patch V (e.dst + BitVec.ofNat 64 c)
      (dbytes (StrbImmU.dsz ⟨0,3,5⟩)) (fun _ => b) := by
    simp only [iter, body]
    have g3 : ∀ v w u : BitVec 64, (((g.setIfInBounds 3 v).setIfInBounds 4 w).setIfInBounds 5 u)[3]
        = v := by intro v w u; simp
    have g4 : ∀ v w : BitVec 64, ((g.setIfInBounds 3 v).setIfInBounds 4 w)[4] = w := by
      intro v w; simp
    have g34 : ∀ v : BitVec 64, (g.setIfInBounds 3 v)[4] = g[4] := by intro v; simp
    simp only [g3, g4, g34, m3, m4]
    funext q
    unfold patch
    split
    · rename_i hit
      have z : (q - (e.dst + BitVec.ofNat 64 c)).toNat = 0 := by omega
      rw [z]
      dsimp only
      rw [roundtrip, out _ (by bv_omega), hb]
      rfl
    · rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [iter, body, h0]
  · simp [iter, body, h1]
  · simp [iter, body]
    exact m2
  · simp [iter, body]
    exact m3
  · simp [iter, body]
    exact m4
  · simp [iter, body, h30]
  · intro q hq
    rw [vw]
    unfold patch
    have ne : ¬ (q - (e.dst + BitVec.ofNat 64 c)).toNat < dbytes (StrbImmU.dsz ⟨0,3,5⟩) := by
      rw [d1]
      intro k
      apply hq
      bv_omega
    simp only [ne, ↓reduceIte]
    exact out q (by intro k; apply hq; omega)
  · intro i lo hi
    rw [vw]
    unfold patch
    by_cases hit : i = c
    · subst hit
      have z : (e.dst + BitVec.ofNat 64 i - (e.dst + BitVec.ofNat 64 i)).toNat = 0 := by simp
      have d : 0 < dbytes (StrbImmU.dsz ⟨0,3,5⟩) := by decide
      simp only [z, d, ↓reduceIte]
      exact hb.symm
    · have ne : ¬ (e.dst + BitVec.ofNat 64 i - (e.dst + BitVec.ofNat 64 c)).toNat <
          dbytes (StrbImmU.dsz ⟨0,3,5⟩) := by
        rw [d1]
        bv_omega
      simp only [ne, ↓reduceIte]
      exact dn i (by omega) hi

/-- Entry facts for the backward copy of `n > 0` bytes from `src` up to a higher `dst`. -/
structure Ok (e : Ent) (s₀ : State) : Prop where
  valid : (table e).Valid
  pos : 0 < e.n
  count : e.g0[2] = BitVec.ofNat 64 e.n
  above : e.src.toNat < e.dst.toNat
  low : e.dst.toNat + e.n ≤ 2^55
  entryLow : e.entry.toNat + 84 ≤ 2^55
  readable : ∀ j < e.n, ∃ b, e.V (e.src + BitVec.ofNat 64 j) = some b
  normal : ∀ j < e.n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
    (e.src + BitVec.ofNat 64 j)
  store : ∀ j < e.n, StoreAccess s₀ (e.dst + BitVec.ofNat 64 j) 1
  site : (table e).ReturnSite s₀
  start : (table e).At s₀ 0 s₀

theorem condsOff {k : Nat} (hk : 4 ≤ k) (t : State) : Conds k t := by
  intro h
  omega

theorem len_body {j r : Nat} (hj : j < e.n) (hr : r < 6) : 6 + 6 * j + r + 1 < (table e).len := by
  show _ < 6 * e.n + 7
  omega

theorem pc_step {j r : Nat} (hj : j < e.n) (hr : r < 5) :
    (table e).pc (6 + 6 * j + r) + 4#64 = (table e).pc (6 + 6 * j + r + 1) := by
  have b : (table e).pc (6 + 6 * j + r + 1) = _ := pc_body hj (r := r + 1) (by omega)
  rw [pc_body hj (by omega), b]
  bv_omega

theorem gpr_step {j r : Nat} (hj : j < e.n) (hr : r < 6) :
    (table e).gpr (6 + 6 * j + r + 1) = (body r (rowAt e (6 + 6 * j + r))).1 :=
  congrArg Prod.fst (row_pos hj hr)

theorem view_step {j r : Nat} (hj : j < e.n) (hr : r < 6) :
    (table e).view (6 + 6 * j + r + 1) = (body r (rowAt e (6 + 6 * j + r))).2 :=
  congrArg Prod.snd (row_pos hj hr)

theorem pos1 {j : Nat} (hj : j < e.n) :
    rowAt e (6 + 6 * j + 1) = body 0 (rowAt e (6 + 6 * j)) := row_pos hj (r := 0) (by decide)

theorem pos2 {j : Nat} (hj : j < e.n) :
    rowAt e (6 + 6 * j + 2) = body 1 (body 0 (rowAt e (6 + 6 * j))) := by
  have h : rowAt e (6 + 6 * j + 2) = _ := row_pos hj (r := 1) (by decide)
  rw [h, pos1 hj]

theorem pos3 {j : Nat} (hj : j < e.n) :
    rowAt e (6 + 6 * j + 3) = body 2 (body 1 (body 0 (rowAt e (6 + 6 * j)))) := by
  have h : rowAt e (6 + 6 * j + 3) = _ := row_pos hj (r := 2) (by decide)
  rw [h, pos2 hj]

section
variable (ok : Ok e s₀)
include ok

/-- At the head of iteration `j`, `c + 1` bytes remain with `c + (j + 1) = n`. -/
theorem head_inv {j : Nat} (hj : j < e.n) :
    ∃ c, c + (j + 1) = e.n ∧ Inv e (c + 1) (rowAt e (6 + 6 * j)) := by
  have lo := ok.low
  induction j with
  | zero => exact ⟨e.n - 1, by omega, by
      have a : e.n - 1 + 1 = e.n := by omega
      rw [a]
      exact inv_zero ok.count⟩
  | succ j ih =>
    obtain ⟨c,hc,inv⟩ := ih (by omega)
    obtain ⟨d,rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    refine ⟨d, by omega, ?_⟩
    rw [head_succ (by omega)]
    exact inv.step (by omega) ok.above ok.low (ok.readable _ (by omega))

/-- `sub x3, x3, #1`. -/
theorem row0 {j : Nat} (hj : j < e.n) : (table e).Block s₀ (6 + 6 * j + 0) 1 := by
  have hw : (table e).word (6 + 6 * j + 0) = 0xd1000463#32 := word_body hj (r := 0) (by decide)
  walk_reg_at ok.valid, 0xd1000463, hw, len_body hj (r := 0) (by decide)
  · exact pc_step hj (r := 0) (by decide)
  · exact Eq.trans (by rfl) (gpr_step hj (r := 0) (by decide)).symm
  · rfl
  · exact Eq.trans (by rfl) (view_step hj (r := 0) (by decide)).symm
  · exact fun u _ => condsOff (by omega) u

/-- `sub x4, x4, #1`. -/
theorem row1 {j : Nat} (hj : j < e.n) : (table e).Block s₀ (6 + 6 * j + 1) 1 := by
  have hw : (table e).word (6 + 6 * j + 1) = 0xd1000484#32 := word_body hj (r := 1) (by decide)
  walk_reg_at ok.valid, 0xd1000484, hw, len_body hj (r := 1) (by decide)
  · exact pc_step hj (r := 1) (by decide)
  · exact Eq.trans (by rfl) (gpr_step hj (r := 1) (by decide)).symm
  · rfl
  · exact Eq.trans (by rfl) (view_step hj (r := 1) (by decide)).symm
  · exact fun u _ => condsOff (by omega) u

theorem read2 {j : Nat} (hj : j < e.n) :
    (table e).ReadAt s₀ (6 + 6 * j + 2) (rowAt e (6 + 6 * j + 2)).1[4] 1
      (((rowAt e (6 + 6 * j + 2)).2 (rowAt e (6 + 6 * j + 2)).1[4]).getD 0#8) := by
  obtain ⟨c,hc,inv⟩ := head_inv ok hj
  have lo := ok.low
  have ab := ok.above
  obtain ⟨b,hb⟩ := ok.readable c (by omega)
  have a4 : (rowAt e (6 + 6 * j + 2)).1[4] = e.src + BitVec.ofNat 64 c := by
    rw [pos2 hj]
    simp [body]
    rw [inv.x4, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  have v2 : (rowAt e (6 + 6 * j + 2)).2 = (rowAt e (6 + 6 * j)).2 := by
    rw [pos2 hj]
    rfl
  have val : (rowAt e (6 + 6 * j + 2)).2 (rowAt e (6 + 6 * j + 2)).1[4] = some b := by
    rw [a4, v2, inv.out _ (by bv_omega), hb]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    show (rowAt e (6 + 6 * j + 2)).2 _ = _
    rw [BitVec.add_zero, val]
    simp
  · intro i hi
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero, a4]
    exact ok.normal c (by omega)
  · rw [a4]
    bv_omega

/-- `ldrb w5, [x4]`. -/
theorem row2 {j : Nat} (hj : j < e.n) : (table e).Block s₀ (6 + 6 * j + 2) 1 := by
  have hw : (table e).word (6 + 6 * j + 2) = 0x39400085#32 := word_body hj (by decide)
  walk_byte_at ok.valid, 0x39400085, hw, len_body hj (by decide), read2 ok hj
  · have o : LdrbImmU.offset ⟨0,4,5⟩ = 0#64 := by decide
    rw [o, BitVec.add_zero]
    simp [Table.base, rd64G]
    rfl
  · exact aligned1 _
  · exact pc_step hj (r := 2) (by decide)
  · exact Eq.trans (by rfl) (gpr_step hj (r := 2) (by decide)).symm
  · rfl
  · exact Eq.trans (by rfl) (view_step hj (r := 2) (by decide)).symm
  · exact fun u => condsOff (by omega) u

theorem write3 {j : Nat} (hj : j < e.n) :
    (table e).WriteAt s₀ (rowAt e (6 + 6 * j + 3)).1[3] 1 := by
  obtain ⟨c,hc,inv⟩ := head_inv ok hj
  have eq : (rowAt e (6 + 6 * j + 3)).1[3] = e.dst + BitVec.ofNat 64 c := by
    rw [pos3 hj]
    simp [body]
    rw [inv.x3, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  rw [eq]
  refine ⟨ok.store c (by omega),?_⟩
  rintro q ⟨i,hi,rfl⟩
  obtain rfl : i = 0 := by omega
  exact ⟨c,by omega,by simp⟩

/-- `strb w5, [x3]`. -/
theorem row3 {j : Nat} (hj : j < e.n) : (table e).Block s₀ (6 + 6 * j + 3) 1 := by
  have hw : (table e).word (6 + 6 * j + 3) = 0x39000065#32 := word_body hj (by decide)
  walk_byte_at ok.valid, 0x39000065, hw, len_body hj (by decide), write3 ok hj
  · have o : StrbImmU.offset ⟨0,3,5⟩ = 0#64 := by decide
    rw [o, BitVec.add_zero]
    simp [Table.base, rd64G]
    rfl
  · exact aligned1 _
  · exact pc_step hj (r := 3) (by decide)
  · exact Eq.trans (by rfl) (gpr_step hj (r := 3) (by decide)).symm
  · rfl
  · exact Eq.trans (by rfl) (view_step hj (r := 3) (by decide)).symm
  · exact fun _ u _ _ => condsOff (by omega) u

/-- `sub x2, x2, #1`. -/
theorem row4 {j : Nat} (hj : j < e.n) : (table e).Block s₀ (6 + 6 * j + 4) 1 := by
  have hw : (table e).word (6 + 6 * j + 4) = 0xd1000442#32 := word_body hj (r := 4) (by decide)
  walk_reg_at ok.valid, 0xd1000442, hw, len_body hj (r := 4) (by decide)
  · exact pc_step hj (r := 4) (by decide)
  · exact Eq.trans (by rfl) (gpr_step hj (r := 4) (by decide)).symm
  · rfl
  · exact Eq.trans (by rfl) (view_step hj (r := 4) (by decide)).symm
  · exact fun u _ => condsOff (by omega) u

end

/-- Where the closing branch lands: the loop head again, or the return. -/
theorem pc_after {j : Nat} (hj : j < e.n) :
    (table e).pc (6 + 6 * j + 5 + 1) =
      if j + 1 = e.n then e.entry + 48#64 else e.entry + 24#64 := by
  show pcAt e (6 + 6 * j + 5 + 1) = _
  unfold pcAt sidx
  have a : 6 + 6 * j + 5 + 1 < 6 * e.n + 7 := by omega
  have b : ¬ 6 + 6 * j + 5 + 1 < 6 := by omega
  by_cases last : j + 1 = e.n
  · have d : ¬ 6 + 6 * j + 5 + 1 < 6 + 6 * e.n := by omega
    simp only [a, b, d, last, ↓reduceIte]
  · have d : 6 + 6 * j + 5 + 1 < 6 + 6 * e.n := by omega
    have m : (6 + 6 * j + 5 + 1 - 6) % 6 = 0 := by omega
    simp only [a, b, d, m, last, ↓reduceIte]

theorem dest5 {j : Nat} (hj : j < e.n) :
    Table.destination ((table e).pc (6 + 6 * j + 5)) (524283#19) = e.entry + 24#64 := by
  rw [pc_body hj (by decide)]
  unfold Table.destination
  rw [BitVec.add_assoc]
  exact congrArg _ (by decide +kernel)

theorem dest (c d : BitVec 64) {n : Nat} (imm : BitVec n)
    (eq : c + sign_extend (imm +++ 0#2) 64 = d) :
    Table.destination (e.entry + c) imm = e.entry + d := by
  unfold Table.destination
  rw [BitVec.add_assoc, eq]

theorem word_pre {k : Nat} (hk : k < 6) : (table e).word k = words k := by
  show words (sidx e k) = _
  unfold sidx
  simp only [hk, ↓reduceIte]

theorem pcK {k : Nat} (hk : k < 6) (c : BitVec 64) (eq : BitVec.ofNat 64 (4 * k) = c) :
    (table e).pc k = e.entry + c := by
  show pcAt e k = _
  unfold pcAt sidx
  have lt : k < 6 * e.n + 7 := by omega
  simp only [lt, hk, ↓reduceIte, eq]

theorem pc6 (pos : 0 < e.n) : (table e).pc 6 = e.entry + 24#64 :=
  pc_body (j := 0) pos (r := 0) (by decide)

theorem len_pre {k : Nat} (hk : k < 6) : k + 1 < (table e).len := by
  show _ < 6 * e.n + 7
  omega

theorem gpr_pre {k : Nat} (hk : k ≤ 4) : (table e).gpr k = e.g0 :=
  congrArg Prod.fst (rows_start hk)

theorem view_pre {k : Nat} (hk : k ≤ 4) : (table e).view k = e.V :=
  congrArg Prod.snd (rows_start hk)

theorem word_last : (table e).word (6 * e.n + 6) = 0xd65f03c0#32 := by
  show words (sidx e (6 * e.n + 6)) = _
  unfold sidx
  have a : ¬ 6 * e.n + 6 < 6 := by omega
  have c : ¬ 6 * e.n + 6 < 6 + 6 * e.n := by omega
  simp only [a, c, ↓reduceIte]
  rfl

theorem row_last : rowAt e (6 * e.n + 6 + 1) = rowAt e (6 * e.n + 6) := by
  rw [rowAt_succ]
  unfold step
  have a : ¬ 6 * e.n + 6 = 4 := by omega
  have b : ¬ 6 * e.n + 6 = 5 := by omega
  have c : ¬ (6 ≤ 6 * e.n + 6 ∧ 6 * e.n + 6 < 6 + 6 * e.n) := by omega
  simp only [a, b, c, ↓reduceIte]

section
variable (ok : Ok e s₀)
include ok

/-- `cbnz x2, head`. -/
theorem row5 {j : Nat} (hj : j < e.n) : (table e).Block s₀ (6 + 6 * j + 5) 1 := by
  have hw : (table e).word (6 + 6 * j + 5) = 0xb5ffff62#32 := word_body hj (by decide)
  walk_branch_at ok.valid, 0xb5ffff62, hw, len_body hj (by decide)
  · show (Table.destination _ (524283#19)).toNat < _
    rw [dest5 hj]
    have := ok.entryLow
    bv_omega
  · intro s h
    unfold Forms.Branch.Compare.operand Forms.Branch.Compare.gprValue
    rw [h.gpr]
    obtain ⟨c,hc,inv⟩ := head_inv ok hj
    have lo := ok.low
    have x2 : ((table e).gpr (6 + 6 * j + 5))[2] = BitVec.ofNat 64 c := by
      show (rowAt e (6 + 6 * j + 5)).1[2] = _
      rw [pos5 hj]
      exact (inv.step (by omega) ok.above ok.low (ok.readable _ (by omega))).x2
    show (if ArmFull.Functions.IsZero (BitVec.setWidth 64 ((table e).gpr (6 + 6 * j + 5))[2]) = true
      then _ else Table.destination _ (524283#19)) = _
    rw [x2, dest5 hj, pc_after hj, pc_body hj (by decide), BitVec.setWidth_eq]
    change (if (BitVec.ofNat 64 c == 0#64) = true then _ else _) = _
    by_cases last : j + 1 = e.n
    · obtain rfl : c = 0 := by omega
      simp only [last, BEq.rfl, ↓reduceIte]
      bv_omega
    · have ne : (BitVec.ofNat 64 c == 0#64) = false :=
        beq_false_of_ne (by intro k; bv_omega)
      simp only [last, ne, ↓reduceIte, Bool.false_eq_true]
  · exact (gpr_step hj (r := 5) (by decide)).symm
  · rfl
  · exact (view_step hj (r := 5) (by decide)).symm
  · exact fun u => condsOff (by omega) u

/-- One trip round the loop. -/
theorem trip {j : Nat} (hj : j < e.n) : (table e).Block s₀ (6 + 6 * j) 6 :=
  (((((row0 ok hj).append (row1 ok hj)).append (row2 ok hj)).append (row3 ok hj)).append
    (row4 ok hj)).append (row5 ok hj)

/-- `cbz x2, ret`: the count is not zero. -/
theorem pre0 : (table e).Block s₀ 0 1 := by
  have hw : (table e).word 0 = 0xb4000182#32 := word_pre (by decide)
  have lo := ok.entryLow
  have p0 := pcK (e := e) (k := 0) (by decide) 0#64 (by decide)
  have p1 := pcK (e := e) (k := 1) (by decide) 4#64 (by decide)
  walk_branch_at ok.valid, 0xb4000182, hw, len_pre (by decide)
  · show (Table.destination _ (12#19)).toNat < _
    rw [p0, dest 0#64 48#64 _ (by decide +kernel)]
    bv_omega
  · intro s h
    unfold Forms.Branch.Compare.operand Forms.Branch.Compare.gprValue
    rw [h.gpr]
    show (if ArmFull.Functions.IsZero (BitVec.setWidth 64 ((table e).gpr 0)[2]) = true
      then Table.destination _ (12#19) else _) = (table e).pc 1
    rw [BitVec.setWidth_eq]
    have x2 : ((table e).gpr 0)[2] = BitVec.ofNat 64 e.n := by
      rw [← ok.count]
      exact congrArg (fun g : Vector (BitVec 64) 31 => g[2]) (gpr_pre (by decide))
    rw [x2]
    change (if (BitVec.ofNat 64 e.n == 0#64) = true then _ else _) = _
    have pos := ok.pos
    have low := ok.low
    have ne : (BitVec.ofNat 64 e.n == 0#64) = false := beq_false_of_ne (by intro c; bv_omega)
    simp only [ne, Bool.false_eq_true, ↓reduceIte]
    rw [p0, p1]
    bv_omega
  · exact (gpr_pre (by decide)).trans (gpr_pre (by decide)).symm
  · rfl
  · exact (view_pre (by decide)).trans (view_pre (by decide)).symm
  · intro t c
    omega

/-- `cmp x0, x1`: the destination is above the source. -/
theorem pre1 : (table e).Block s₀ 1 1 := by
  have hw : (table e).word 1 = 0xeb01001f#32 := word_pre (by decide)
  have p1 := pcK (e := e) (k := 1) (by decide) 4#64 (by decide)
  have p2 := pcK (e := e) (k := 2) (by decide) 8#64 (by decide)
  walk_reg_at ok.valid, 0xeb01001f, hw, len_pre (by decide)
  · rw [p1, p2]
    bv_omega
  · rw [Vector.setIfInBounds_eq_of_size_le (by decide)]
    exact (gpr_pre (by decide)).trans (gpr_pre (by decide)).symm
  · rfl
  · exact (view_pre (by decide)).trans (view_pre (by decide)).symm
  · intro u fl _
    have g1 : (table e).gpr 1 = e.g0 := gpr_pre (by decide)
    rw [g1, cmpFlags] at fl
    have f := Lower.subsHigher e.g0[0] e.g0[1] ok.above
    exact ⟨fl.2.1.trans f.1, fl.2.2.1.trans f.2⟩

/-- `b.eq ret`: not taken. -/
theorem pre2 : (table e).Block s₀ 2 1 := by
  have hw : (table e).word 2 = 0x54000140#32 := word_pre (by decide)
  have lo := ok.entryLow
  have p2 := pcK (e := e) (k := 2) (by decide) 8#64 (by decide)
  have p3 := pcK (e := e) (k := 3) (by decide) 12#64 (by decide)
  walk_bcond_kept_at ok.valid, 0x54000140, hw, len_pre (by decide)
  · show (Table.destination _ (10#19)).toNat < _
    rw [p2, dest 8#64 48#64 _ (by decide +kernel)]
    bv_omega
  · intro s h
    have f : Conds 2 s := h.test
    show (if IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = true then _ else _) = _
    rw [Lower.notEq _ (f (Or.inl rfl)).1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [p2, p3]
    bv_omega
  · exact (gpr_pre (by decide)).trans (gpr_pre (by decide)).symm
  · rfl
  · exact (view_pre (by decide)).trans (view_pre (by decide)).symm
  · intro s t h kept _
    have f : Conds 2 s := h.test
    obtain ⟨z,c⟩ := f (Or.inl rfl)
    exact ⟨kept.1.2.2.2.1.trans z, kept.1.2.2.2.2.1.trans c⟩

/-- `b.cc forward`: not taken. -/
theorem pre3 : (table e).Block s₀ 3 1 := by
  have hw : (table e).word 3 = 0x54000143#32 := word_pre (by decide)
  have lo := ok.entryLow
  have p3 := pcK (e := e) (k := 3) (by decide) 12#64 (by decide)
  have p4 := pcK (e := e) (k := 4) (by decide) 16#64 (by decide)
  walk_branch_at ok.valid, 0x54000143, hw, len_pre (by decide)
  · show (Table.destination _ (10#19)).toNat < _
    rw [p3, dest 12#64 52#64 _ (by decide +kernel)]
    bv_omega
  · intro s h
    have f : Conds 3 s := h.test
    show (if IsaWitness.Forms.Impl.Forms.Conditional.holds 3#4 s.regs.PSTATE = true then
      Table.destination _ (10#19) else _) = _
    rw [Lower.carrySet _ (f (Or.inr rfl)).2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [p3, p4]
    bv_omega
  · exact (gpr_pre (by decide)).trans (gpr_pre (by decide)).symm
  · rfl
  · exact (view_pre (by decide)).trans (view_pre (by decide)).symm
  · intro t c
    omega

/-- `add x3, x0, x2`. -/
theorem pre4 : (table e).Block s₀ 4 1 := by
  have hw : (table e).word 4 = 0x8b020003#32 := word_pre (by decide)
  have p4 := pcK (e := e) (k := 4) (by decide) 16#64 (by decide)
  have p5 := pcK (e := e) (k := 5) (by decide) 20#64 (by decide)
  walk_reg_at ok.valid, 0x8b020003, hw, len_pre (by decide)
  · rw [p4, p5]
    bv_omega
  · rfl
  · rfl
  · rfl
  · exact fun u _ => condsOff (by omega) u

/-- `add x4, x1, x2`. -/
theorem pre5 : (table e).Block s₀ 5 1 := by
  have hw : (table e).word 5 = 0x8b020024#32 := word_pre (by decide)
  have p5 := pcK (e := e) (k := 5) (by decide) 20#64 (by decide)
  walk_reg_at ok.valid, 0x8b020024, hw, len_pre (by decide)
  · rw [p5, pc6 ok.pos]
    bv_omega
  · rfl
  · rfl
  · rfl
  · exact fun u _ => condsOff (by omega) u

/-- Everything before the return: `6n + 6` instructions. -/
theorem front : (table e).Block s₀ 0 (6 * e.n + 6) := by
  have head : (table e).Block s₀ 0 6 :=
    (((((pre0 ok).append (pre1 ok)).append (pre2 ok)).append (pre3 ok)).append (pre4 ok)).append
      (pre5 ok)
  have all := Table.Block.loop (post := 0) head
    (fun j hj => by rw [Nat.mul_comm]; exact trip ok hj) (Table.Block.nil _ _ _)
  rwa [show 6 + e.n * 6 + 0 = 6 * e.n + 6 by omega] at all

/-- The backward copy returns after `6n + 7` instructions; every destination byte holds the
original source byte and every low byte outside the destination range is as at entry. -/
theorem backwardCopy : ∃ t, (table e).Returned s₀ t ∧
    (∀ i < e.n, el0ReadByte? (seeReset t) (e.dst + BitVec.ofNat 64 i) =
      e.V (e.src + BitVec.ofNat 64 i)) ∧
    (∀ q, Untagged q → ¬ (q - e.dst).toNat < e.n → el0ReadByte? (seeReset t) q = e.V q) ∧
    t.regs.gpr[0] = e.dst := by
  have ck : ChecksFor (rebuildAvoid ++ fpLocs) (0xd65f03c0#32) :=
    ⟨by decide +kernel, by decide +kernel⟩
  have hw := word_last (e := e)
  have lo := ok.low
  have pos := ok.pos
  have inv : Inv e 0 (rowAt e (6 * e.n + 6)) := by
    obtain ⟨c,hc,h⟩ := head_inv ok (j := e.n - 1) (by omega)
    obtain rfl : c = 0 := by omega
    have s := h.step (by omega) ok.above ok.low (ok.readable 0 (by omega))
    rw [← head_succ (by omega)] at s
    rwa [show 6 + 6 * (e.n - 1 + 1) = 6 * e.n + 6 by omega] at s
  obtain ⟨t,ret,row⟩ := Table.returnLR ok.valid (i := 6 * e.n + 6) rfl ok.site (front ok) ok.start
    (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel)
    (by rw [hw]; decide +kernel) (by rw [hw]; exact ck.indirect rfl) inv.x30
    (by
      show e.g0[30] = pcAt e (6 * e.n + 7)
      unfold pcAt
      simp only [Nat.lt_irrefl, ↓reduceIte])
    (congrArg Prod.fst row_last).symm rfl (congrArg Prod.snd row_last).symm
    (fun t => condsOff (by show 4 ≤ 6 * e.n + 7; omega) t)
  have last : rowAt e (table e).len = rowAt e (6 * e.n + 6) := row_last
  refine ⟨t,ret,?_,?_,?_⟩
  · intro i hi
    rw [row.view _ (by show _ < _; bv_omega)]
    show (rowAt e (table e).len).2 _ = _
    rw [last]
    exact inv.done i (Nat.zero_le _) hi
  · intro q hq out
    rw [row.view q hq]
    show (rowAt e (table e).len).2 _ = _
    rw [last]
    exact inv.out q (fun c => out c.2)
  · rw [row.gpr]
    show (rowAt e (table e).len).1[0] = _
    rw [last]
    exact inv.x0

end

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove.Back
end
