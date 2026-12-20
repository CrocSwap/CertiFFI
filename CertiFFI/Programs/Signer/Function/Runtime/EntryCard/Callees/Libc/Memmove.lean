/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Loop
public import CertiFFI.Card.Walk.DecodeAt
public import CertiFFI.Card.Walk.ReadByte
public import CertiFFI.Card.Walk.BcondKept
public import CertiFFI.Card.Walk.Lower
public import CertiFFI.Card.Walk.MemoryDecode
public import CertiFFI.Card.Walk.Write
public import CertiFFI.Card.Walk.Terminal

/-! The forward-copy path of `__wrap_memmove` as a looped walk. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open SvebM1b KitL1 S3RebuildCfg CycleKeepsUserSplitPL KitMem
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal storeData)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The 21 words (stand-in for the generated listing). -/
def words : Nat → BitVec 32
  | 0 => 0xb4000182#32 | 1 => 0xeb01001f#32 | 2 => 0x54000140#32 | 3 => 0x54000143#32
  | 4 => 0x8b020003#32 | 5 => 0x8b020024#32 | 6 => 0xd1000463#32 | 7 => 0xd1000484#32
  | 8 => 0x39400085#32 | 9 => 0x39000065#32 | 10 => 0xd1000442#32 | 11 => 0xb5ffff62#32
  | 12 => 0xd65f03c0#32 | 13 => 0xaa0003e3#32 | 14 => 0x39400024#32 | 15 => 0x39000064#32
  | 16 => 0x91000421#32 | 17 => 0x91000463#32 | 18 => 0xd1000442#32 | 19 => 0xb5ffff62#32
  | _ => 0xd65f03c0#32

structure Ent where
  entry : BitVec 64
  g0 : Vector (BitVec 64) 31
  sp : BitVec 64
  V : Bytes
  n : Nat

namespace Ent
variable (e : Ent)

abbrev dst : BitVec 64 := e.g0[0]
abbrev src : BitVec 64 := e.g0[1]

/-- Static word index of trajectory row `k`. -/
def sidx (k : Nat) : Nat :=
  if k < 4 then k else if k = 4 then 13 else if k < 5 + 6 * e.n then 14 + (k - 5) % 6 else 20

def pcAt (k : Nat) : BitVec 64 :=
  if k < 6 * e.n + 6 then e.entry + BitVec.ofNat 64 (4 * e.sidx k) else e.g0[30]

abbrev Row := Vector (BitVec 64) 31 × Bytes

/-- One iteration position. -/
def body (r : Nat) (p : Row) : Row :=
  match r with
  | 0 => (p.1.setIfInBounds 4 (loadVal (LdrbImmU.dsz ⟨0,1,4⟩) (LdrbImmU.regsz ⟨0,1,4⟩) false
      (Sail.BitVec.castWidth ((p.2 p.1[1]).getD 0#8))), p.2)
  | 1 => (p.1, patch p.2 p.1[3] (dbytes (StrbImmU.dsz ⟨0,3,4⟩)) (fun i =>
      (Sail.BitVec.castWidth (storeData (StrbImmU.dsz ⟨0,3,4⟩) 4#5 (onGpr p.1)) :
        BitVec (dbytes (StrbImmU.dsz ⟨0,3,4⟩) * 8)).extractLsb' (8 * i) 8))
  | 2 => (p.1.setIfInBounds 1 (p.1[1] + 1#64), p.2)
  | 3 => (p.1.setIfInBounds 3 (p.1[3] + 1#64), p.2)
  | 4 => (p.1.setIfInBounds 2 (p.1[2] - 1#64), p.2)
  | _ => p

def step (k : Nat) (p : Row) : Row :=
  if k = 4 then (p.1.setIfInBounds 3 p.1[0], p.2)
  else if 5 ≤ k ∧ k < 5 + 6 * e.n then body ((k - 5) % 6) p else p

def rowAt : Nat → Row
  | 0 => (e.g0, e.V)
  | k + 1 => e.step k (rowAt k)

def Region (pc : BitVec 64) : Prop := ∃ k < 21, pc = e.entry + BitVec.ofNat 64 (4 * k)
def foot (q : BitVec 64) : Prop := InFootX e.dst e.n q

/-- After the compare: not equal, and lower. -/
def Conds (k : Nat) (t : State) : Prop :=
  (k = 2 ∨ k = 3) → t.regs.PSTATE.Z = 0#1 ∧ t.regs.PSTATE.C = 0#1

end Ent

def table (e : Ent) : Table where
  len := 6 * e.n + 6
  pc := e.pcAt
  word := fun k => words (e.sidx k)
  gpr := fun k => (e.rowAt k).1
  sp := fun _ => e.sp
  view := fun k => (e.rowAt k).2
  region := e.Region
  writes := e.foot
  ret := e.g0[30]
  test := Ent.Conds

variable {e : Ent} {s₀ : State}

theorem sidx_body {j r : Nat} (hj : j < e.n) (hr : r < 6) : e.sidx (5 + 6 * j + r) = 14 + r := by
  unfold Ent.sidx
  have a : ¬ 5 + 6 * j + r < 4 := by omega
  have b : ¬ 5 + 6 * j + r = 4 := by omega
  have c : 5 + 6 * j + r < 5 + 6 * e.n := by omega
  have d : (5 + 6 * j + r - 5) % 6 = r := by omega
  simp only [a, b, c, d, ↓reduceIte]

theorem rowAt_succ (k : Nat) : e.rowAt (k + 1) = e.step k (e.rowAt k) := rfl

theorem step_body {j r : Nat} (hj : j < e.n) (hr : r < 6) (p : Ent.Row) :
    e.step (5 + 6 * j + r) p = Ent.body r p := by
  unfold Ent.step
  have a : ¬ 5 + 6 * j + r = 4 := by omega
  have c : 5 ≤ 5 + 6 * j + r ∧ 5 + 6 * j + r < 5 + 6 * e.n := by omega
  have d : (5 + 6 * j + r - 5) % 6 = r := by omega
  simp only [a, c, d, and_self, ↓reduceIte]

theorem word_body {j r : Nat} (hj : j < e.n) (hr : r < 6) :
    (table e).word (5 + 6 * j + r) = words (14 + r) := by
  show words (e.sidx (5 + 6 * j + r)) = _
  rw [sidx_body hj hr]

theorem pc_body {j r : Nat} (hj : j < e.n) (hr : r < 6) :
    (table e).pc (5 + 6 * j + r) = e.entry + BitVec.ofNat 64 (4 * (14 + r)) := by
  show e.pcAt (5 + 6 * j + r) = _
  unfold Ent.pcAt
  have lt : 5 + 6 * j + r < 6 * e.n + 6 := by omega
  simp only [lt, ↓reduceIte, sidx_body hj hr]

theorem row_pos {j r : Nat} (hj : j < e.n) (hr : r < 6) :
    e.rowAt (5 + 6 * j + r + 1) = Ent.body r (e.rowAt (5 + 6 * j + r)) := by
  rw [rowAt_succ, step_body hj hr]

/-- The five effects of one iteration. -/
def iter (p : Ent.Row) : Ent.Row := Ent.body 4 (Ent.body 3 (Ent.body 2 (Ent.body 1 (Ent.body 0 p))))

theorem head_succ {j : Nat} (hj : j < e.n) :
    e.rowAt (5 + 6 * (j + 1)) = iter (e.rowAt (5 + 6 * j)) := by
  have h0 : e.rowAt (5 + 6 * j + 1) = _ := row_pos hj (r := 0) (by decide)
  have h1 : e.rowAt (5 + 6 * j + 2) = _ := row_pos hj (r := 1) (by decide)
  have h2 : e.rowAt (5 + 6 * j + 3) = _ := row_pos hj (r := 2) (by decide)
  have h3 : e.rowAt (5 + 6 * j + 4) = _ := row_pos hj (r := 3) (by decide)
  have h4 : e.rowAt (5 + 6 * j + 5) = _ := row_pos hj (r := 4) (by decide)
  have h5 : e.rowAt (5 + 6 * j + 6) = _ := row_pos hj (r := 5) (by decide)
  have eq : 5 + 6 * (j + 1) = 5 + 6 * j + 6 := by omega
  rw [eq, h5, h4, h3, h2, h1, h0]
  rfl

/-- Registers and bytes at the head of iteration `j`. -/
structure Inv (e : Ent) (j : Nat) (p : Ent.Row) : Prop where
  x0 : p.1[0] = e.dst
  x1 : p.1[1] = e.src + BitVec.ofNat 64 j
  x2 : p.1[2] = e.g0[2] - BitVec.ofNat 64 j
  x3 : p.1[3] = e.dst + BitVec.ofNat 64 j
  x30 : p.1[30] = e.g0[30]
  out : ∀ q, ¬ (q - e.dst).toNat < j → p.2 q = e.V q

theorem rows_start {k : Nat} (hk : k ≤ 4) : e.rowAt k = (e.g0, e.V) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rowAt_succ, ih (by omega)]
    unfold Ent.step
    have a : ¬ k = 4 := by omega
    have b : ¬ (5 ≤ k ∧ k < 5 + 6 * e.n) := by omega
    simp only [a, b, ↓reduceIte]

theorem inv_zero : Inv e 0 (e.rowAt 5) := by
  have h : e.rowAt 5 = (e.g0.setIfInBounds 3 e.g0[0], e.V) := by
    show e.step 4 (e.rowAt 4) = _
    rw [rows_start (Nat.le_refl 4)]
    rfl
  rw [h]
  refine ⟨?_,?_,?_,?_,?_,fun _ _ => rfl⟩ <;> simp

theorem Inv.step {j : Nat} {p : Ent.Row} (h : Inv e j p) (lt : j < 2^64) : Inv e (j+1) (iter p) := by
  obtain ⟨g,V⟩ := p
  obtain ⟨h0,h1,h2,h3,h30,out⟩ := h
  simp only at h0 h1 h2 h3 h30 out
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [iter, Ent.body, h0]
  · simp [iter, Ent.body, h1]
    bv_omega
  · simp [iter, Ent.body, h2]
    bv_omega
  · simp [iter, Ent.body, h3]
    bv_omega
  · simp [iter, Ent.body, h30]
  · intro q hq
    have ne : ¬ (q - g[3]).toNat < 1 := by
      rw [h3]
      intro c
      apply hq
      have : q = e.dst + BitVec.ofNat 64 j := by bv_omega
      rw [this]
      bv_omega
    have kq := out q (by omega)
    simp [iter, Ent.body, patch, kq]
    intro c
    exact (ne (by rw [BitVec.toNat_sub]; exact c)).elim

theorem inv_head {j : Nat} (hj : j ≤ e.n) (small : e.n < 2^64) : Inv e j (e.rowAt (5 + 6 * j)) := by
  induction j with
  | zero => exact inv_zero
  | succ j ih =>
    rw [head_succ (by omega)]
    exact (ih (by omega)).step (by omega)

/-- Entry facts for the forward copy of `n > 0` bytes from `src` down to a lower `dst`. -/
structure Ok (e : Ent) (s₀ : State) : Prop where
  valid : (table e).Valid
  pos : 0 < e.n
  count : e.g0[2] = BitVec.ofNat 64 e.n
  below : e.dst.toNat < e.src.toNat
  low : e.src.toNat + e.n ≤ 2^55
  entryLow : e.entry.toNat + 84 ≤ 2^55
  readable : ∀ j < e.n, ∃ b, e.V (e.src + BitVec.ofNat 64 j) = some b
  normal : ∀ j < e.n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
    (e.src + BitVec.ofNat 64 j)
  store : ∀ j < e.n, StoreAccess s₀ (e.dst + BitVec.ofNat 64 j) 1
  site : (table e).ReturnSite s₀
  start : (table e).At s₀ 0 s₀

theorem aligned1 (b : BitVec 64) : Mem.Store.isAligned b 1 = true := by
  simp [Mem.Store.isAligned, Nat.mod_one]

theorem condsOff {k : Nat} (hk : 4 ≤ k) (t : State) : Ent.Conds k t := by
  intro h
  omega

theorem len_body {j r : Nat} (hj : j < e.n) (hr : r < 6) : 5 + 6 * j + r + 1 < (table e).len := by
  show _ < 6 * e.n + 6
  omega

theorem pc_step {j r : Nat} (hj : j < e.n) (hr : r < 5) :
    (table e).pc (5 + 6 * j + r) + 4#64 = (table e).pc (5 + 6 * j + r + 1) := by
  have b : (table e).pc (5 + 6 * j + r + 1) = _ := pc_body hj (r := r + 1) (by omega)
  rw [pc_body hj (by omega), b]
  bv_omega

theorem gpr_step {j r : Nat} (hj : j < e.n) (hr : r < 6) :
    (table e).gpr (5 + 6 * j + r + 1) = (Ent.body r (e.rowAt (5 + 6 * j + r))).1 :=
  congrArg Prod.fst (row_pos hj hr)

theorem view_step {j r : Nat} (hj : j < e.n) (hr : r < 6) :
    (table e).view (5 + 6 * j + r + 1) = (Ent.body r (e.rowAt (5 + 6 * j + r))).2 :=
  congrArg Prod.snd (row_pos hj hr)

section
variable (ok : Ok e s₀)
include ok

/-- `add x1, x1, #1`. -/
theorem row2 {j : Nat} (hj : j < e.n) : (table e).Block s₀ (5 + 6 * j + 2) 1 := by
  have hw : (table e).word (5 + 6 * j + 2) = 0x91000421#32 := word_body hj (by decide)
  walk_reg_at ok.valid, 0x91000421, hw, len_body hj (by decide)
  · exact pc_step hj (by decide)
  · exact Eq.trans (by rfl) (gpr_step hj (r := 2) (by decide)).symm
  · rfl
  · exact Eq.trans (by rfl) (view_step hj (r := 2) (by decide)).symm
  · exact fun u _ => condsOff (by omega) u

/-- `add x3, x3, #1`. -/
theorem row3 {j : Nat} (hj : j < e.n) : (table e).Block s₀ (5 + 6 * j + 3) 1 := by
  have hw : (table e).word (5 + 6 * j + 3) = 0x91000463#32 := word_body hj (by decide)
  walk_reg_at ok.valid, 0x91000463, hw, len_body hj (by decide)
  · exact pc_step hj (by decide)
  · exact Eq.trans (by rfl) (gpr_step hj (r := 3) (by decide)).symm
  · rfl
  · exact Eq.trans (by rfl) (view_step hj (r := 3) (by decide)).symm
  · exact fun u _ => condsOff (by omega) u

/-- `sub x2, x2, #1`. -/
theorem row4 {j : Nat} (hj : j < e.n) : (table e).Block s₀ (5 + 6 * j + 4) 1 := by
  have hw : (table e).word (5 + 6 * j + 4) = 0xd1000442#32 := word_body hj (by decide)
  walk_reg_at ok.valid, 0xd1000442, hw, len_body hj (by decide)
  · exact pc_step hj (by decide)
  · exact Eq.trans (by rfl) (gpr_step hj (r := 4) (by decide)).symm
  · rfl
  · exact Eq.trans (by rfl) (view_step hj (r := 4) (by decide)).symm
  · exact fun u _ => condsOff (by omega) u

theorem head_inv {j : Nat} (hj : j < e.n) : Inv e j (e.rowAt (5 + 6 * j)) :=
  inv_head (Nat.le_of_lt hj) (by have := ok.low; omega)

theorem read0 {j : Nat} (hj : j < e.n) :
    (table e).ReadAt s₀ (5 + 6 * j) (e.rowAt (5 + 6 * j)).1[1] 1
      (((e.rowAt (5 + 6 * j)).2 (e.rowAt (5 + 6 * j)).1[1]).getD 0#8) := by
  have inv := head_inv ok hj
  have lo := ok.low
  have bl := ok.below
  obtain ⟨b,hb⟩ := ok.readable j hj
  have val : (e.rowAt (5 + 6 * j)).2 (e.rowAt (5 + 6 * j)).1[1] = some b := by
    rw [inv.x1, inv.out _ (by bv_omega), hb]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    show (e.rowAt (5 + 6 * j)).2 _ = _
    rw [BitVec.add_zero, val]
    simp
  · intro i hi
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero, inv.x1]
    exact ok.normal j hj
  · rw [inv.x1]
    bv_omega

/-- `ldrb w4, [x1]`. -/
theorem row0 {j : Nat} (hj : j < e.n) : (table e).Block s₀ (5 + 6 * j) 1 := by
  have hw : (table e).word (5 + 6 * j) = 0x39400024#32 := word_body hj (r := 0) (by decide)
  have hi : 5 + 6 * j + 1 < (table e).len := len_body hj (r := 0) (by decide)
  walk_byte_at ok.valid, 0x39400024, hw, hi, read0 ok hj

  · have o : LdrbImmU.offset ⟨0,1,4⟩ = 0#64 := by decide
    rw [o, BitVec.add_zero]
    simp [Table.base, rd64G]
    rfl
  · exact aligned1 _
  · exact pc_step hj (r := 0) (by decide)
  · exact Eq.trans (by rfl) (gpr_step hj (r := 0) (by decide)).symm
  · rfl
  · exact Eq.trans (by rfl) (view_step hj (r := 0) (by decide)).symm
  · exact fun u => condsOff (by omega) u

omit ok in
theorem pos1 {j : Nat} (hj : j < e.n) :
    e.rowAt (5 + 6 * j + 1) = Ent.body 0 (e.rowAt (5 + 6 * j)) := row_pos hj (r := 0) (by decide)

theorem write1 {j : Nat} (hj : j < e.n) :
    (table e).WriteAt s₀ (e.rowAt (5 + 6 * j + 1)).1[3] 1 := by
  have inv := head_inv ok hj
  have eq : (e.rowAt (5 + 6 * j + 1)).1[3] = e.dst + BitVec.ofNat 64 j := by
    rw [pos1 hj, ← inv.x3]
    simp [Ent.body]
  rw [eq]
  refine ⟨ok.store j hj,?_⟩
  rintro q ⟨i,hi,rfl⟩
  obtain rfl : i = 0 := by omega
  exact ⟨j,hj,by simp⟩

/-- `strb w4, [x3]`. -/
theorem row1 {j : Nat} (hj : j < e.n) : (table e).Block s₀ (5 + 6 * j + 1) 1 := by
  have hw : (table e).word (5 + 6 * j + 1) = 0x39000064#32 := word_body hj (by decide)
  walk_byte_at ok.valid, 0x39000064, hw, len_body hj (by decide), write1 ok hj
  · have o : StrbImmU.offset ⟨0,3,4⟩ = 0#64 := by decide
    rw [o, BitVec.add_zero]
    simp [Table.base, rd64G]
    rfl
  · exact aligned1 _
  · exact pc_step hj (r := 1) (by decide)
  · exact Eq.trans (by rfl) (gpr_step hj (r := 1) (by decide)).symm
  · rfl
  · exact Eq.trans (by rfl) (view_step hj (r := 1) (by decide)).symm
  · exact fun _ u _ _ => condsOff (by omega) u

omit ok in
theorem pos5 {j : Nat} (hj : j < e.n) :
    e.rowAt (5 + 6 * j + 5) = iter (e.rowAt (5 + 6 * j)) := by
  have h0 : e.rowAt (5 + 6 * j + 1) = _ := row_pos hj (r := 0) (by decide)
  have h1 : e.rowAt (5 + 6 * j + 2) = _ := row_pos hj (r := 1) (by decide)
  have h2 : e.rowAt (5 + 6 * j + 3) = _ := row_pos hj (r := 2) (by decide)
  have h3 : e.rowAt (5 + 6 * j + 4) = _ := row_pos hj (r := 3) (by decide)
  have h4 : e.rowAt (5 + 6 * j + 5) = _ := row_pos hj (r := 4) (by decide)
  rw [h4, h3, h2, h1, h0]
  rfl

omit ok in
/-- Where the closing branch lands: the loop head again, or the return. -/
theorem pc_after {j : Nat} (hj : j < e.n) :
    (table e).pc (5 + 6 * j + 5 + 1) =
      if j + 1 = e.n then e.entry + 80#64 else e.entry + 56#64 := by
  show e.pcAt (5 + 6 * j + 5 + 1) = _
  unfold Ent.pcAt Ent.sidx
  by_cases last : j + 1 = e.n
  · have a : 5 + 6 * j + 5 + 1 < 6 * e.n + 6 := by omega
    have b : ¬ 5 + 6 * j + 5 + 1 < 4 := by omega
    have c : ¬ 5 + 6 * j + 5 + 1 = 4 := by omega
    have d : ¬ 5 + 6 * j + 5 + 1 < 5 + 6 * e.n := by omega
    simp only [a, b, c, d, last, ↓reduceIte]
  · have a : 5 + 6 * j + 5 + 1 < 6 * e.n + 6 := by omega
    have b : ¬ 5 + 6 * j + 5 + 1 < 4 := by omega
    have c : ¬ 5 + 6 * j + 5 + 1 = 4 := by omega
    have d : 5 + 6 * j + 5 + 1 < 5 + 6 * e.n := by omega
    have m : (5 + 6 * j + 5 + 1 - 5) % 6 = 0 := by omega
    simp only [a, b, c, d, m, last, ↓reduceIte]

omit ok in
theorem dest5 {j : Nat} (hj : j < e.n) :
    Table.destination ((table e).pc (5 + 6 * j + 5)) (524283#19) = e.entry + 56#64 := by
  rw [pc_body hj (by decide)]
  unfold Table.destination
  rw [BitVec.add_assoc]
  exact congrArg _ (by decide +kernel)

/-- `cbnz x2, head`. -/
theorem row5 {j : Nat} (hj : j < e.n) : (table e).Block s₀ (5 + 6 * j + 5) 1 := by
  have hw : (table e).word (5 + 6 * j + 5) = 0xb5ffff62#32 := word_body hj (by decide)
  walk_branch_at ok.valid, 0xb5ffff62, hw, len_body hj (by decide)
  · show (Table.destination _ (524283#19)).toNat < _
    rw [dest5 hj]
    have := ok.entryLow
    bv_omega
  · intro s h
    unfold Forms.Branch.Compare.operand Forms.Branch.Compare.gprValue
    rw [h.gpr]
    have x2 : ((table e).gpr (5 + 6 * j + 5))[2] =
        BitVec.ofNat 64 e.n - BitVec.ofNat 64 (j + 1) := by
      show (e.rowAt (5 + 6 * j + 5)).1[2] = _
      rw [pos5 hj, ← ok.count]
      exact ((head_inv ok hj).step (by have := ok.low; omega)).x2
    have lo := ok.low
    show (if ArmFull.Functions.IsZero (BitVec.setWidth 64 ((table e).gpr (5 + 6 * j + 5))[2]) = true
      then _ else Table.destination _ (524283#19)) = _
    rw [x2, dest5 hj, pc_after hj, pc_body hj (by decide), BitVec.setWidth_eq]
    change (if (BitVec.ofNat 64 e.n - BitVec.ofNat 64 (j + 1) == 0#64) = true then _ else _) = _
    by_cases last : j + 1 = e.n
    · simp only [last, BitVec.sub_self, BEq.rfl, ↓reduceIte]
      bv_omega
    · have ne : (BitVec.ofNat 64 e.n - BitVec.ofNat 64 (j + 1) == 0#64) = false :=
        beq_false_of_ne (by intro c; bv_omega)
      simp only [last, ne, ↓reduceIte, Bool.false_eq_true]
  · exact (gpr_step hj (r := 5) (by decide)).symm
  · rfl
  · exact (view_step hj (r := 5) (by decide)).symm
  · exact fun u => condsOff (by omega) u

omit ok in
theorem word_pre {k : Nat} (hk : k ≤ 4) :
    (table e).word k = words (if k < 4 then k else 13) := by
  show words (e.sidx k) = _
  unfold Ent.sidx
  by_cases a : k < 4
  · simp only [a, ↓reduceIte]
  · have b : k = 4 := by omega
    simp only [b, ↓reduceIte]

omit ok in
theorem pc_pre {k : Nat} (hk : k ≤ 4) :
    (table e).pc k = e.entry + BitVec.ofNat 64 (4 * (if k < 4 then k else 13)) := by
  show e.pcAt k = _
  unfold Ent.pcAt Ent.sidx
  have lt : k < 6 * e.n + 6 := by omega
  by_cases a : k < 4
  · simp only [lt, a, ↓reduceIte]
  · obtain rfl : k = 4 := by omega
    simp only [lt, a, ↓reduceIte]

omit ok in
theorem len_pre {k : Nat} (hk : k ≤ 4) : k + 1 < (table e).len := by
  show _ < 6 * e.n + 6
  omega

omit ok in
theorem gpr_pre {k : Nat} (hk : k ≤ 4) : (table e).gpr k = e.g0 :=
  congrArg Prod.fst (rows_start hk)

omit ok in
theorem view_pre {k : Nat} (hk : k ≤ 4) : (table e).view k = e.V :=
  congrArg Prod.snd (rows_start hk)

omit ok in
theorem pcK {k : Nat} (hk : k ≤ 4) (c : BitVec 64)
    (eq : BitVec.ofNat 64 (4 * (if k < 4 then k else 13)) = c) : (table e).pc k = e.entry + c := by
  rw [pc_pre hk, eq]

omit ok in
theorem pc5 (pos : 0 < e.n) : (table e).pc 5 = e.entry + 56#64 :=
  pc_body (j := 0) pos (r := 0) (by decide)

omit ok in
theorem dest (c d : BitVec 64) {n : Nat} (imm : BitVec n)
    (eq : c + sign_extend (imm +++ 0#2) 64 = d) :
    Table.destination (e.entry + c) imm = e.entry + d := by
  unfold Table.destination
  rw [BitVec.add_assoc, eq]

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

omit ok in
theorem cmpFlags (g : Vector (BitVec 64) 31) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.result true true ⟨1,0,1,0,0,31⟩ (onGpr g)).2 =
      (ArmFull.Functions.AddWithCarry g[0] (~~~g[1]) 1#1).2 := by
  simp [IsaWitness.Forms.Impl.Forms.AddSubShift.result, KitL1.rd64_G, KitL1.rd64G,
    KitL1.onGpr, IsaWitness.Forms.Impl.Forms.AddSubShift.decShift,
    IsaWitness.Forms.Impl.Forms.AddSubShift.shiftV,
    IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
    IsaWitness.Forms.Impl.Forms.AddSubImm.cin]
  rw [show g[1] <<< (0 : Int) = g[1] from BitVec.shiftLeft_zero g[1]]

/-- `cmp x0, x1`: the destination is below the source. -/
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
    have f := Lower.subs e.g0[0] e.g0[1] ok.below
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
    have f : Ent.Conds 2 s := h.test
    show (if IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = true then _ else _) = _
    rw [Lower.notEq _ (f (Or.inl rfl)).1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [p2, p3]
    bv_omega
  · exact (gpr_pre (by decide)).trans (gpr_pre (by decide)).symm
  · rfl
  · exact (view_pre (by decide)).trans (view_pre (by decide)).symm
  · intro s t h kept _
    have f : Ent.Conds 2 s := h.test
    obtain ⟨z,c⟩ := f (Or.inl rfl)
    exact ⟨kept.1.2.2.2.1.trans z, kept.1.2.2.2.2.1.trans c⟩

/-- `b.cc forward`: taken. -/
theorem pre3 : (table e).Block s₀ 3 1 := by
  have hw : (table e).word 3 = 0x54000143#32 := word_pre (by decide)
  have lo := ok.entryLow
  have p3 := pcK (e := e) (k := 3) (by decide) 12#64 (by decide)
  have p4 := pcK (e := e) (k := 4) (by decide) 52#64 (by decide)
  walk_branch_at ok.valid, 0x54000143, hw, len_pre (by decide)
  · show (Table.destination _ (10#19)).toNat < _
    rw [p3, dest 12#64 52#64 _ (by decide +kernel)]
    bv_omega
  · intro s h
    have f : Ent.Conds 3 s := h.test
    show (if IsaWitness.Forms.Impl.Forms.Conditional.holds 3#4 s.regs.PSTATE = true then
      Table.destination _ (10#19) else _) = _
    rw [Lower.carryClear _ (f (Or.inr rfl)).2]
    simp only [↓reduceIte]
    rw [p3, p4, dest 12#64 52#64 _ (by decide +kernel)]
  · exact (gpr_pre (by decide)).trans (gpr_pre (by decide)).symm
  · rfl
  · exact (view_pre (by decide)).trans (view_pre (by decide)).symm
  · intro t c
    omega

omit ok in
theorem copyX (g : Vector (BitVec 64) 31) :
    (Forms.LogicalShift.result .LogicalOp_ORR false
      (Forms.LogicalShift.Orr.operands ⟨1,0,0,0,31,3⟩) (onGpr g)).1 = g[0] := by
  change (0#64 ||| (rd64G 0 g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, BitVec.zero_or]
  rfl

/-- `mov x3, x0`. -/
theorem pre4 : (table e).Block s₀ 4 1 := by
  have hw : (table e).word 4 = 0xaa0003e3#32 := word_pre (by decide)
  have p4 := pcK (e := e) (k := 4) (by decide) 52#64 (by decide)
  walk_reg_at ok.valid, 0xaa0003e3, hw, len_pre (by decide)
  · rw [p4, pc5 ok.pos]
    bv_omega
  · rw [copyX]
    rfl
  · rfl
  · rfl
  · exact fun u _ => condsOff (by omega) u

/-- One trip round the loop. -/
theorem trip {j : Nat} (hj : j < e.n) : (table e).Block s₀ (5 + 6 * j) 6 :=
  (((((row0 ok hj).append (row1 ok hj)).append (row2 ok hj)).append (row3 ok hj)).append
    (row4 ok hj)).append (row5 ok hj)

/-- Everything before the return: `6n + 5` instructions. -/
theorem front : (table e).Block s₀ 0 (6 * e.n + 5) := by
  have head : (table e).Block s₀ 0 5 :=
    ((((pre0 ok).append (pre1 ok)).append (pre2 ok)).append (pre3 ok)).append (pre4 ok)
  have all := Table.Block.loop (post := 0) head
    (fun j hj => by rw [Nat.mul_comm]; exact trip ok hj) (Table.Block.nil _ _ _)
  rwa [show 5 + e.n * 6 + 0 = 6 * e.n + 5 by omega] at all

omit ok in
theorem word_last : (table e).word (6 * e.n + 5) = 0xd65f03c0#32 := by
  show words (e.sidx (6 * e.n + 5)) = _
  unfold Ent.sidx
  have a : ¬ 6 * e.n + 5 < 4 := by omega
  have b : ¬ 6 * e.n + 5 = 4 := by omega
  have c : ¬ 6 * e.n + 5 < 5 + 6 * e.n := by omega
  simp only [a, b, c, ↓reduceIte]
  rfl

omit ok in
theorem row_last : e.rowAt (6 * e.n + 5 + 1) = e.rowAt (6 * e.n + 5) := by
  rw [rowAt_succ]
  unfold Ent.step
  have a : ¬ 6 * e.n + 5 = 4 := by omega
  have b : ¬ (5 ≤ 6 * e.n + 5 ∧ 6 * e.n + 5 < 5 + 6 * e.n) := by omega
  simp only [a, b, ↓reduceIte]

/-- The forward copy returns after `6n + 6` instructions with the table's last row. -/
theorem forward : ∃ t, (table e).Returned s₀ t ∧ (table e).Row (table e).len t := by
  have ck : ChecksFor (rebuildAvoid ++ fpLocs) (0xd65f03c0#32) :=
    ⟨by decide +kernel, by decide +kernel⟩
  have hw := word_last (e := e)
  have small : e.n < 2^64 := by have := ok.low; omega
  refine Table.returnLR ok.valid (i := 6 * e.n + 5) rfl ok.site (front ok) ok.start
    (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel)
    (by rw [hw]; decide +kernel) (by rw [hw]; exact ck.indirect rfl) ?_ ?_ ?_ rfl ?_
    (fun t => condsOff (by show 4 ≤ 6 * e.n + 6; omega) t)
  · show (e.rowAt (6 * e.n + 5)).1[30] = e.g0[30]
    rw [show 6 * e.n + 5 = 5 + 6 * e.n by omega]
    exact (inv_head (Nat.le_refl _) small).x30
  · show e.g0[30] = e.pcAt (6 * e.n + 6)
    unfold Ent.pcAt
    simp only [Nat.lt_irrefl, ↓reduceIte]
  · exact (congrArg Prod.fst row_last).symm
  · exact (congrArg Prod.snd row_last).symm

end

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove
end
