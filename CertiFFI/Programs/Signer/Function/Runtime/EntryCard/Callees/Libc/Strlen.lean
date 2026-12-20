/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.Memmove
public import CertiFFI.Card.Walk.WalkBytePost
public import CertiFFI.Card.Walk.WalkSub

/-! `__wrap_strlen` as a looped walk: the string at `x0` has its first zero byte at index `n`
(scratch). -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Strlen
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove
open SvebM1b KitL1 S3RebuildCfg CycleKeepsUserSplitPL KitMem
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal storeData)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The six words (stand-in for a generated listing). -/
def words : Nat → BitVec 32
  | 0 => 0xaa0003e1#32
  | 1 => 0x38401424#32
  | 2 => 0xb5ffffe4#32
  | 3 => 0xcb000020#32
  | 4 => 0xd1000400#32
  | _ => 0xd65f03c0#32

/-- Static word index of trajectory row `k` for `T` trips round the loop. -/
def sidx (T k : Nat) : Nat :=
  if k < 1 then 0
  else if k < 1 + 2 * T then 1 + (k - 1) % 2 else 3 + (k - (1 + 2 * T))

def pcAt (base ret : BitVec 64) (T k : Nat) :=
  if k < 2 * T + 4 then base + BitVec.ofNat 64 (4 * sidx T k) else ret

-- `e.n` is the index of the first zero byte; the loop makes `e.n + 1` trips.
variable (e : Ent)

/-- The value `ldrb` leaves in `x4` for a byte. -/
def wide (b : BitVec 8) : BitVec 64 := loadVal 8 32 false (Sail.BitVec.castWidth b)

/-- One iteration position. -/
def body (r : Nat) (p : Ent.Row) : Ent.Row :=
  match r with
  | 0 => ((p.1.setIfInBounds 4 (wide ((p.2 p.1[1]).getD 0#8))).setIfInBounds 1 (p.1[1] + 1#64), p.2)
  | _ => p

def step (k : Nat) (p : Ent.Row) : Ent.Row :=
  if k = 0 then (p.1.setIfInBounds 1 p.1[0], p.2)
  else if k < 1 + 2 * (e.n + 1) then body ((k - 1) % 2) p
  else if k = 2 * e.n + 3 then (p.1.setIfInBounds 0 (p.1[1] - p.1[0]), p.2)
  else if k = 2 * e.n + 4 then (p.1.setIfInBounds 0 (p.1[0] - 1#64), p.2)
  else p

def rowAt : Nat → Ent.Row
  | 0 => (e.g0, e.V)
  | k + 1 => step e k (rowAt k)

def Region (pc : BitVec 64) : Prop := ∃ k < 6, pc = e.entry + BitVec.ofNat 64 (4 * k)

def table : Table where
  len := 2 * e.n + 6
  pc := pcAt e.entry e.g0[30] (e.n + 1)
  word := fun k => words (sidx (e.n + 1) k)
  gpr := fun k => (rowAt e k).1
  sp := fun _ => e.sp
  view := fun k => (rowAt e k).2
  region := Region e
  writes := fun _ => False
  ret := e.g0[30]
  test := fun _ _ => True

variable {e} {s₀ : State}

theorem sidx_body {j r : Nat} (hj : j ≤ e.n) (hr : r < 2) :
    sidx (e.n + 1) (1 + 2 * j + r) = 1 + r := by
  unfold sidx
  have a : ¬ 1 + 2 * j + r < 1 := by omega
  have c : 1 + 2 * j + r < 1 + 2 * (e.n + 1) := by omega
  have d : (1 + 2 * j + r - 1) % 2 = r := by omega
  simp only [a, c, d, ↓reduceIte]

theorem sidx_tail {r : Nat} (hr : r < 3) : sidx (e.n + 1) (2 * e.n + 3 + r) = 3 + r := by
  unfold sidx
  have a : ¬ 2 * e.n + 3 + r < 1 := by omega
  have c : ¬ 2 * e.n + 3 + r < 1 + 2 * (e.n + 1) := by omega
  have d : 2 * e.n + 3 + r - (1 + 2 * (e.n + 1)) = r := by omega
  simp only [a, c, d, ↓reduceIte]

theorem rowAt_succ (k : Nat) : rowAt e (k + 1) = step e k (rowAt e k) := rfl

theorem step_body {j r : Nat} (hj : j ≤ e.n) (hr : r < 2) (p : Ent.Row) :
    step e (1 + 2 * j + r) p = body r p := by
  unfold step
  have a : ¬ 1 + 2 * j + r = 0 := by omega
  have c : 1 + 2 * j + r < 1 + 2 * (e.n + 1) := by omega
  have d : (1 + 2 * j + r - 1) % 2 = r := by omega
  simp only [a, c, d, ↓reduceIte]

theorem word_body {j r : Nat} (hj : j ≤ e.n) (hr : r < 2) :
    (table e).word (1 + 2 * j + r) = words (1 + r) := by
  show words (sidx (e.n + 1) (1 + 2 * j + r)) = _
  rw [sidx_body hj hr]

theorem word_tail {r : Nat} (hr : r < 3) : (table e).word (2 * e.n + 3 + r) = words (3 + r) := by
  show words (sidx (e.n + 1) (2 * e.n + 3 + r)) = _
  rw [sidx_tail hr]

theorem pc_body {j r : Nat} (hj : j ≤ e.n) (hr : r < 2) :
    (table e).pc (1 + 2 * j + r) = e.entry + BitVec.ofNat 64 (4 * (1 + r)) := by
  show pcAt e.entry e.g0[30] (e.n + 1) (1 + 2 * j + r) = _
  unfold pcAt
  have lt : 1 + 2 * j + r < 2 * (e.n + 1) + 4 := by omega
  simp only [lt, ↓reduceIte, sidx_body hj hr]

theorem pc_tail {r : Nat} (hr : r < 3) :
    (table e).pc (2 * e.n + 3 + r) = e.entry + BitVec.ofNat 64 (4 * (3 + r)) := by
  show pcAt e.entry e.g0[30] (e.n + 1) (2 * e.n + 3 + r) = _
  unfold pcAt
  have lt : 2 * e.n + 3 + r < 2 * (e.n + 1) + 4 := by omega
  simp only [lt, ↓reduceIte, sidx_tail hr]

theorem pc_end : (table e).pc (2 * e.n + 6) = e.g0[30] := by
  show pcAt e.entry e.g0[30] (e.n + 1) (2 * e.n + 6) = _
  unfold pcAt
  have lt : ¬ 2 * e.n + 6 < 2 * (e.n + 1) + 4 := by omega
  simp only [lt, ↓reduceIte]

theorem pc0 : (table e).pc 0 = e.entry + 0#64 := by
  show pcAt e.entry e.g0[30] (e.n + 1) 0 = _
  unfold pcAt sidx
  have lt : 0 < 2 * (e.n + 1) + 4 := by omega
  simp only [lt, ↓reduceIte]
  rfl

theorem row_pos {j r : Nat} (hj : j ≤ e.n) (hr : r < 2) :
    rowAt e (1 + 2 * j + r + 1) = body r (rowAt e (1 + 2 * j + r)) := by
  rw [rowAt_succ, step_body hj hr]

theorem pos1 {j : Nat} (hj : j ≤ e.n) :
    rowAt e (1 + 2 * j + 1) = body 0 (rowAt e (1 + 2 * j)) := row_pos hj (r := 0) (by decide)

theorem head_succ {j : Nat} (hj : j ≤ e.n) :
    rowAt e (1 + 2 * (j + 1)) = body 0 (rowAt e (1 + 2 * j)) := by
  have h : rowAt e (1 + 2 * j + 2) = _ := row_pos hj (r := 1) (by decide)
  rw [show 1 + 2 * (j + 1) = 1 + 2 * j + 2 by omega, h, pos1 hj]
  rfl

theorem at1 : rowAt e 1 = (e.g0.setIfInBounds 1 e.g0[0], e.V) := rfl

/-- Registers at the head of trip `j`. -/
structure Inv (e : Ent) (j : Nat) (p : Ent.Row) : Prop where
  x0 : p.1[0] = e.g0[0]
  x1 : p.1[1] = e.g0[0] + BitVec.ofNat 64 j
  x30 : p.1[30] = e.g0[30]
  view : p.2 = e.V

theorem Inv.step {j : Nat} {p : Ent.Row} (h : Inv e j p) : Inv e (j + 1) (body 0 p) := by
  obtain ⟨g,V⟩ := p
  obtain ⟨h0,h1,h30,hv⟩ := h
  simp only at h0 h1 h30 hv
  refine ⟨?_,?_,?_,hv⟩
  · simp [body, h0]
  · simp [body]
    rw [h1, BitVec.ofNat_add, BitVec.add_assoc]
  · simp [body, h30]

theorem head_inv {j : Nat} (hj : j ≤ e.n + 1) : Inv e j (rowAt e (1 + 2 * j)) := by
  induction j with
  | zero =>
    show Inv e 0 (rowAt e 1)
    rw [at1]
    refine ⟨?_,?_,?_,rfl⟩ <;> simp
  | succ j ih =>
    rw [head_succ (by omega)]
    exact (ih (by omega)).step

/-- `x4` after the load of trip `j`. -/
theorem x4_at {j : Nat} (hj : j ≤ e.n) {b : BitVec 8}
    (hb : e.V (e.g0[0] + BitVec.ofNat 64 j) = some b) :
    ((table e).gpr (1 + 2 * j + 1))[4] = wide b := by
  have inv := head_inv (e := e) (j := j) (by omega)
  show (rowAt e (1 + 2 * j + 1)).1[4] = _
  rw [pos1 hj]
  generalize rowAt e (1 + 2 * j) = p at inv ⊢
  obtain ⟨g,V⟩ := p
  obtain ⟨h0,h1,h30,hv⟩ := inv
  simp only at h1 hv
  simp [body]
  rw [h1, hv, hb]
  rfl

theorem wide_zero : wide 0#8 = 0#64 := by decide

theorem wide_ne {b : BitVec 8} (h : b ≠ 0#8) : wide b ≠ 0#64 := by
  revert b
  decide

/-- Entry facts: bytes `src .. src+n-1` are readable and nonzero, byte `src+n` is zero. -/
structure Ok (e : Ent) (s₀ : State) : Prop where
  valid : (table e).Valid
  low : e.g0[0].toNat + e.n + 1 ≤ 2^55
  entryLow : e.entry.toNat + 24 ≤ 2^55
  bytes : ∀ j < e.n, ∃ b, e.V (e.g0[0] + BitVec.ofNat 64 j) = some b ∧ b ≠ 0#8
  last : e.V (e.g0[0] + BitVec.ofNat 64 e.n) = some 0#8
  normal : ∀ j ≤ e.n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
    (e.g0[0] + BitVec.ofNat 64 j)
  site : (table e).ReturnSite s₀
  start : (table e).At s₀ 0 s₀

theorem len_body {j r : Nat} (hj : j ≤ e.n) (hr : r < 2) : 1 + 2 * j + r + 1 < (table e).len := by
  show _ < 2 * e.n + 6
  omega

theorem gpr_step {j r : Nat} (hj : j ≤ e.n) (hr : r < 2) :
    (table e).gpr (1 + 2 * j + r + 1) = (body r (rowAt e (1 + 2 * j + r))).1 :=
  congrArg Prod.fst (row_pos hj hr)

theorem view_step {j r : Nat} (hj : j ≤ e.n) (hr : r < 2) :
    (table e).view (1 + 2 * j + r + 1) = (body r (rowAt e (1 + 2 * j + r))).2 :=
  congrArg Prod.snd (row_pos hj hr)

theorem byte_at (ok : Ok e s₀) {j : Nat} (hj : j ≤ e.n) :
    ∃ b, e.V (e.g0[0] + BitVec.ofNat 64 j) = some b ∧ (j < e.n → b ≠ 0#8) ∧ (j = e.n → b = 0#8) := by
  by_cases last : j = e.n
  · subst last
    exact ⟨0#8, ok.last, fun h => absurd h (Nat.lt_irrefl _), fun _ => rfl⟩
  · obtain ⟨b,hb,nz⟩ := ok.bytes j (by omega)
    exact ⟨b,hb,fun _ => nz,fun h => absurd h last⟩

theorem copyX1 (g : Vector (BitVec 64) 31) :
    (Forms.LogicalShift.result .LogicalOp_ORR false
      (Forms.LogicalShift.Orr.operands ⟨1,0,0,0,31,1⟩) (onGpr g)).1 = g[0] := by
  change (0#64 ||| (rd64G 0 g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, BitVec.zero_or]
  rfl

theorem diffX (g : Vector (BitVec 64) 31) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.result false true ⟨1,0,0,0,1,0⟩ (onGpr g)).1 =
      g[1] - g[0] := by
  change (ArmFull.Functions.AddWithCarry (rd64G 1 g)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 true (rd64G 0 g <<< (0 : Nat)))
    (IsaWitness.Forms.Impl.Forms.AddSubImm.cin true)).1 = _
  rw [awc_sub64, BitVec.shiftLeft_zero]
  rfl

/-- Where the `cbnz` lands: the loop head again, or the first instruction after the loop. -/
theorem pc_after {j : Nat} (hj : j ≤ e.n) :
    (table e).pc (1 + 2 * j + 1 + 1) =
      if j = e.n then e.entry + 12#64 else e.entry + 4#64 := by
  by_cases last : j = e.n
  · have t : (table e).pc (2 * e.n + 3 + 0) = _ := pc_tail (e := e) (r := 0) (by decide)
    rw [show 1 + 2 * j + 1 + 1 = 2 * e.n + 3 + 0 by omega, t]
    simp only [last, ↓reduceIte]
    try rfl
  · have h : (table e).pc (1 + 2 * (j + 1) + 0) = _ :=
      pc_body (e := e) (j := j + 1) (by omega) (r := 0) (by decide)
    rw [show 1 + 2 * j + 1 + 1 = 1 + 2 * (j + 1) + 0 by omega, h]
    simp only [last, ↓reduceIte]
    try rfl

theorem dest1 {j : Nat} (hj : j ≤ e.n) :
    Table.destination ((table e).pc (1 + 2 * j + 1)) (524287#19) = e.entry + 4#64 := by
  rw [pc_body hj (r := 1) (by decide)]
  unfold Table.destination
  rw [BitVec.add_assoc]
  exact congrArg _ (by decide +kernel)

section
variable (ok : Ok e s₀)
include ok

/-- `mov x1, x0`. -/
theorem pre0 : (table e).Block s₀ 0 1 := by
  have hw : (table e).word 0 = 0xaa0003e1#32 := rfl
  walk_reg_at ok.valid, 0xaa0003e1, hw, (show 0 + 1 < 2 * e.n + 6 by omega)
  · have p1 : (table e).pc (0 + 1) = _ := pc_body (e := e) (j := 0) (Nat.zero_le _) (r := 0) (by decide)
    rw [pc0, p1]
    bv_omega
  · rw [copyX1]
    rfl
  · rfl
  · rfl
  · exact fun _ _ => trivial

theorem read0 {j : Nat} (hj : j ≤ e.n) :
    (table e).ReadAt s₀ (1 + 2 * j + 0) (rowAt e (1 + 2 * j + 0)).1[1] 1
      (((rowAt e (1 + 2 * j + 0)).2 (rowAt e (1 + 2 * j + 0)).1[1]).getD 0#8) := by
  have inv := head_inv (e := e) (j := j) (by omega)
  have lo := ok.low
  obtain ⟨b,hb,_,_⟩ := byte_at ok hj
  have a1 : (rowAt e (1 + 2 * j + 0)).1[1] = e.g0[0] + BitVec.ofNat 64 j := inv.x1
  have val : (rowAt e (1 + 2 * j + 0)).2 (rowAt e (1 + 2 * j + 0)).1[1] = some b := by
    rw [a1]
    show (rowAt e (1 + 2 * j)).2 _ = _
    rw [inv.view, hb]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    show (rowAt e (1 + 2 * j + 0)).2 _ = _
    rw [BitVec.add_zero, val]
    simp
  · intro i hi
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero, a1]
    exact ok.normal j hj
  · rw [a1]
    bv_omega

/-- `ldrb w4, [x1], #1`. -/
theorem row0 {j : Nat} (hj : j ≤ e.n) : (table e).Block s₀ (1 + 2 * j + 0) 1 := by
  have hw : (table e).word (1 + 2 * j + 0) = 0x38401424#32 := word_body hj (r := 0) (by decide)
  walk_byte_post_at ok.valid, 0x38401424, hw, len_body hj (r := 0) (by decide), read0 ok hj
  · simp [Table.base, rd64G]
    rfl
  · have a : (table e).pc (1 + 2 * j + 0) = _ := pc_body hj (r := 0) (by decide)
    have b : (table e).pc (1 + 2 * j + 0 + 1) = _ := pc_body hj (r := 1) (by decide)
    rw [a, b]
    bv_omega
  · have o : LdrbImmPost.offset ⟨1,1,4⟩ = 1#64 := by decide
    rw [gpr_step hj (r := 0) (by decide), o, ite_eq_right (by decide)]
    rfl
  · rfl
  · exact Eq.trans (by rfl) (view_step hj (r := 0) (by decide)).symm
  · exact fun _ => trivial

/-- `cbnz x4, head`: taken while the byte is not zero. -/
theorem row1 {j : Nat} (hj : j ≤ e.n) : (table e).Block s₀ (1 + 2 * j + 1) 1 := by
  have hw : (table e).word (1 + 2 * j + 1) = 0xb5ffffe4#32 := word_body hj (r := 1) (by decide)
  walk_branch_at ok.valid, 0xb5ffffe4, hw, len_body hj (r := 1) (by decide)
  · show (Table.destination _ (524287#19)).toNat < _
    rw [dest1 hj]
    have := ok.entryLow
    bv_omega
  · intro s h
    unfold Forms.Branch.Compare.operand Forms.Branch.Compare.gprValue
    rw [h.gpr]
    obtain ⟨b,hb,nz,z⟩ := byte_at ok hj
    show (if ArmFull.Functions.IsZero (BitVec.setWidth 64 ((table e).gpr (1 + 2 * j + 1))[4]) = true
      then _ else Table.destination _ (524287#19)) = _
    rw [x4_at hj hb, dest1 hj, pc_after hj, pc_body hj (r := 1) (by decide), BitVec.setWidth_eq]
    change (if (wide b == 0#64) = true then _ else _) = _
    by_cases last : j = e.n
    · rw [z last, wide_zero]
      simp only [last, BEq.rfl, ↓reduceIte]
      bv_omega
    · have ne : (wide b == 0#64) = false := beq_false_of_ne (wide_ne (nz (by omega)))
      simp only [last, ne, ↓reduceIte, Bool.false_eq_true]
  · exact (gpr_step hj (r := 1) (by decide)).symm
  · rfl
  · exact (view_step hj (r := 1) (by decide)).symm
  · exact fun _ => trivial

/-- One trip round the loop. -/
theorem trip {j : Nat} (hj : j ≤ e.n) : (table e).Block s₀ (1 + 2 * j) 2 :=
  (row0 ok hj).append (row1 ok hj)

end

theorem step3 (p : Ent.Row) :
    step e (2 * e.n + 3) p = (p.1.setIfInBounds 0 (p.1[1] - p.1[0]), p.2) := by
  unfold step
  have a : ¬ 2 * e.n + 3 = 0 := by omega
  have c : ¬ 2 * e.n + 3 < 1 + 2 * (e.n + 1) := by omega
  simp only [a, c, ↓reduceIte]

theorem step4 (p : Ent.Row) :
    step e (2 * e.n + 4) p = (p.1.setIfInBounds 0 (p.1[0] - 1#64), p.2) := by
  unfold step
  have a : ¬ 2 * e.n + 4 = 0 := by omega
  have c : ¬ 2 * e.n + 4 < 1 + 2 * (e.n + 1) := by omega
  have d : ¬ 2 * e.n + 4 = 2 * e.n + 3 := by omega
  simp only [a, c, d, ↓reduceIte]

theorem step5 (p : Ent.Row) : step e (2 * e.n + 5) p = p := by
  unfold step
  have a : ¬ 2 * e.n + 5 = 0 := by omega
  have c : ¬ 2 * e.n + 5 < 1 + 2 * (e.n + 1) := by omega
  have d : ¬ 2 * e.n + 5 = 2 * e.n + 3 := by omega
  have f : ¬ 2 * e.n + 5 = 2 * e.n + 4 := by omega
  simp only [a, c, d, f, ↓reduceIte]

theorem row4 : rowAt e (2 * e.n + 4) = ((rowAt e (2 * e.n + 3)).1.setIfInBounds 0
    ((rowAt e (2 * e.n + 3)).1[1] - (rowAt e (2 * e.n + 3)).1[0]), (rowAt e (2 * e.n + 3)).2) :=
  (rowAt_succ (2 * e.n + 3)).trans (step3 _)
theorem row5 : rowAt e (2 * e.n + 5) = ((rowAt e (2 * e.n + 4)).1.setIfInBounds 0
    ((rowAt e (2 * e.n + 4)).1[0] - 1#64), (rowAt e (2 * e.n + 4)).2) :=
  (rowAt_succ (2 * e.n + 4)).trans (step4 _)
theorem row6 : rowAt e (2 * e.n + 6) = rowAt e (2 * e.n + 5) :=
  (rowAt_succ (2 * e.n + 5)).trans (step5 _)

/-- The row at the `ret`: `x0` holds the length. -/
theorem tail_row :
    ∃ g, rowAt e (2 * e.n + 5) = (g, e.V) ∧ g[0] = BitVec.ofNat 64 e.n ∧ g[30] = e.g0[30] := by
  have inv := head_inv (e := e) (j := e.n + 1) (Nat.le_refl _)
  rw [show 1 + 2 * (e.n + 1) = 2 * e.n + 3 by omega] at inv
  rw [row5, row4]
  generalize rowAt e (2 * e.n + 3) = p at inv ⊢
  obtain ⟨g,V⟩ := p
  obtain ⟨h0,h1,h30,hv⟩ := inv
  simp only at h0 h1 h30 hv
  refine ⟨_,Prod.ext rfl hv,?_,?_⟩
  · simp
    rw [h1, h0]
    bv_omega
  · simp [h30]

section
variable (ok : Ok e s₀)
include ok

/-- `sub x0, x1, x0`. -/
theorem t0 : (table e).Block s₀ (2 * e.n + 3) 1 := by
  have hw : (table e).word (2 * e.n + 3) = 0xcb000020#32 := word_tail (r := 0) (by decide)
  have a : (table e).pc (2 * e.n + 3) = _ := pc_tail (e := e) (r := 0) (by decide)
  have b : (table e).pc (2 * e.n + 3 + 1) = _ := pc_tail (e := e) (r := 1) (by decide)
  walk_sub_at ok.valid, 0xcb000020, hw, (show 2 * e.n + 3 + 1 < 2 * e.n + 6 by omega)
  · rw [a, b]
    bv_omega
  · rw [diffX]
    exact Eq.trans (by rfl) (congrArg Prod.fst (row4 (e := e))).symm
  · rfl
  · exact Eq.trans (by rfl) (congrArg Prod.snd (row4 (e := e))).symm
  · exact fun _ _ => trivial

/-- `sub x0, x0, #1`. -/
theorem t1 : (table e).Block s₀ (2 * e.n + 3 + 1) 1 := by
  have hw : (table e).word (2 * e.n + 3 + 1) = 0xd1000400#32 := word_tail (r := 1) (by decide)
  have a : (table e).pc (2 * e.n + 3 + 1) = _ := pc_tail (e := e) (r := 1) (by decide)
  have b : (table e).pc (2 * e.n + 3 + 1 + 1) = _ := pc_tail (e := e) (r := 2) (by decide)
  walk_reg_at ok.valid, 0xd1000400, hw, (show 2 * e.n + 3 + 1 + 1 < 2 * e.n + 6 by omega)
  · rw [a, b]
    bv_omega
  · exact Eq.trans (by rfl) (congrArg Prod.fst (row5 (e := e))).symm
  · rfl
  · exact Eq.trans (by rfl) (congrArg Prod.snd (row5 (e := e))).symm
  · exact fun _ _ => trivial

/-- Everything before the return: `2n + 5` instructions. -/
theorem front : (table e).Block s₀ 0 (2 * e.n + 5) := by
  have all := Table.Block.loop (k := e.n + 1) (post := 2) (pre0 ok)
    (fun j hj => by rw [Nat.mul_comm]; exact trip ok (by omega))
    (by rw [show 1 + (e.n + 1) * 2 = 2 * e.n + 3 by omega]; exact (t0 ok).append (t1 ok))
  rwa [show 1 + (e.n + 1) * 2 + 2 = 2 * e.n + 5 by omega] at all

/-- `strlen` of a string whose first zero byte is at index `n` returns `n` in `x0` after
`2n + 6` instructions. Nothing is written: every low byte reads as at entry and the table's
write set is empty. It reads the `n + 1` bytes `src .. src+n`. -/
theorem length : ∃ t, (table e).Returned s₀ t ∧ t.regs.gpr[0] = BitVec.ofNat 64 e.n ∧
    (∀ q, Untagged q → el0ReadByte? (seeReset t) q = e.V q) := by
  have ck : ChecksFor (rebuildAvoid ++ fpLocs) (0xd65f03c0#32) :=
    ⟨by decide +kernel, by decide +kernel⟩
  have hw : (table e).word (2 * e.n + 5) = 0xd65f03c0#32 := word_tail (r := 2) (by decide)
  obtain ⟨g,hg,g0,g30⟩ := tail_row (e := e)
  obtain ⟨t,ret,row⟩ := Table.returnLR ok.valid (i := 2 * e.n + 5) rfl ok.site (front ok) ok.start
    (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel)
    (by rw [hw]; decide +kernel) (by rw [hw]; exact ck.indirect rfl)
    (by show (rowAt e (2 * e.n + 5)).1[30] = _; rw [hg]; exact g30)
    pc_end.symm (congrArg Prod.fst (row6 (e := e))).symm rfl
    (congrArg Prod.snd (row6 (e := e))).symm (fun _ => trivial)
  have last : rowAt e (table e).len = rowAt e (2 * e.n + 5) := row6
  refine ⟨t,ret,?_,?_⟩
  · rw [row.gpr]
    show (rowAt e (table e).len).1[0] = _
    rw [last, hg]
    exact g0
  · intro q hq
    rw [row.view q hq]
    show (rowAt e (table e).len).2 q = _
    rw [last, hg]

end

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Strlen
end
