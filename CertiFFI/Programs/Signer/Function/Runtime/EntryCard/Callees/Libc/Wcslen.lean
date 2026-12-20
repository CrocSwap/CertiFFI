/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.Memmove
public import CertiFFI.Card.Walk.WalkMem
public import CertiFFI.Card.Walk.Uxtx

/-! glibc `wcslen` as a looped walk. The string has `4m + x` nonzero characters,
`1 ≤ x ≤ 4`, then a zero character. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Wcslen
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open SvebM1b KitL1 S3RebuildCfg CycleKeepsUserSplitPL KitMem
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal storeData)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The 30 words (stand-in for a generated listing). -/
def words : Nat → BitVec 32
  | 0 => 0xa9bf7bfd#32 | 1 => 0xaa0003e2#32 | 2 => 0x910003fd#32 | 3 => 0xb9400000#32
  | 4 => 0x34000300#32 | 5 => 0x91001043#32 | 6 => 0x91002044#32 | 7 => 0x91003045#32
  | 8 => 0xd2800000#32 | 9 => 0x14000008#32 | 10 => 0xb8607881#32 | 11 => 0x34000161#32
  | 12 => 0xb86078a1#32 | 13 => 0x34000181#32 | 14 => 0x91001000#32 | 15 => 0xb8607841#32
  | 16 => 0x34000081#32 | 17 => 0xb8607861#32 | 18 => 0x35ffff01#32 | 19 => 0x91000400#32
  | 20 => 0xa8c17bfd#32 | 21 => 0xd65f03c0#32 | 22 => 0x91000800#32 | 23 => 0xa8c17bfd#32
  | 24 => 0xd65f03c0#32 | 25 => 0x91000c00#32 | 26 => 0xa8c17bfd#32 | 27 => 0xd65f03c0#32
  | 28 => 0xd2800000#32 | _ => 0x17fffff7#32

structure Wc where
  entry : BitVec 64
  g0 : Vector (BitVec 64) 31
  sp : BitVec 64
  V : Bytes
  /-- the characters -/
  c : Nat → BitVec 32
  m : Nat
  x : Nat

namespace Wc
variable (e : Wc)

abbrev src : BitVec 64 := e.g0[0]
/-- The length. -/
abbrev L : Nat := 4 * e.m + e.x
/-- The frame base after the push. -/
abbrev fp : BitVec 64 := e.sp - 16#64

/-- What a 32-bit load leaves in the register. -/
def W (i : Nat) : BitVec 64 := loadVal 32 32 false (Sail.BitVec.castWidth (e.c i))

/-- The view after the frame push. -/
def V1 : Bytes := patch e.V e.fp 16 (fun j => (pair16 e.g0[29] e.g0[30]).extractLsb' (8 * j) 8)

/-- Word order inside one trip of the unrolled loop. -/
def cyc : Nat → Nat
  | 0 => 17 | 1 => 18 | 2 => 10 | 3 => 11 | 4 => 12 | 5 => 13 | 6 => 14 | 7 => 15 | _ => 16

/-- Rows of the last, partial trip. -/
def R : Nat := match e.x with | 1 => 2 | 2 => 4 | 3 => 6 | _ => 9

def tail (p : Nat) : Nat :=
  match e.x, p with
  | 1, 0 => 19 | 1, 1 => 20 | 1, _ => 21
  | 2, 0 => 22 | 2, 1 => 23 | 2, _ => 24
  | 3, 0 => 25 | 3, 1 => 26 | 3, _ => 27
  | _, 0 => 20 | _, _ => 21

/-- Position of `ret` in the tail. -/
def tl : Nat := if e.x = 4 then 1 else 2

/-- First row after the loop. -/
def T : Nat := 10 + 9 * e.m + e.R

def len : Nat := e.T + e.tl + 1

def sidx (k : Nat) : Nat :=
  if k < 10 then k else if k < e.T then cyc ((k - 10) % 9) else e.tail (k - e.T)

def pcAt (k : Nat) : BitVec 64 :=
  if k < e.len then e.entry + BitVec.ofNat 64 (4 * e.sidx k) else e.g0[30]

/-- Registers through the prefix: row `k + 1` is row `k` after instruction `k`. -/
def pre : Nat → Vector (BitVec 64) 31
  | 0 => e.g0
  | k + 1 =>
    let p := pre k
    match k with
    | 1 => p.setIfInBounds 2 p[0]
    | 2 => p.setIfInBounds 29 e.fp
    | 3 => p.setIfInBounds 0 (e.W 0)
    | 5 => p.setIfInBounds 3 (p[2] + 4#64)
    | 6 => p.setIfInBounds 4 (p[2] + 8#64)
    | 7 => p.setIfInBounds 5 (p[2] + 12#64)
    | 8 => p.setIfInBounds 0 0#64
    | _ => p

/-- Registers in the loop and after it: `x0 = a`, `x1 = b`. -/
def G (a b : BitVec 64) : Vector (BitVec 64) 31 :=
  ((e.pre 9).setIfInBounds 0 a).setIfInBounds 1 b

/-- `x0` before position `r` of trip `j`. -/
def x0At (j r : Nat) : BitVec 64 := BitVec.ofNat 64 (if r ≤ 6 then 4 * j else 4 * j + 4)

/-- Which element position `r` has just loaded. -/
def q : Nat → Nat
  | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 3 | 6 => 3 | 7 => 3 | _ => 4

/-- `x1` before position `r` of trip `j`. -/
def x1At (j r : Nat) : BitVec 64 :=
  if r = 0 then (if j = 0 then e.g0[1] else e.W (4 * j)) else e.W (4 * j + q r)

def gprAt (k : Nat) : Vector (BitVec 64) 31 :=
  if k < 10 then e.pre k
  else if k < e.T then e.G (x0At ((k - 10) / 9) ((k - 10) % 9)) (e.x1At ((k - 10) / 9) ((k - 10) % 9))
  else
    let p := k - e.T
    let base := e.G (BitVec.ofNat 64 (if e.x = 4 ∨ 1 ≤ p then e.L else 4 * e.m)) (e.W e.L)
    if e.tl ≤ p then (base.setIfInBounds 29 e.g0[29]).setIfInBounds 30 e.g0[30] else base

def spAt (k : Nat) : BitVec 64 :=
  if k = 0 then e.sp else if k < e.T + e.tl then e.fp else e.sp

def viewAt (k : Nat) : Bytes := if k = 0 then e.V else e.V1

def Region (pc : BitVec 64) : Prop := ∃ k < 30, pc = e.entry + BitVec.ofNat 64 (4 * k)

def foot (qa : BitVec 64) : Prop := InFootX e.fp 16 qa

end Wc

def table (e : Wc) : Table where
  len := e.len
  pc := e.pcAt
  word := fun k => words (e.sidx k)
  gpr := e.gprAt
  sp := e.spAt
  view := e.viewAt
  region := e.Region
  writes := e.foot
  ret := e.g0[30]
  test := fun _ _ => True

variable {e : Wc} {s₀ : State}

/-- Entry facts. -/
structure Ok (e : Wc) (s₀ : State) : Prop where
  valid : (table e).Valid
  xlo : 1 ≤ e.x
  xhi : e.x ≤ 4
  nonzero : ∀ i < e.L, e.c i ≠ 0#32
  zero : e.c e.L = 0#32
  chars : ∀ i ≤ e.L, ∀ j < 4, e.V (e.src + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
    some ((e.c i).extractLsb' (8 * j) 8)
  normal : ∀ i ≤ e.L, ∀ j < 4, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
    (e.src + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j)
  srcAligned : e.src.toNat % 4 = 0
  srcLow : e.src.toNat + 4 * (e.L + 1) ≤ 2^55
  spLow : e.sp.toNat ≤ 2^55
  spRoom : 16 ≤ e.sp.toNat
  spAligned : e.sp.toNat % 16 = 0
  spOK : (e.sp != ArmFull.Functions.Align_bits e.sp 16) = false
  fpOK : (e.fp != ArmFull.Functions.Align_bits e.fp 16) = false
  sep : e.src.toNat + 4 * (e.L + 1) ≤ e.fp.toNat ∨ e.sp.toNat ≤ e.src.toNat
  frameStore : StoreAccess s₀ e.fp 16
  frameNormal : ∀ j < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
    (e.fp + BitVec.ofNat 64 j)
  entryLow : e.entry.toNat + 120 ≤ 2^55
  site : (table e).ReturnSite s₀
  start : (table e).At s₀ 0 s₀

theorem len_pos (ok : Ok e s₀) : 12 ≤ e.len := by
  have := ok.xlo
  unfold Wc.len Wc.T Wc.tl Wc.R
  split <;> split <;> omega

theorem pc_pre (ok : Ok e s₀) {k : Nat} (hk : k < 10) :
    (table e).pc k = e.entry + BitVec.ofNat 64 (4 * k) := by
  have := len_pos ok
  show e.pcAt k = _
  unfold Wc.pcAt Wc.sidx
  have lt : k < e.len := by omega
  simp only [lt, hk, ↓reduceIte]

theorem lenAt (ok : Ok e s₀) {k : Nat} (hk : k < 10) : k + 1 < (table e).len := by
  have := len_pos ok
  show k + 1 < e.len
  omega

theorem T_ge (ok : Ok e s₀) : 12 ≤ e.T := by
  have := ok.xlo
  unfold Wc.T Wc.R
  split <;> omega

theorem tl_ge : 1 ≤ e.tl := by
  unfold Wc.tl
  split <;> omega

theorem gpr_pre {k : Nat} (hk : k < 10) : (table e).gpr k = e.pre k := by
  show e.gprAt k = _
  unfold Wc.gprAt
  simp only [hk, ↓reduceIte]

theorem sp_mid {k : Nat} (h0 : 0 < k) (h1 : k < e.T + e.tl) : (table e).sp k = e.fp := by
  show e.spAt k = _
  unfold Wc.spAt
  have a : ¬ k = 0 := by omega
  simp only [a, h1, ↓reduceIte]

theorem sp_pre (ok : Ok e s₀) {k : Nat} (h0 : 0 < k) (hk : k ≤ 10) : (table e).sp k = e.fp :=
  sp_mid h0 (by have := T_ge ok; have := tl_ge (e := e); omega)

theorem view_pos {k : Nat} (h0 : 0 < k) : (table e).view k = e.V1 := by
  show e.viewAt k = _
  unfold Wc.viewAt
  have a : ¬ k = 0 := by omega
  simp only [a, ↓reduceIte]

theorem fp_toNat (ok : Ok e s₀) : e.fp.toNat = e.sp.toNat - 16 := by
  have := ok.spRoom
  show (e.sp - 16#64).toNat = _
  bv_omega

theorem copyX2 (g : Vector (BitVec 64) 31) :
    (Forms.LogicalShift.result .LogicalOp_ORR false
      (Forms.LogicalShift.Orr.operands ⟨1,0,0,0,31,2⟩) (onGpr g)).1 = g[0] := by
  change (0#64 ||| (rd64G 0 g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, BitVec.zero_or]
  rfl

theorem destE (c d : BitVec 64) {n : Nat} (imm : BitVec n)
    (eq : c + sign_extend (imm +++ 0#2) 64 = d) :
    Table.destination (e.entry + c) imm = e.entry + d := by
  unfold Table.destination
  rw [BitVec.add_assoc, eq]

/-- The low half of a loaded character is the character. -/
theorem W_low (i : Nat) : BitVec.setWidth 32 (e.W i) = e.c i := by
  unfold Wc.W
  simp [loadVal, Sail.BitVec.castWidth, Sail.BitVec.zeroExtend]

/-- Reading character `i` at any row after the push. -/
theorem readC (ok : Ok e s₀) {k i : Nat} (hk : 0 < k) (hi : i ≤ e.L) :
    (table e).ReadAt s₀ k (e.src + BitVec.ofNat 64 (4 * i)) 4 (e.c i) := by
  have sl := ok.srcLow
  have sep := ok.sep
  have sr := ok.spRoom
  have sw := ok.spLow
  have fpn := fp_toNat ok
  refine ⟨?_,fun j hj => ok.normal i hi j hj,?_⟩
  · intro j hj
    rw [view_pos hk]
    unfold Wc.V1 patch
    have ne : ¬ (e.src + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j - e.fp).toNat < 16 := by
      rcases sep with s | s <;> bv_omega
    simp only [ne, ↓reduceIte]
    exact ok.chars i hi j hj
  · bv_omega

theorem al4 (ok : Ok e s₀) {i : Nat} (hi : i ≤ e.L) :
    Mem.Store.isAligned (e.src + BitVec.ofNat 64 (4 * i)) 4 = true := by
  have sl := ok.srcLow
  have sa := ok.srcAligned
  have h : (e.src + BitVec.ofNat 64 (4 * i)).toNat = e.src.toNat + 4 * i := by bv_omega
  unfold Mem.Store.isAligned
  rw [h]
  simp
  omega

theorem movz0 (g : Vector (BitVec 64) 31) :
    moveWideG ArmFull.MoveWideOp.MoveWideOp_Z ⟨1,0,0,0⟩ g = 0#64 := by
  have a : (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_N) = false := by decide
  have b : (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_K) = false := by decide
  simp [moveWideG, Forms.MoveWide.moveResult, a, b]
  try decide

/-- Row `10 + 9j + r` is position `r` of trip `j` when it comes before the exit. -/
theorem sidx_loop {j r : Nat} (hr : r < 9) (on : 10 + 9 * j + r < e.T) :
    e.sidx (10 + 9 * j + r) = Wc.cyc r := by
  unfold Wc.sidx
  have a : ¬ 10 + 9 * j + r < 10 := by omega
  have d : (10 + 9 * j + r - 10) % 9 = r := by omega
  simp only [a, on, d, ↓reduceIte]

theorem lt_len {k : Nat} (h : k < e.T) : k + 1 < e.len := by
  unfold Wc.len
  omega

theorem pc_loop {j r : Nat} (hr : r < 9) (on : 10 + 9 * j + r < e.T) :
    (table e).pc (10 + 9 * j + r) = e.entry + BitVec.ofNat 64 (4 * Wc.cyc r) := by
  show e.pcAt (10 + 9 * j + r) = _
  unfold Wc.pcAt
  have lt : 10 + 9 * j + r < e.len := by have := lt_len on; omega
  simp only [lt, ↓reduceIte, sidx_loop hr on]

theorem word_loop {j r : Nat} (hr : r < 9) (on : 10 + 9 * j + r < e.T) :
    (table e).word (10 + 9 * j + r) = words (Wc.cyc r) := by
  show words (e.sidx (10 + 9 * j + r)) = _
  rw [sidx_loop hr on]

theorem gpr_loop {j r : Nat} (hr : r < 9) (on : 10 + 9 * j + r < e.T) :
    (table e).gpr (10 + 9 * j + r) = e.G (Wc.x0At j r) (e.x1At j r) := by
  show e.gprAt (10 + 9 * j + r) = _
  unfold Wc.gprAt
  have a : ¬ 10 + 9 * j + r < 10 := by omega
  have d : (10 + 9 * j + r - 10) % 9 = r := by omega
  have q : (10 + 9 * j + r - 10) / 9 = j := by omega
  simp only [a, on, d, q, ↓reduceIte]

theorem sp_loop {j r : Nat} (on : 10 + 9 * j + r < e.T) : (table e).sp (10 + 9 * j + r) = e.fp :=
  sp_mid (by omega) (by omega)

theorem set_same (v : Vector (BitVec 64) 31) (i : Nat) (a : BitVec 64) (hi : i < 31)
    (ha : v[i] = a) : v.setIfInBounds i a = v := by
  subst ha
  ext j hj
  rw [Vector.getElem_setIfInBounds]
  split
  · rename_i h
    subst h
    rfl
  · rfl

theorem G_init : e.G (Wc.x0At 0 0) (e.x1At 0 0) = e.pre 9 := by
  show ((e.pre 9).setIfInBounds 0 (BitVec.ofNat 64 (4 * 0))).setIfInBounds 1 e.g0[1] = _
  have h0 : (e.pre 9)[0] = BitVec.ofNat 64 (4 * 0) := by simp [Wc.pre]
  have h1 : (e.pre 9)[1] = e.g0[1] := by simp [Wc.pre]
  rw [set_same _ 0 _ (by decide) h0, set_same _ 1 _ (by decide) h1]

theorem G_set1 (a b v : BitVec 64) : (e.G a b).setIfInBounds 1 v = e.G a v := by
  unfold Wc.G
  ext j hj
  by_cases h : 1 = j <;> simp [Vector.getElem_setIfInBounds, h]

theorem G_set0 (a b v : BitVec 64) : (e.G a b).setIfInBounds 0 v = e.G v b := by
  unfold Wc.G
  ext j hj
  by_cases h0 : 0 = j <;> by_cases h1 : 1 = j <;> simp [h0, h1]
  omega

theorem G0 (a b : BitVec 64) : (e.G a b)[0] = a := by simp [Wc.G]
theorem G1 (a b : BitVec 64) : (e.G a b)[1] = b := by simp [Wc.G]
theorem G2 (a b : BitVec 64) : (e.G a b)[2] = e.src := by simp [Wc.G, Wc.pre]
theorem G3 (a b : BitVec 64) : (e.G a b)[3] = e.src + 4#64 := by simp [Wc.G, Wc.pre]
theorem G4 (a b : BitVec 64) : (e.G a b)[4] = e.src + 8#64 := by simp [Wc.G, Wc.pre]
theorem G5 (a b : BitVec 64) : (e.G a b)[5] = e.src + 12#64 := by simp [Wc.G, Wc.pre]
theorem G29 (a b : BitVec 64) : (e.G a b)[29] = e.fp := by simp [Wc.G, Wc.pre]
theorem G30 (a b : BitVec 64) : (e.G a b)[30] = e.g0[30] := by simp [Wc.G, Wc.pre]

/-- The exit kind fixes the length of the last trip. -/
theorem Rx (ok : Ok e s₀) :
    (e.x = 1 ∧ e.R = 2) ∨ (e.x = 2 ∧ e.R = 4) ∨ (e.x = 3 ∧ e.R = 6) ∨ (e.x = 4 ∧ e.R = 9) := by
  have lo := ok.xlo
  have hi := ok.xhi
  unfold Wc.R
  rcases (by omega : e.x = 1 ∨ e.x = 2 ∨ e.x = 3 ∨ e.x = 4) with h | h | h | h <;> simp [h]

theorem idx4 (rn rt : BitVec 5) (v : BitVec 64) :
    IsaWitness.Std.Forms.AddSubExtend.regValue (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3)
      (LdrReg.shiftOf ⟨0,0,3,1,rn,rt⟩) v = v <<< 2 :=
  CertiFFI.Card.Walk.regValue_uxtx2 v

theorem shl2 (n : Nat) : BitVec.ofNat 64 n <<< 2 = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem x0_lo {j r : Nat} (h : r ≤ 6) : Wc.x0At j r = BitVec.ofNat 64 (4 * j) := by
  unfold Wc.x0At
  simp only [h, ↓reduceIte]

theorem x0_hi {j r : Nat} (h : ¬ r ≤ 6) : Wc.x0At j r = BitVec.ofNat 64 (4 * j + 4) := by
  unfold Wc.x0At
  simp only [h, ↓reduceIte]

theorem x1_pos {j r : Nat} (h : r ≠ 0) : e.x1At j r = e.W (4 * j + Wc.q r) := by
  unfold Wc.x1At
  simp only [h, ↓reduceIte]

theorem x1_next (j : Nat) : e.x1At (j + 1) 0 = e.W (4 * j + 4) := by
  unfold Wc.x1At
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  rfl

theorem sidx_tail {p : Nat} : e.sidx (e.T + p) = e.tail p := by
  have t : 10 ≤ e.T := by unfold Wc.T; omega
  unfold Wc.sidx
  have a : ¬ e.T + p < 10 := by omega
  have b : ¬ e.T + p < e.T := by omega
  simp only [a, b, ↓reduceIte, Nat.add_sub_cancel_left]

theorem pc_tail {p : Nat} (hp : p ≤ e.tl) :
    (table e).pc (e.T + p) = e.entry + BitVec.ofNat 64 (4 * e.tail p) := by
  show e.pcAt (e.T + p) = _
  unfold Wc.pcAt
  have lt : e.T + p < e.len := by unfold Wc.len; omega
  simp only [lt, ↓reduceIte, sidx_tail]

theorem word_tail {p : Nat} : (table e).word (e.T + p) = words (e.tail p) := by
  show words (e.sidx (e.T + p)) = _
  rw [sidx_tail]

theorem gpr_tail {p : Nat} : (table e).gpr (e.T + p) =
    (if e.tl ≤ p then
      ((e.G (BitVec.ofNat 64 (if e.x = 4 ∨ 1 ≤ p then e.L else 4 * e.m))
        (e.W e.L)).setIfInBounds 29 e.g0[29]).setIfInBounds 30 e.g0[30]
    else e.G (BitVec.ofNat 64 (if e.x = 4 ∨ 1 ≤ p then e.L else 4 * e.m)) (e.W e.L)) := by
  have t : 10 ≤ e.T := by unfold Wc.T; omega
  show e.gprAt (e.T + p) = _
  unfold Wc.gprAt
  have a : ¬ e.T + p < 10 := by omega
  have b : ¬ e.T + p < e.T := by omega
  simp only [a, b, ↓reduceIte, Nat.add_sub_cancel_left]

theorem gpr_T0a (h : e.x ≠ 4) :
    (table e).gpr (e.T + 0) = e.G (BitVec.ofNat 64 (4 * e.m)) (e.W e.L) := by
  have := tl_ge (e := e)
  rw [gpr_tail]
  simp [h]
  omega

theorem gpr_T0b (h : e.x = 4) :
    (table e).gpr (e.T + 0) = e.G (BitVec.ofNat 64 e.L) (e.W e.L) := by
  have := tl_ge (e := e)
  rw [gpr_tail]
  simp [h]
  omega

theorem gpr_T1 (h : e.x ≠ 4) :
    (table e).gpr (e.T + 1) = e.G (BitVec.ofNat 64 e.L) (e.W e.L) := by
  have : e.tl = 2 := by unfold Wc.tl; simp [h]
  rw [gpr_tail]
  simp [this]

theorem gpr_done {p : Nat} (h : e.tl ≤ p) :
    (table e).gpr (e.T + p) = ((e.G (BitVec.ofNat 64 e.L) (e.W e.L)).setIfInBounds 29
      e.g0[29]).setIfInBounds 30 e.g0[30] := by
  have := tl_ge (e := e)
  rw [gpr_tail]
  have c : e.x = 4 ∨ 1 ≤ p := Or.inr (by omega)
  simp only [h, c, ↓reduceIte]

theorem sp_done {p : Nat} (h : e.tl ≤ p) : (table e).sp (e.T + p) = e.sp := by
  have t : 10 ≤ e.T := by unfold Wc.T; omega
  show e.spAt (e.T + p) = _
  unfold Wc.spAt
  have a : ¬ e.T + p = 0 := by omega
  have b : ¬ e.T + p < e.T + e.tl := by omega
  simp only [a, b, ↓reduceIte]

theorem sp_tail {p : Nat} (h : p < e.tl) : (table e).sp (e.T + p) = e.fp :=
  sp_mid (by have t : 10 ≤ e.T := by unfold Wc.T; omega
             omega) (by omega)

theorem tails : (e.x = 1 → e.tail 0 = 19 ∧ e.tail 1 = 20 ∧ e.tail 2 = 21 ∧ e.tl = 2) ∧
    (e.x = 2 → e.tail 0 = 22 ∧ e.tail 1 = 23 ∧ e.tail 2 = 24 ∧ e.tl = 2) ∧
    (e.x = 3 → e.tail 0 = 25 ∧ e.tail 1 = 26 ∧ e.tail 2 = 27 ∧ e.tl = 2) ∧
    (e.x = 4 → e.tail 0 = 20 ∧ e.tail 1 = 21 ∧ e.tl = 1) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro h <;> simp [Wc.tail, Wc.tl, h]

/-- Reading the saved pair back. -/
theorem readFrame (ok : Ok e s₀) {k : Nat} (hk : 0 < k) :
    (table e).ReadAt s₀ k e.fp 16 (pair16 e.g0[29] e.g0[30]) := by
  have sw := ok.spLow
  have fpn := fp_toNat ok
  refine ⟨?_,fun j hj => ok.frameNormal j hj,by omega⟩
  intro j hj
  rw [view_pos hk]
  unfold Wc.V1 patch
  have a : (e.fp + BitVec.ofNat 64 j - e.fp).toNat = j := by bv_omega
  simp only [a, hj, ↓reduceIte]

section
variable (ok : Ok e s₀)
include ok

/-- `stp x29, x30, [sp, #-16]!`. -/
theorem p0 : (table e).Block s₀ 0 1 := by
  have hw : (table e).word 0 = 0xa9bf7bfd#32 := rfl
  have store : (table e).WriteAt s₀ e.fp 16 := ⟨ok.frameStore, fun q h => h⟩
  walk_mem_at ok.valid, 0xa9bf7bfd, hw, lenAt ok (by decide), store
  · show e.sp + StpPre.offset ⟨1,126,30,31,29⟩ = e.sp - 16#64
    have o : StpPre.offset ⟨1,126,30,31,29⟩ = (-16#64) := by decide
    rw [o]
    bv_omega
  · exact fun _ => ok.spOK
  · unfold Mem.Store.isAligned
    rw [fp_toNat ok]
    have := ok.spAligned
    have := ok.spRoom
    simp
    omega
  · show (table e).pc 0 + 4#64 = (table e).pc 1
    rw [pc_pre ok (by decide), pc_pre ok (by decide)]
    bv_omega
  · rfl
  · exact (sp_pre ok (by decide) (by decide)).symm
  · rfl
  · exact fun _ => trivial

/-- `mov x2, x0`. -/
theorem p1 : (table e).Block s₀ 1 1 := by
  have hw : (table e).word 1 = 0xaa0003e2#32 := rfl
  walk_reg_at ok.valid, 0xaa0003e2, hw, lenAt ok (by decide)
  · show (table e).pc 1 + 4#64 = (table e).pc 2
    rw [pc_pre ok (by decide), pc_pre ok (by decide)]
    bv_omega
  · rw [copyX2]
    rfl
  · exact (sp_pre ok (by decide) (by decide)).trans (sp_pre ok (by decide) (by decide)).symm
  · rfl
  · exact fun _ _ => trivial

/-- `mov x29, sp`. -/
theorem p2 : (table e).Block s₀ 2 1 := by
  have hw : (table e).word 2 = 0x910003fd#32 := rfl
  walk_reg_at ok.valid, 0x910003fd, hw, lenAt ok (by decide)
  · show (table e).pc 2 + 4#64 = (table e).pc 3
    rw [pc_pre ok (by decide), pc_pre ok (by decide)]
    bv_omega
  · show ((table e).gpr 2).setIfInBounds 29 ((table e).sp 2 + 0#64) = (table e).gpr 3
    rw [sp_pre ok (by decide) (by decide), BitVec.add_zero, gpr_pre (by decide),
      gpr_pre (by decide)]
    rfl
  · exact (sp_pre ok (by decide) (by decide)).trans (sp_pre ok (by decide) (by decide)).symm
  · rfl
  · exact fun _ _ => trivial

/-- `ldr w0, [x0]`. -/
theorem p3 : (table e).Block s₀ 3 1 := by
  have hw : (table e).word 3 = 0xb9400000#32 := rfl
  walk_mem_at ok.valid, 0xb9400000, hw, lenAt ok (by decide), readC ok (k := 3) (i := 0) (by decide) (Nat.zero_le _)
  · have o : LdrImmU.offset ⟨0,0,0,0⟩ = 0#64 := by decide
    have b : (table e).base 3 (0#5) = e.src := by
      show rd64G 0 ((table e).gpr 3) = _
      rw [gpr_pre (by decide)]
      simp [rd64G, Wc.pre]
    rw [o, BitVec.add_zero]
    exact b.trans (by simp)
  · exact al4 ok (Nat.zero_le _)
  · show (table e).pc 3 + 4#64 = (table e).pc 4
    rw [pc_pre ok (by decide), pc_pre ok (by decide)]
    bv_omega
  · show ((table e).gpr 3).setIfInBounds 0 (e.W 0) = (table e).gpr 4
    rw [gpr_pre (show 3 < 10 by decide), gpr_pre (show 4 < 10 by decide)]
    rfl
  · exact (sp_pre ok (by decide) (by decide)).trans (sp_pre ok (by decide) (by decide)).symm
  · rfl
  · exact fun _ => trivial

/-- `cbz w0, …`: the first character is not zero. -/
theorem p4 : (table e).Block s₀ 4 1 := by
  have hw : (table e).word 4 = 0x34000300#32 := rfl
  have lo := ok.entryLow
  walk_branch_at ok.valid, 0x34000300, hw, lenAt ok (by decide)
  · show (Table.destination ((table e).pc 4) (24#19)).toNat < _
    rw [pc_pre ok (by decide), destE (BitVec.ofNat 64 (4 * 4)) 112#64 _ (by decide +kernel)]
    bv_omega
  · intro s h
    unfold Forms.Branch.Compare.operand Forms.Branch.Compare.gprValue
    rw [h.gpr]
    show (if ArmFull.Functions.IsZero (BitVec.setWidth 32 ((table e).gpr 4)[0]) = true then
      Table.destination ((table e).pc 4) (24#19) else (table e).pc 4 + 4#64) = (table e).pc 5
    have g : ((table e).gpr 4)[0] = e.W 0 := by
      rw [gpr_pre (by decide)]
      simp [Wc.pre]
    rw [g, W_low]
    change (if (e.c 0 == 0#32) = true then _ else _) = _
    have ne : (e.c 0 == 0#32) = false :=
      beq_false_of_ne (ok.nonzero 0 (by have := ok.xlo; show 0 < 4 * e.m + e.x; omega))
    simp only [ne, Bool.false_eq_true, ↓reduceIte]
    rw [pc_pre ok (by decide), pc_pre ok (by decide)]
    bv_omega
  · rfl
  · exact (sp_pre ok (by decide) (by decide)).trans (sp_pre ok (by decide) (by decide)).symm
  · rfl
  · exact fun _ => trivial

/-- `add x3, x2, #4`. -/
theorem p5 : (table e).Block s₀ 5 1 := by
  have hw : (table e).word 5 = 0x91001043#32 := rfl
  walk_reg_at ok.valid, 0x91001043, hw, lenAt ok (by decide)
  · show (table e).pc 5 + 4#64 = (table e).pc 6
    rw [pc_pre ok (by decide), pc_pre ok (by decide)]
    bv_omega
  · show _ = (table e).gpr 6
    rw [gpr_pre (show 5 < 10 by decide), gpr_pre (show 6 < 10 by decide)]
    rfl
  · exact (sp_pre ok (by decide) (by decide)).trans (sp_pre ok (by decide) (by decide)).symm
  · rfl
  · exact fun _ _ => trivial

/-- `add x4, x2, #8`. -/
theorem p6 : (table e).Block s₀ 6 1 := by
  have hw : (table e).word 6 = 0x91002044#32 := rfl
  walk_reg_at ok.valid, 0x91002044, hw, lenAt ok (by decide)
  · show (table e).pc 6 + 4#64 = (table e).pc 7
    rw [pc_pre ok (by decide), pc_pre ok (by decide)]
    bv_omega
  · show _ = (table e).gpr 7
    rw [gpr_pre (show 6 < 10 by decide), gpr_pre (show 7 < 10 by decide)]
    rfl
  · exact (sp_pre ok (by decide) (by decide)).trans (sp_pre ok (by decide) (by decide)).symm
  · rfl
  · exact fun _ _ => trivial

/-- `add x5, x2, #12`. -/
theorem p7 : (table e).Block s₀ 7 1 := by
  have hw : (table e).word 7 = 0x91003045#32 := rfl
  walk_reg_at ok.valid, 0x91003045, hw, lenAt ok (by decide)
  · show (table e).pc 7 + 4#64 = (table e).pc 8
    rw [pc_pre ok (by decide), pc_pre ok (by decide)]
    bv_omega
  · show _ = (table e).gpr 8
    rw [gpr_pre (show 7 < 10 by decide), gpr_pre (show 8 < 10 by decide)]
    rfl
  · exact (sp_pre ok (by decide) (by decide)).trans (sp_pre ok (by decide) (by decide)).symm
  · rfl
  · exact fun _ _ => trivial

/-- `mov x0, #0`. -/
theorem p8 : (table e).Block s₀ 8 1 := by
  have hw : (table e).word 8 = 0xd2800000#32 := rfl
  walk_movz_at ok.valid, 0xd2800000, hw, lenAt ok (by decide)
  · show (table e).pc 8 + 4#64 = (table e).pc 9
    rw [pc_pre ok (by decide), pc_pre ok (by decide)]
    bv_omega
  · show ((table e).gpr 8).setIfInBounds 0 (moveWideG ArmFull.MoveWideOp.MoveWideOp_Z ⟨1,0,0,0⟩
      ((table e).gpr 8)) = (table e).gpr 9
    rw [movz0, gpr_pre (show 8 < 10 by decide), gpr_pre (show 9 < 10 by decide)]
    rfl
  · exact (sp_pre ok (by decide) (by decide)).trans (sp_pre ok (by decide) (by decide)).symm
  · rfl
  · exact fun _ _ => trivial

/-- `b` to the loop entry. -/
theorem p9 : (table e).Block s₀ 9 1 := by
  have hw : (table e).word 9 = 0x14000008#32 := rfl
  have lo := ok.entryLow
  have t := T_ge ok
  have p10 : (table e).pc (9 + 1) = e.entry + BitVec.ofNat 64 (4 * Wc.cyc 0) :=
    pc_loop (e := e) (j := 0) (r := 0) (by decide) (by omega)
  have d : Table.destination ((table e).pc 9) (8 : BitVec 26) = e.entry + 68#64 := by
    rw [pc_pre ok (by decide), destE (BitVec.ofNat 64 (4 * 9)) 68#64 _ (by decide +kernel)]
  walk_jump_at ok.valid, 0x14000008, hw, lenAt ok (by decide)
  · rw [d]
    bv_omega
  · rw [d, p10]
    rfl
  · have g : (table e).gpr (9 + 1) = _ := gpr_loop (e := e) (j := 0) (r := 0) (by decide) (by omega)
    rw [g, G_init, gpr_pre (by decide)]
  · exact (sp_pre ok (by decide) (by decide)).trans (sp_pre ok (by decide) (by decide)).symm
  · rfl
  · exact fun _ => trivial

/-- `ldr w1, [x3, x0, lsl #2]`: character `4j + 1`. -/
theorem l0 {j : Nat} (on' : 10 + 9 * j + 1 < e.T) : (table e).Block s₀ (10 + 9 * j + 0) 1 := by
  have on : 10 + 9 * j + 0 < e.T := by omega
  have hw : (table e).word (10 + 9 * j + 0) = 0xb8607861#32 := word_loop (r := 0) (by decide) on
  have rx := Rx ok
  have hT : e.T = 10 + 9 * e.m + e.R := rfl
  have idx : 4 * j + 1 ≤ e.L := by show _ ≤ 4 * e.m + e.x; omega
  have sl := ok.srcLow
  walk_mem_at ok.valid, 0xb8607861, hw, lt_len on, readC ok (k := 10 + 9 * j + 0) (by omega) idx
  · show rd64G 3 ((table e).gpr (10 + 9 * j + 0)) + IsaWitness.Std.Forms.AddSubExtend.regValue
      (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) (LdrReg.shiftOf ⟨0,0,3,1,3,1⟩)
      (rd64G 0 ((table e).gpr (10 + 9 * j + 0))) = _
    rw [idx4, gpr_loop (r := 0) (by decide) on]
    show (e.G _ _)[3] + (e.G _ _)[0] <<< 2 = _
    rw [G3, G0, x0_lo (by decide), shl2]
    bv_omega
  · exact al4 ok idx
  · show (table e).pc (10 + 9 * j + 0) + 4#64 = (table e).pc (10 + 9 * j + 1)
    rw [pc_loop (r := 0) (by decide) on, pc_loop (r := 1) (by decide) on']
    have lo := ok.entryLow
    show e.entry + 68#64 + 4#64 = e.entry + 72#64
    bv_omega
  · show ((table e).gpr (10 + 9 * j + 0)).setIfInBounds 1 (e.W (4 * j + 1)) =
      (table e).gpr (10 + 9 * j + 1)
    rw [gpr_loop (r := 0) (by decide) on, gpr_loop (r := 1) (by decide) on', G_set1,
      x0_lo (by decide), x0_lo (by decide), x1_pos (by decide)]
    rfl
  · exact (sp_loop on).trans (sp_loop (r := 1) on').symm
  · exact (view_pos (by omega)).trans (view_pos (by omega)).symm
  · exact fun _ => trivial

/-- `ldr w1, [x4, x0, lsl #2]`: character `4j + 2`. -/
theorem l2 {j : Nat} (on' : 10 + 9 * j + 3 < e.T) : (table e).Block s₀ (10 + 9 * j + 2) 1 := by
  have on : 10 + 9 * j + 2 < e.T := by omega
  have hw : (table e).word (10 + 9 * j + 2) = 0xb8607881#32 := word_loop (r := 2) (by decide) on
  have rx := Rx ok
  have hT : e.T = 10 + 9 * e.m + e.R := rfl
  have idx : 4 * j + 2 ≤ e.L := by show _ ≤ 4 * e.m + e.x; omega
  have sl := ok.srcLow
  walk_mem_at ok.valid, 0xb8607881, hw, lt_len on, readC ok (k := 10 + 9 * j + 2) (by omega) idx
  · show rd64G 4 ((table e).gpr (10 + 9 * j + 2)) + IsaWitness.Std.Forms.AddSubExtend.regValue
      (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) (LdrReg.shiftOf ⟨0,0,3,1,4,1⟩)
      (rd64G 0 ((table e).gpr (10 + 9 * j + 2))) = _
    rw [idx4, gpr_loop (r := 2) (by decide) on]
    show (e.G _ _)[4] + (e.G _ _)[0] <<< 2 = _
    rw [G4, G0, x0_lo (by decide), shl2]
    bv_omega
  · exact al4 ok idx
  · show (table e).pc (10 + 9 * j + 2) + 4#64 = (table e).pc (10 + 9 * j + 3)
    rw [pc_loop (r := 2) (by decide) on, pc_loop (r := 3) (by decide) on']
    have lo := ok.entryLow
    show e.entry + 40#64 + 4#64 = e.entry + 44#64
    bv_omega
  · show ((table e).gpr (10 + 9 * j + 2)).setIfInBounds 1 (e.W (4 * j + 2)) =
      (table e).gpr (10 + 9 * j + 3)
    rw [gpr_loop (r := 2) (by decide) on, gpr_loop (r := 3) (by decide) on', G_set1,
      x0_lo (by decide), x0_lo (by decide), x1_pos (by decide)]
    rfl
  · exact (sp_loop on).trans (sp_loop (r := 3) on').symm
  · exact (view_pos (by omega)).trans (view_pos (by omega)).symm
  · exact fun _ => trivial

/-- `ldr w1, [x5, x0, lsl #2]`: character `4j + 3`. -/
theorem l4 {j : Nat} (on' : 10 + 9 * j + 5 < e.T) : (table e).Block s₀ (10 + 9 * j + 4) 1 := by
  have on : 10 + 9 * j + 4 < e.T := by omega
  have hw : (table e).word (10 + 9 * j + 4) = 0xb86078a1#32 := word_loop (r := 4) (by decide) on
  have rx := Rx ok
  have hT : e.T = 10 + 9 * e.m + e.R := rfl
  have idx : 4 * j + 3 ≤ e.L := by show _ ≤ 4 * e.m + e.x; omega
  have sl := ok.srcLow
  walk_mem_at ok.valid, 0xb86078a1, hw, lt_len on, readC ok (k := 10 + 9 * j + 4) (by omega) idx
  · show rd64G 5 ((table e).gpr (10 + 9 * j + 4)) + IsaWitness.Std.Forms.AddSubExtend.regValue
      (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) (LdrReg.shiftOf ⟨0,0,3,1,5,1⟩)
      (rd64G 0 ((table e).gpr (10 + 9 * j + 4))) = _
    rw [idx4, gpr_loop (r := 4) (by decide) on]
    show (e.G _ _)[5] + (e.G _ _)[0] <<< 2 = _
    rw [G5, G0, x0_lo (by decide), shl2]
    bv_omega
  · exact al4 ok idx
  · show (table e).pc (10 + 9 * j + 4) + 4#64 = (table e).pc (10 + 9 * j + 5)
    rw [pc_loop (r := 4) (by decide) on, pc_loop (r := 5) (by decide) on']
    have lo := ok.entryLow
    show e.entry + 48#64 + 4#64 = e.entry + 52#64
    bv_omega
  · show ((table e).gpr (10 + 9 * j + 4)).setIfInBounds 1 (e.W (4 * j + 3)) =
      (table e).gpr (10 + 9 * j + 5)
    rw [gpr_loop (r := 4) (by decide) on, gpr_loop (r := 5) (by decide) on', G_set1,
      x0_lo (by decide), x0_lo (by decide), x1_pos (by decide)]
    rfl
  · exact (sp_loop on).trans (sp_loop (r := 5) on').symm
  · exact (view_pos (by omega)).trans (view_pos (by omega)).symm
  · exact fun _ => trivial

/-- `ldr w1, [x2, x0, lsl #2]`: character `4j + 4`. -/
theorem l7 {j : Nat} (on' : 10 + 9 * j + 8 < e.T) : (table e).Block s₀ (10 + 9 * j + 7) 1 := by
  have on : 10 + 9 * j + 7 < e.T := by omega
  have hw : (table e).word (10 + 9 * j + 7) = 0xb8607841#32 := word_loop (r := 7) (by decide) on
  have rx := Rx ok
  have hT : e.T = 10 + 9 * e.m + e.R := rfl
  have idx : 4 * j + 4 ≤ e.L := by show _ ≤ 4 * e.m + e.x; omega
  have sl := ok.srcLow
  walk_mem_at ok.valid, 0xb8607841, hw, lt_len on, readC ok (k := 10 + 9 * j + 7) (by omega) idx
  · show rd64G 2 ((table e).gpr (10 + 9 * j + 7)) + IsaWitness.Std.Forms.AddSubExtend.regValue
      (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) (LdrReg.shiftOf ⟨0,0,3,1,2,1⟩)
      (rd64G 0 ((table e).gpr (10 + 9 * j + 7))) = _
    rw [idx4, gpr_loop (r := 7) (by decide) on]
    show (e.G _ _)[2] + (e.G _ _)[0] <<< 2 = _
    rw [G2, G0, x0_hi (by decide), shl2]
  · exact al4 ok idx
  · show (table e).pc (10 + 9 * j + 7) + 4#64 = (table e).pc (10 + 9 * j + 8)
    rw [pc_loop (r := 7) (by decide) on, pc_loop (r := 8) (by decide) on']
    have lo := ok.entryLow
    show e.entry + 60#64 + 4#64 = e.entry + 64#64
    bv_omega
  · show ((table e).gpr (10 + 9 * j + 7)).setIfInBounds 1 (e.W (4 * j + 4)) =
      (table e).gpr (10 + 9 * j + 8)
    rw [gpr_loop (r := 7) (by decide) on, gpr_loop (r := 8) (by decide) on', G_set1,
      x0_hi (by decide), x0_hi (by decide), x1_pos (by decide)]
    rfl
  · exact (sp_loop on).trans (sp_loop (r := 8) on').symm
  · exact (view_pos (by omega)).trans (view_pos (by omega)).symm
  · exact fun _ => trivial

/-- Row 1 of a trip, character `4j + 1` not zero: stay in the loop. -/
theorem b1 {j : Nat} (on' : 10 + 9 * j + 2 < e.T) : (table e).Block s₀ (10 + 9 * j + 1) 1 := by
  have on : 10 + 9 * j + 1 < e.T := by omega
  have rx := Rx ok
  have hT : e.T = 10 + 9 * e.m + e.R := rfl
  have nz : e.c (4 * j + 1) ≠ 0#32 := ok.nonzero _ (by show _ < 4 * e.m + e.x; omega)
  have pn : (table e).pc (10 + 9 * j + 1 + 1) = e.entry + 40#64 :=
    pc_loop (r := 2) (by decide) on'
  have hw : (table e).word (10 + 9 * j + 1) = 0x35ffff01#32 := word_loop (r := 1) (by decide) on
  have lo := ok.entryLow
  have pk : (table e).pc (10 + 9 * j + 1) = e.entry + 72#64 := pc_loop (r := 1) (by decide) on
  have d : Table.destination ((table e).pc (10 + 9 * j + 1)) (524280 : BitVec 19) = e.entry + 40#64 := by
    rw [pk, destE 72#64 40#64 _ (by decide +kernel)]
  walk_branch_at ok.valid, 0x35ffff01, hw, lt_len on
  · rw [d]
    bv_omega
  · intro s h
    unfold Forms.Branch.Compare.operand Forms.Branch.Compare.gprValue
    rw [h.gpr]
    show (if ArmFull.Functions.IsZero (BitVec.setWidth 32 ((table e).gpr (10 + 9 * j + 1))[1]) = true
      then _ else _) = _
    rw [gpr_loop (r := 1) (by decide) on, G1, x1_pos (by decide), W_low]
    change (if (e.c (4 * j + 1) == 0#32) = true then _ else _) = _
    have ne : (e.c (4 * j + 1) == 0#32) = false := beq_false_of_ne nz
    simp only [ne, Bool.false_eq_true, ↓reduceIte]
    rw [d, pn]
  · show (table e).gpr (10 + 9 * j + 1) = (table e).gpr (10 + 9 * j + 2)
    rw [gpr_loop (r := 1) (by decide) on, gpr_loop (r := 2) (by decide) on',
      x0_lo (by decide), x0_lo (by decide), x1_pos (by decide), x1_pos (by decide)]
    rfl
  · exact (sp_loop on).trans (sp_loop (r := 2) on').symm
  · exact (view_pos (by omega)).trans (view_pos (by omega)).symm
  · exact fun _ => trivial

/-- Row 3 of a trip, character `4j + 2` not zero: stay in the loop. -/
theorem b3 {j : Nat} (on' : 10 + 9 * j + 4 < e.T) : (table e).Block s₀ (10 + 9 * j + 3) 1 := by
  have on : 10 + 9 * j + 3 < e.T := by omega
  have rx := Rx ok
  have hT : e.T = 10 + 9 * e.m + e.R := rfl
  have nz : e.c (4 * j + 2) ≠ 0#32 := ok.nonzero _ (by show _ < 4 * e.m + e.x; omega)
  have pn : (table e).pc (10 + 9 * j + 3 + 1) = e.entry + 48#64 :=
    pc_loop (r := 4) (by decide) on'
  have hw : (table e).word (10 + 9 * j + 3) = 0x34000161#32 := word_loop (r := 3) (by decide) on
  have lo := ok.entryLow
  have pk : (table e).pc (10 + 9 * j + 3) = e.entry + 44#64 := pc_loop (r := 3) (by decide) on
  have d : Table.destination ((table e).pc (10 + 9 * j + 3)) (11 : BitVec 19) = e.entry + 88#64 := by
    rw [pk, destE 44#64 88#64 _ (by decide +kernel)]
  walk_branch_at ok.valid, 0x34000161, hw, lt_len on
  · rw [d]
    bv_omega
  · intro s h
    unfold Forms.Branch.Compare.operand Forms.Branch.Compare.gprValue
    rw [h.gpr]
    show (if ArmFull.Functions.IsZero (BitVec.setWidth 32 ((table e).gpr (10 + 9 * j + 3))[1]) = true
      then _ else _) = _
    rw [gpr_loop (r := 3) (by decide) on, G1, x1_pos (by decide), W_low]
    change (if (e.c (4 * j + 2) == 0#32) = true then _ else _) = _
    have ne : (e.c (4 * j + 2) == 0#32) = false := beq_false_of_ne nz
    simp only [ne, Bool.false_eq_true, ↓reduceIte]
    rw [pk, pn]
    bv_omega
  · show (table e).gpr (10 + 9 * j + 3) = (table e).gpr (10 + 9 * j + 4)
    rw [gpr_loop (r := 3) (by decide) on, gpr_loop (r := 4) (by decide) on',
      x0_lo (by decide), x0_lo (by decide), x1_pos (by decide), x1_pos (by decide)]
    rfl
  · exact (sp_loop on).trans (sp_loop (r := 4) on').symm
  · exact (view_pos (by omega)).trans (view_pos (by omega)).symm
  · exact fun _ => trivial

/-- Row 5 of a trip, character `4j + 3` not zero: stay in the loop. -/
theorem b5 {j : Nat} (on' : 10 + 9 * j + 6 < e.T) : (table e).Block s₀ (10 + 9 * j + 5) 1 := by
  have on : 10 + 9 * j + 5 < e.T := by omega
  have rx := Rx ok
  have hT : e.T = 10 + 9 * e.m + e.R := rfl
  have nz : e.c (4 * j + 3) ≠ 0#32 := ok.nonzero _ (by show _ < 4 * e.m + e.x; omega)
  have pn : (table e).pc (10 + 9 * j + 5 + 1) = e.entry + 56#64 :=
    pc_loop (r := 6) (by decide) on'
  have hw : (table e).word (10 + 9 * j + 5) = 0x34000181#32 := word_loop (r := 5) (by decide) on
  have lo := ok.entryLow
  have pk : (table e).pc (10 + 9 * j + 5) = e.entry + 52#64 := pc_loop (r := 5) (by decide) on
  have d : Table.destination ((table e).pc (10 + 9 * j + 5)) (12 : BitVec 19) = e.entry + 100#64 := by
    rw [pk, destE 52#64 100#64 _ (by decide +kernel)]
  walk_branch_at ok.valid, 0x34000181, hw, lt_len on
  · rw [d]
    bv_omega
  · intro s h
    unfold Forms.Branch.Compare.operand Forms.Branch.Compare.gprValue
    rw [h.gpr]
    show (if ArmFull.Functions.IsZero (BitVec.setWidth 32 ((table e).gpr (10 + 9 * j + 5))[1]) = true
      then _ else _) = _
    rw [gpr_loop (r := 5) (by decide) on, G1, x1_pos (by decide), W_low]
    change (if (e.c (4 * j + 3) == 0#32) = true then _ else _) = _
    have ne : (e.c (4 * j + 3) == 0#32) = false := beq_false_of_ne nz
    simp only [ne, Bool.false_eq_true, ↓reduceIte]
    rw [pk, pn]
    bv_omega
  · show (table e).gpr (10 + 9 * j + 5) = (table e).gpr (10 + 9 * j + 6)
    rw [gpr_loop (r := 5) (by decide) on, gpr_loop (r := 6) (by decide) on',
      x0_lo (by decide), x0_lo (by decide), x1_pos (by decide), x1_pos (by decide)]
    rfl
  · exact (sp_loop on).trans (sp_loop (r := 6) on').symm
  · exact (view_pos (by omega)).trans (view_pos (by omega)).symm
  · exact fun _ => trivial

/-- `add x0, x0, #4`. -/
theorem a6 {j : Nat} (on' : 10 + 9 * j + 7 < e.T) : (table e).Block s₀ (10 + 9 * j + 6) 1 := by
  have on : 10 + 9 * j + 6 < e.T := by omega
  have hw : (table e).word (10 + 9 * j + 6) = 0x91001000#32 := word_loop (r := 6) (by decide) on
  walk_reg_at ok.valid, 0x91001000, hw, lt_len on
  · show (table e).pc (10 + 9 * j + 6) + 4#64 = (table e).pc (10 + 9 * j + 7)
    rw [pc_loop (r := 6) (by decide) on, pc_loop (r := 7) (by decide) on']
    show e.entry + 56#64 + 4#64 = e.entry + 60#64
    bv_omega
  · show ((table e).gpr (10 + 9 * j + 6)).setIfInBounds 0 (((table e).gpr (10 + 9 * j + 6))[0] + 4#64) =
      (table e).gpr (10 + 9 * j + 7)
    rw [gpr_loop (r := 6) (by decide) on, gpr_loop (r := 7) (by decide) on', G0, G_set0,
      x0_lo (by decide), x0_hi (by decide), x1_pos (by decide), x1_pos (by decide)]
    have a : BitVec.ofNat 64 (4 * j) + 4#64 = BitVec.ofNat 64 (4 * j + 4) := by bv_omega
    rw [a]
    rfl
  · exact (sp_loop on).trans (sp_loop (r := 7) on').symm
  · exact (view_pos (by omega)).trans (view_pos (by omega)).symm
  · exact fun _ _ => trivial

/-- Row 8 of a full trip: character `4j + 4` is not zero, go round again. -/
theorem b8 {j : Nat} (hj : j < e.m) : (table e).Block s₀ (10 + 9 * j + 8) 1 := by
  have rx := Rx ok
  have hT : e.T = 10 + 9 * e.m + e.R := rfl
  have on : 10 + 9 * j + 8 < e.T := by omega
  have on' : 10 + 9 * (j + 1) + 0 < e.T := by omega
  have nz : e.c (4 * j + 4) ≠ 0#32 := ok.nonzero _ (by show _ < 4 * e.m + e.x; omega)
  have ix : 10 + 9 * j + 8 + 1 = 10 + 9 * (j + 1) + 0 := by omega
  have pn : (table e).pc (10 + 9 * j + 8 + 1) = e.entry + 68#64 := by
    rw [ix]; exact pc_loop (r := 0) (by decide) on'
  have hw : (table e).word (10 + 9 * j + 8) = 0x34000081#32 := word_loop (r := 8) (by decide) on
  have lo := ok.entryLow
  have pk : (table e).pc (10 + 9 * j + 8) = e.entry + 64#64 := pc_loop (r := 8) (by decide) on
  have d : Table.destination ((table e).pc (10 + 9 * j + 8)) (4 : BitVec 19) = e.entry + 80#64 := by
    rw [pk, destE 64#64 80#64 _ (by decide +kernel)]
  walk_branch_at ok.valid, 0x34000081, hw, lt_len on
  · rw [d]
    bv_omega
  · intro s h
    unfold Forms.Branch.Compare.operand Forms.Branch.Compare.gprValue
    rw [h.gpr]
    show (if ArmFull.Functions.IsZero (BitVec.setWidth 32 ((table e).gpr (10 + 9 * j + 8))[1]) = true
      then _ else _) = _
    rw [gpr_loop (r := 8) (by decide) on, G1, x1_pos (by decide), W_low]
    change (if (e.c (4 * j + 4) == 0#32) = true then _ else _) = _
    have ne : (e.c (4 * j + 4) == 0#32) = false := beq_false_of_ne nz
    simp only [ne, Bool.false_eq_true, ↓reduceIte]
    rw [pk, pn]
    bv_omega
  · rw [ix, gpr_loop (r := 8) (by decide) on, gpr_loop (r := 0) (by decide) on',
      x0_hi (by decide), x0_lo (by decide), x1_pos (by decide), x1_next]
    rfl
  · rw [ix]; exact (sp_loop on).trans (sp_loop (r := 0) on').symm
  · exact (view_pos (by omega)).trans (view_pos (by omega)).symm
  · exact fun _ => trivial

/-- Exit 1: character `4m + 1` is the zero. -/
theorem x1 (hx : e.x = 1) : (table e).Block s₀ (10 + 9 * e.m + 1) 1 := by
  have hR : e.R = 2 := by simp [Wc.R, hx]
  have hT : e.T = 10 + 9 * e.m + e.R := rfl
  have on : 10 + 9 * e.m + 1 < e.T := by omega
  have hL : e.L = 4 * e.m + 1 := by show 4 * e.m + e.x = _; rw [hx]
  have z : e.c (4 * e.m + 1) = 0#32 := by rw [← hL]; exact ok.zero
  have ix : 10 + 9 * e.m + 1 + 1 = e.T + 0 := by omega
  have tl := (tails (e := e)).1 hx
  have pn : (table e).pc (10 + 9 * e.m + 1 + 1) = e.entry + 76#64 := by
    rw [ix, pc_tail (Nat.zero_le _), tl.1]
  have hw : (table e).word (10 + 9 * e.m + 1) = 0x35ffff01#32 := word_loop (r := 1) (by decide) on
  have lo := ok.entryLow
  have pk : (table e).pc (10 + 9 * e.m + 1) = e.entry + 72#64 := pc_loop (r := 1) (by decide) on
  have d : Table.destination ((table e).pc (10 + 9 * e.m + 1)) (524280 : BitVec 19) = e.entry + 40#64 := by
    rw [pk, destE 72#64 40#64 _ (by decide +kernel)]
  walk_branch_at ok.valid, 0x35ffff01, hw, lt_len on
  · rw [d]
    bv_omega
  · intro s h
    unfold Forms.Branch.Compare.operand Forms.Branch.Compare.gprValue
    rw [h.gpr]
    show (if ArmFull.Functions.IsZero (BitVec.setWidth 32 ((table e).gpr (10 + 9 * e.m + 1))[1]) = true
      then _ else _) = _
    rw [gpr_loop (r := 1) (by decide) on, G1, x1_pos (by decide), W_low]
    change (if (e.c (4 * e.m + 1) == 0#32) = true then _ else _) = _
    rw [z]
    simp only [BEq.rfl, ↓reduceIte]
    rw [pk, pn]
    bv_omega
  · rw [ix, gpr_loop (r := 1) (by decide) on, gpr_T0a (by omega), x0_lo (by decide), x1_pos (by decide), hL]
    rfl
  · rw [ix]; exact (sp_loop on).trans (sp_tail (by omega)).symm
  · exact (view_pos (by omega)).trans (view_pos (by omega)).symm
  · exact fun _ => trivial

/-- Exit 2: character `4m + 2` is the zero. -/
theorem x2 (hx : e.x = 2) : (table e).Block s₀ (10 + 9 * e.m + 3) 1 := by
  have hR : e.R = 4 := by simp [Wc.R, hx]
  have hT : e.T = 10 + 9 * e.m + e.R := rfl
  have on : 10 + 9 * e.m + 3 < e.T := by omega
  have hL : e.L = 4 * e.m + 2 := by show 4 * e.m + e.x = _; rw [hx]
  have z : e.c (4 * e.m + 2) = 0#32 := by rw [← hL]; exact ok.zero
  have ix : 10 + 9 * e.m + 3 + 1 = e.T + 0 := by omega
  have tl := (tails (e := e)).2.1 hx
  have pn : (table e).pc (10 + 9 * e.m + 3 + 1) = e.entry + 88#64 := by
    rw [ix, pc_tail (Nat.zero_le _), tl.1]
  have hw : (table e).word (10 + 9 * e.m + 3) = 0x34000161#32 := word_loop (r := 3) (by decide) on
  have lo := ok.entryLow
  have pk : (table e).pc (10 + 9 * e.m + 3) = e.entry + 44#64 := pc_loop (r := 3) (by decide) on
  have d : Table.destination ((table e).pc (10 + 9 * e.m + 3)) (11 : BitVec 19) = e.entry + 88#64 := by
    rw [pk, destE 44#64 88#64 _ (by decide +kernel)]
  walk_branch_at ok.valid, 0x34000161, hw, lt_len on
  · rw [d]
    bv_omega
  · intro s h
    unfold Forms.Branch.Compare.operand Forms.Branch.Compare.gprValue
    rw [h.gpr]
    show (if ArmFull.Functions.IsZero (BitVec.setWidth 32 ((table e).gpr (10 + 9 * e.m + 3))[1]) = true
      then _ else _) = _
    rw [gpr_loop (r := 3) (by decide) on, G1, x1_pos (by decide), W_low]
    change (if (e.c (4 * e.m + 2) == 0#32) = true then _ else _) = _
    rw [z]
    simp only [BEq.rfl, ↓reduceIte]
    rw [d, pn]
  · rw [ix, gpr_loop (r := 3) (by decide) on, gpr_T0a (by omega), x0_lo (by decide), x1_pos (by decide), hL]
    rfl
  · rw [ix]; exact (sp_loop on).trans (sp_tail (by omega)).symm
  · exact (view_pos (by omega)).trans (view_pos (by omega)).symm
  · exact fun _ => trivial

/-- Exit 3: character `4m + 3` is the zero. -/
theorem x3 (hx : e.x = 3) : (table e).Block s₀ (10 + 9 * e.m + 5) 1 := by
  have hR : e.R = 6 := by simp [Wc.R, hx]
  have hT : e.T = 10 + 9 * e.m + e.R := rfl
  have on : 10 + 9 * e.m + 5 < e.T := by omega
  have hL : e.L = 4 * e.m + 3 := by show 4 * e.m + e.x = _; rw [hx]
  have z : e.c (4 * e.m + 3) = 0#32 := by rw [← hL]; exact ok.zero
  have ix : 10 + 9 * e.m + 5 + 1 = e.T + 0 := by omega
  have tl := (tails (e := e)).2.2.1 hx
  have pn : (table e).pc (10 + 9 * e.m + 5 + 1) = e.entry + 100#64 := by
    rw [ix, pc_tail (Nat.zero_le _), tl.1]
  have hw : (table e).word (10 + 9 * e.m + 5) = 0x34000181#32 := word_loop (r := 5) (by decide) on
  have lo := ok.entryLow
  have pk : (table e).pc (10 + 9 * e.m + 5) = e.entry + 52#64 := pc_loop (r := 5) (by decide) on
  have d : Table.destination ((table e).pc (10 + 9 * e.m + 5)) (12 : BitVec 19) = e.entry + 100#64 := by
    rw [pk, destE 52#64 100#64 _ (by decide +kernel)]
  walk_branch_at ok.valid, 0x34000181, hw, lt_len on
  · rw [d]
    bv_omega
  · intro s h
    unfold Forms.Branch.Compare.operand Forms.Branch.Compare.gprValue
    rw [h.gpr]
    show (if ArmFull.Functions.IsZero (BitVec.setWidth 32 ((table e).gpr (10 + 9 * e.m + 5))[1]) = true
      then _ else _) = _
    rw [gpr_loop (r := 5) (by decide) on, G1, x1_pos (by decide), W_low]
    change (if (e.c (4 * e.m + 3) == 0#32) = true then _ else _) = _
    rw [z]
    simp only [BEq.rfl, ↓reduceIte]
    rw [d, pn]
  · rw [ix, gpr_loop (r := 5) (by decide) on, gpr_T0a (by omega), x0_lo (by decide), x1_pos (by decide), hL]
    rfl
  · rw [ix]; exact (sp_loop on).trans (sp_tail (by omega)).symm
  · exact (view_pos (by omega)).trans (view_pos (by omega)).symm
  · exact fun _ => trivial

/-- Exit 4: character `4m + 4` is the zero. -/
theorem x4 (hx : e.x = 4) : (table e).Block s₀ (10 + 9 * e.m + 8) 1 := by
  have hR : e.R = 9 := by simp [Wc.R, hx]
  have hT : e.T = 10 + 9 * e.m + e.R := rfl
  have on : 10 + 9 * e.m + 8 < e.T := by omega
  have hL : e.L = 4 * e.m + 4 := by show 4 * e.m + e.x = _; rw [hx]
  have z : e.c (4 * e.m + 4) = 0#32 := by rw [← hL]; exact ok.zero
  have ix : 10 + 9 * e.m + 8 + 1 = e.T + 0 := by omega
  have tl := (tails (e := e)).2.2.2 hx
  have pn : (table e).pc (10 + 9 * e.m + 8 + 1) = e.entry + 80#64 := by
    rw [ix, pc_tail (Nat.zero_le _), tl.1]
  have hw : (table e).word (10 + 9 * e.m + 8) = 0x34000081#32 := word_loop (r := 8) (by decide) on
  have lo := ok.entryLow
  have pk : (table e).pc (10 + 9 * e.m + 8) = e.entry + 64#64 := pc_loop (r := 8) (by decide) on
  have d : Table.destination ((table e).pc (10 + 9 * e.m + 8)) (4 : BitVec 19) = e.entry + 80#64 := by
    rw [pk, destE 64#64 80#64 _ (by decide +kernel)]
  walk_branch_at ok.valid, 0x34000081, hw, lt_len on
  · rw [d]
    bv_omega
  · intro s h
    unfold Forms.Branch.Compare.operand Forms.Branch.Compare.gprValue
    rw [h.gpr]
    show (if ArmFull.Functions.IsZero (BitVec.setWidth 32 ((table e).gpr (10 + 9 * e.m + 8))[1]) = true
      then _ else _) = _
    rw [gpr_loop (r := 8) (by decide) on, G1, x1_pos (by decide), W_low]
    change (if (e.c (4 * e.m + 4) == 0#32) = true then _ else _) = _
    rw [z]
    simp only [BEq.rfl, ↓reduceIte]
    rw [d, pn]
  · rw [ix, gpr_loop (r := 8) (by decide) on, gpr_T0b hx, x0_hi (by decide), x1_pos (by decide), hL]
    rfl
  · rw [ix]; exact (sp_loop on).trans (sp_tail (by omega)).symm
  · exact (view_pos (by omega)).trans (view_pos (by omega)).symm
  · exact fun _ => trivial

/-- `add x0, x0, #1` after exit 1. -/
theorem ta1 (hx : e.x = 1) : (table e).Block s₀ (e.T + 0) 1 := by
  have tl := (tails (e := e)).1 hx
  have hL : e.L = 4 * e.m + 1 := by show 4 * e.m + e.x = _; rw [hx]
  have hw : (table e).word (e.T + 0) = 0x91000400#32 := by rw [word_tail, tl.1]; rfl
  have hi : e.T + 0 + 1 < (table e).len := by show _ < e.T + e.tl + 1; omega
  walk_reg_at ok.valid, 0x91000400, hw, hi
  · show (table e).pc (e.T + 0) + 4#64 = (table e).pc (e.T + 1)
    rw [pc_tail (by omega), pc_tail (by omega), tl.1, tl.2.1]
    have lo := ok.entryLow
    show e.entry + 76#64 + 4#64 = e.entry + 80#64
    bv_omega
  · show ((table e).gpr (e.T + 0)).setIfInBounds 0 (((table e).gpr (e.T + 0))[0] + 1#64) =
      (table e).gpr (e.T + 1)
    rw [gpr_T0a (by omega), gpr_T1 (by omega), G0, G_set0, hL]
    have a : BitVec.ofNat 64 (4 * e.m) + 1#64 = BitVec.ofNat 64 (4 * e.m + 1) := by bv_omega
    rw [a]
  · exact (sp_tail (by omega)).trans (sp_tail (by omega)).symm
  · exact (view_pos (by have := T_ge ok; omega)).trans (view_pos (by omega)).symm
  · exact fun _ _ => trivial

/-- `add x0, x0, #2` after exit 2. -/
theorem ta2 (hx : e.x = 2) : (table e).Block s₀ (e.T + 0) 1 := by
  have tl := (tails (e := e)).2.1 hx
  have hL : e.L = 4 * e.m + 2 := by show 4 * e.m + e.x = _; rw [hx]
  have hw : (table e).word (e.T + 0) = 0x91000800#32 := by rw [word_tail, tl.1]; rfl
  have hi : e.T + 0 + 1 < (table e).len := by show _ < e.T + e.tl + 1; omega
  walk_reg_at ok.valid, 0x91000800, hw, hi
  · show (table e).pc (e.T + 0) + 4#64 = (table e).pc (e.T + 1)
    rw [pc_tail (by omega), pc_tail (by omega), tl.1, tl.2.1]
    have lo := ok.entryLow
    show e.entry + 88#64 + 4#64 = e.entry + 92#64
    bv_omega
  · show ((table e).gpr (e.T + 0)).setIfInBounds 0 (((table e).gpr (e.T + 0))[0] + 2#64) =
      (table e).gpr (e.T + 1)
    rw [gpr_T0a (by omega), gpr_T1 (by omega), G0, G_set0, hL]
    have a : BitVec.ofNat 64 (4 * e.m) + 2#64 = BitVec.ofNat 64 (4 * e.m + 2) := by bv_omega
    rw [a]
  · exact (sp_tail (by omega)).trans (sp_tail (by omega)).symm
  · exact (view_pos (by have := T_ge ok; omega)).trans (view_pos (by omega)).symm
  · exact fun _ _ => trivial

/-- `add x0, x0, #3` after exit 3. -/
theorem ta3 (hx : e.x = 3) : (table e).Block s₀ (e.T + 0) 1 := by
  have tl := (tails (e := e)).2.2.1 hx
  have hL : e.L = 4 * e.m + 3 := by show 4 * e.m + e.x = _; rw [hx]
  have hw : (table e).word (e.T + 0) = 0x91000c00#32 := by rw [word_tail, tl.1]; rfl
  have hi : e.T + 0 + 1 < (table e).len := by show _ < e.T + e.tl + 1; omega
  walk_reg_at ok.valid, 0x91000c00, hw, hi
  · show (table e).pc (e.T + 0) + 4#64 = (table e).pc (e.T + 1)
    rw [pc_tail (by omega), pc_tail (by omega), tl.1, tl.2.1]
    have lo := ok.entryLow
    show e.entry + 100#64 + 4#64 = e.entry + 104#64
    bv_omega
  · show ((table e).gpr (e.T + 0)).setIfInBounds 0 (((table e).gpr (e.T + 0))[0] + 3#64) =
      (table e).gpr (e.T + 1)
    rw [gpr_T0a (by omega), gpr_T1 (by omega), G0, G_set0, hL]
    have a : BitVec.ofNat 64 (4 * e.m) + 3#64 = BitVec.ofNat 64 (4 * e.m + 3) := by bv_omega
    rw [a]
  · exact (sp_tail (by omega)).trans (sp_tail (by omega)).symm
  · exact (view_pos (by have := T_ge ok; omega)).trans (view_pos (by omega)).symm
  · exact fun _ _ => trivial

/-- `ldp x29, x30, [sp], #16`. -/
theorem pop {p : Nat} (hp : p + 1 = e.tl) (g : (table e).gpr (e.T + p) = e.G (BitVec.ofNat 64 e.L) (e.W e.L))
    (hw : (table e).word (e.T + p) = 0xa8c17bfd#32)
    (pcs : (table e).pc (e.T + p) + 4#64 = (table e).pc (e.T + p + 1)) :
    (table e).Block s₀ (e.T + p) 1 := by
  have t := T_ge ok
  have hi : e.T + p + 1 < (table e).len := by show _ < e.T + e.tl + 1; omega
  walk_mem_at ok.valid, 0xa8c17bfd, hw, hi, readFrame ok (k := e.T + p) (by omega)
  · exact sp_tail (by omega)
  · intro _
    rw [sp_tail (by omega)]
    exact ok.fpOK
  · exact pcs
  · show (((table e).gpr (e.T + p)).setIfInBounds 29 e.g0[29]).setIfInBounds 30 e.g0[30] =
      (table e).gpr (e.T + (p + 1))
    rw [g, gpr_done (by omega)]
  · show (table e).sp (e.T + p) + LdpPost.offset ⟨1,2,30,31,29⟩ = (table e).sp (e.T + (p + 1))
    rw [sp_tail (by omega), sp_done (by omega)]
    have o : LdpPost.offset ⟨1,2,30,31,29⟩ = 16#64 := by decide
    rw [o]
    show e.sp - 16#64 + 16#64 = e.sp
    bv_omega
  · exact (view_pos (by omega)).trans (view_pos (by omega)).symm
  · exact fun _ => trivial


/-- The ten instructions before the loop. -/
theorem head : (table e).Block s₀ 0 10 :=
  (((((((((p0 ok).append (p1 ok)).append (p2 ok)).append (p3 ok)).append (p4 ok)).append (p5 ok)).append (p6 ok)).append (p7 ok)).append (p8 ok)).append (p9 ok)

/-- One full trip: four more characters, none zero. -/
theorem trip {j : Nat} (hj : j < e.m) : (table e).Block s₀ (10 + j * 9) 9 := by
  have rx := Rx ok
  have hT : e.T = 10 + 9 * e.m + e.R := rfl
  rw [Nat.mul_comm]
  exact ((((((((l0 ok (j := j) (by omega)).append (b1 ok (j := j) (by omega))).append (l2 ok (j := j) (by omega))).append (b3 ok (j := j) (by omega))).append (l4 ok (j := j) (by omega))).append (b5 ok (j := j) (by omega))).append (a6 ok (j := j) (by omega))).append (l7 ok (j := j) (by omega))).append (b8 ok hj)

theorem popAt {p i0 : Nat} (hp : p + 1 = e.tl)
    (g : (table e).gpr (e.T + p) = e.G (BitVec.ofNat 64 e.L) (e.W e.L))
    (t0 : e.tail p = i0) (t1 : e.tail (p + 1) = i0 + 1) (h20 : i0 = 20 ∨ i0 = 23 ∨ i0 = 26) :
    (table e).Block s₀ (e.T + p) 1 := by
  have lo := ok.entryLow
  refine pop ok hp g ?_ ?_
  · rw [word_tail, t0]
    rcases h20 with h | h | h <;> rw [h] <;> rfl
  · show (table e).pc (e.T + p) + 4#64 = (table e).pc (e.T + (p + 1))
    rw [pc_tail (by omega), pc_tail (by omega), t0, t1]
    rcases h20 with h | h | h <;> subst h <;> bv_omega

/-- The last, partial trip and the epilogue up to `ret`. -/
theorem last : (table e).Block s₀ (10 + e.m * 9) (e.R + e.tl) := by
  have hT : e.T = 10 + 9 * e.m + e.R := rfl
  rw [Nat.mul_comm]
  rcases Rx ok with ⟨hx,hR⟩ | ⟨hx,hR⟩ | ⟨hx,hR⟩ | ⟨hx,hR⟩
  · have tl := (tails (e := e)).1 hx
    have a := ta1 ok hx
    have b := popAt ok (p := 1) (by omega) (gpr_T1 (by omega)) tl.2.1 tl.2.2.1 (Or.inl rfl)
    rw [hT, hR] at a b
    rw [hR, tl.2.2.2]
    exact (((l0 ok (j := e.m) (by omega)).append (x1 ok hx)).append (a)).append (b)
  · have tl := (tails (e := e)).2.1 hx
    have a := ta2 ok hx
    have b := popAt ok (p := 1) (by omega) (gpr_T1 (by omega)) tl.2.1 tl.2.2.1 (Or.inr (Or.inl rfl))
    rw [hT, hR] at a b
    rw [hR, tl.2.2.2]
    exact (((((l0 ok (j := e.m) (by omega)).append (b1 ok (j := e.m) (by omega))).append (l2 ok (j := e.m) (by omega))).append (x2 ok hx)).append (a)).append (b)
  · have tl := (tails (e := e)).2.2.1 hx
    have a := ta3 ok hx
    have b := popAt ok (p := 1) (by omega) (gpr_T1 (by omega)) tl.2.1 tl.2.2.1 (Or.inr (Or.inr rfl))
    rw [hT, hR] at a b
    rw [hR, tl.2.2.2]
    exact (((((((l0 ok (j := e.m) (by omega)).append (b1 ok (j := e.m) (by omega))).append (l2 ok (j := e.m) (by omega))).append (b3 ok (j := e.m) (by omega))).append (l4 ok (j := e.m) (by omega))).append (x3 ok hx)).append (a)).append (b)
  · have tl := (tails (e := e)).2.2.2 hx
    have b := popAt ok (p := 0) (by omega) (gpr_T0b hx) tl.1 tl.2.1 (Or.inl rfl)
    rw [hT, hR] at b
    rw [hR, tl.2.2]
    exact (((((((((l0 ok (j := e.m) (by omega)).append (b1 ok (j := e.m) (by omega))).append (l2 ok (j := e.m) (by omega))).append (b3 ok (j := e.m) (by omega))).append (l4 ok (j := e.m) (by omega))).append (b5 ok (j := e.m) (by omega))).append (a6 ok (j := e.m) (by omega))).append (l7 ok (j := e.m) (by omega))).append (x4 ok hx)).append (b)

/-- Everything before the return. -/
theorem front : (table e).Block s₀ 0 (e.T + e.tl) := by
  have all := Table.Block.loop (k := e.m) (head ok) (fun j hj => trip ok hj) (last ok)
  have hT : e.T = 10 + 9 * e.m + e.R := rfl
  rwa [show 10 + e.m * 9 + (e.R + e.tl) = e.T + e.tl by omega] at all

theorem word_ret : (table e).word (e.T + e.tl) = 0xd65f03c0#32 := by
  rw [word_tail]
  rcases Rx ok with ⟨hx,_⟩ | ⟨hx,_⟩ | ⟨hx,_⟩ | ⟨hx,_⟩
  · have tl := (tails (e := e)).1 hx
    rw [tl.2.2.2, tl.2.2.1]; rfl
  · have tl := (tails (e := e)).2.1 hx
    rw [tl.2.2.2, tl.2.2.1]; rfl
  · have tl := (tails (e := e)).2.2.1 hx
    rw [tl.2.2.2, tl.2.2.1]; rfl
  · have tl := (tails (e := e)).2.2.2 hx
    rw [tl.2.2, tl.2.1]; rfl

/-- `wcslen` of a string of `L = 4m + x` nonzero 32-bit characters followed by a zero one
returns `L` in `x0`, with `x29`, `x30` and `sp` as at entry. The only bytes written are the 16
bytes of its own frame below the entry `sp`: every other low (untagged) byte reads as at
entry. It reads the `L + 1` characters `src .. src + 4L + 3` and its own frame. -/
theorem length : ∃ t, (table e).Returned s₀ t ∧ t.regs.gpr[0] = BitVec.ofNat 64 e.L ∧
    t.regs.gpr[29] = e.g0[29] ∧ t.regs.gpr[30] = e.g0[30] ∧ t.regs.SP_EL0 = e.sp ∧
    ∀ q, Untagged q → ¬ (q - e.fp).toNat < 16 → el0ReadByte? (seeReset t) q = e.V q := by
  have ck : ChecksFor (rebuildAvoid ++ fpLocs) (0xd65f03c0#32) :=
    ⟨by decide +kernel, by decide +kernel⟩
  have hw := word_ret ok
  have t10 := T_ge ok
  have gl : (table e).gpr (table e).len = _ := gpr_done (e := e) (p := e.tl + 1) (by omega)
  obtain ⟨t,ret,row⟩ := Table.returnLR ok.valid (i := e.T + e.tl) rfl ok.site (front ok) ok.start
    (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel)
    (by rw [hw]; decide +kernel) (by rw [hw]; exact ck.indirect rfl)
    (by rw [gpr_done (Nat.le_refl _)]; simp; rfl)
    (by
      show e.g0[30] = e.pcAt e.len
      unfold Wc.pcAt
      simp only [Nat.lt_irrefl, ↓reduceIte])
    ((gpr_done (Nat.le_refl _)).trans gl.symm)
    ((sp_done (Nat.le_refl _)).trans (sp_done (e := e) (p := e.tl + 1) (by omega)).symm)
    ((view_pos (by omega)).trans (view_pos (k := e.T + (e.tl + 1)) (by omega)).symm)
    (fun _ => trivial)
  refine ⟨t,ret,?_,?_,?_,?_,?_⟩
  · rw [row.gpr, gl]
    simp [G0]
  · rw [row.gpr, gl]
    simp
  · rw [row.gpr, gl]
    simp
  · rw [row.sp]
    exact sp_done (e := e) (p := e.tl + 1) (by omega)
  · intro q hq out
    rw [row.view q hq]
    show e.viewAt e.len q = _
    have ne : ¬ e.len = 0 := by have := len_pos ok; omega
    unfold Wc.viewAt Wc.V1 patch
    simp only [ne, out, ↓reduceIte]

end

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Wcslen
end
