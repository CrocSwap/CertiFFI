/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.Memmove
public import CertiFFI.Card.Walk.FlagsHi
public import CertiFFI.Card.Walk.WalkBytePost

/-! `__wrap_memcpy` as a looped walk for any positive count, source and destination disjoint. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove
open SvebM1b KitL1 S3RebuildCfg CycleKeepsUserSplitPL KitMem
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal storeData)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The seven words (stand-in for the generated listing `Listings.Memcpy.words`). -/
def words : Nat → BitVec 32
  | 0 => 0xb40000c2#32
  | 1 => 0xaa0003e3#32
  | 2 => 0x38401424#32
  | 3 => 0x38001464#32
  | 4 => 0xf1000442#32
  | 5 => 0x54ffffa1#32
  | _ => 0xd65f03c0#32

def initial : Nat → Nat
  | 0 => 0
  | _ => 1

/-- Static word index of trajectory row `k` for `n` trips (the generated `Loop.sidx`). -/
def sidx (n k : Nat) : Nat :=
  if k < 2 then initial k
  else if k < 2 + 4 * n then 2 + (k - 2) % 4 else 6

def pcAt (base ret : BitVec 64) (n k : Nat) :=
  if k < 4 * n + 3 then base + BitVec.ofNat 64 (4 * sidx n k) else ret

variable (e : Ent)

/-- One iteration position. -/
def body (r : Nat) (p : Ent.Row) : Ent.Row :=
  match r with
  | 0 => ((p.1.setIfInBounds 4 (loadVal 8 32 false
      (Sail.BitVec.castWidth ((p.2 p.1[1]).getD 0#8)))).setIfInBounds 1 (p.1[1] + 1#64), p.2)
  | 1 => (p.1.setIfInBounds 3 (p.1[3] + 1#64), patch p.2 p.1[3] (dbytes 8) (fun i =>
      (Sail.BitVec.castWidth (storeData 8 4#5 (onGpr p.1)) : BitVec (dbytes 8 * 8)).extractLsb'
        (8 * i) 8))
  | 2 => (p.1.setIfInBounds 2 (p.1[2] - 1#64), p.2)
  | _ => p

def step (k : Nat) (p : Ent.Row) : Ent.Row :=
  if k = 1 then (p.1.setIfInBounds 3 p.1[0], p.2)
  else if 2 ≤ k ∧ k < 2 + 4 * e.n then body ((k - 2) % 4) p else p

def rowAt : Nat → Ent.Row
  | 0 => (e.g0, e.V)
  | k + 1 => step e k (rowAt k)

def Region (pc : BitVec 64) : Prop := ∃ k < 7, pc = e.entry + BitVec.ofNat 64 (4 * k)

/-- At the latch of trip `j` the zero flag says whether the count ran out. -/
def Conds (k : Nat) (t : State) : Prop :=
  ∀ j, j < e.n → k = 2 + 4 * j + 3 → t.regs.PSTATE.Z = if j + 1 = e.n then 1#1 else 0#1

def table : Table where
  len := 4 * e.n + 3
  pc := pcAt e.entry e.g0[30] e.n
  word := fun k => words (sidx e.n k)
  gpr := fun k => (rowAt e k).1
  sp := fun _ => e.sp
  view := fun k => (rowAt e k).2
  region := Region e
  writes := e.foot
  ret := e.g0[30]
  test := Conds e

variable {e} {s₀ : State}

theorem sidx_body {j r : Nat} (hj : j < e.n) (hr : r < 4) : sidx e.n (2 + 4 * j + r) = 2 + r := by
  unfold sidx
  have a : ¬ 2 + 4 * j + r < 2 := by omega
  have c : 2 + 4 * j + r < 2 + 4 * e.n := by omega
  have d : (2 + 4 * j + r - 2) % 4 = r := by omega
  simp only [a, c, d, ↓reduceIte]

theorem rowAt_succ (k : Nat) : rowAt e (k + 1) = step e k (rowAt e k) := rfl

theorem step_body {j r : Nat} (hj : j < e.n) (hr : r < 4) (p : Ent.Row) :
    step e (2 + 4 * j + r) p = body r p := by
  unfold step
  have a : ¬ 2 + 4 * j + r = 1 := by omega
  have c : 2 ≤ 2 + 4 * j + r ∧ 2 + 4 * j + r < 2 + 4 * e.n := by omega
  have d : (2 + 4 * j + r - 2) % 4 = r := by omega
  simp only [a, c, d, and_self, ↓reduceIte]

theorem word_body {j r : Nat} (hj : j < e.n) (hr : r < 4) :
    (table e).word (2 + 4 * j + r) = words (2 + r) := by
  show words (sidx e.n (2 + 4 * j + r)) = _
  rw [sidx_body hj hr]

theorem pc_body {j r : Nat} (hj : j < e.n) (hr : r < 4) :
    (table e).pc (2 + 4 * j + r) = e.entry + BitVec.ofNat 64 (4 * (2 + r)) := by
  show pcAt e.entry e.g0[30] e.n (2 + 4 * j + r) = _
  unfold pcAt
  have lt : 2 + 4 * j + r < 4 * e.n + 3 := by omega
  simp only [lt, ↓reduceIte, sidx_body hj hr]

theorem row_pos {j r : Nat} (hj : j < e.n) (hr : r < 4) :
    rowAt e (2 + 4 * j + r + 1) = body r (rowAt e (2 + 4 * j + r)) := by
  rw [rowAt_succ, step_body hj hr]

/-- The effects of one trip. -/
def iter (p : Ent.Row) : Ent.Row := body 2 (body 1 (body 0 p))

theorem pos1 {j : Nat} (hj : j < e.n) :
    rowAt e (2 + 4 * j + 1) = body 0 (rowAt e (2 + 4 * j)) := row_pos hj (r := 0) (by decide)

theorem pos2 {j : Nat} (hj : j < e.n) :
    rowAt e (2 + 4 * j + 2) = body 1 (body 0 (rowAt e (2 + 4 * j))) := by
  have h : rowAt e (2 + 4 * j + 2) = _ := row_pos hj (r := 1) (by decide)
  rw [h, pos1 hj]

theorem pos3 {j : Nat} (hj : j < e.n) : rowAt e (2 + 4 * j + 3) = iter (rowAt e (2 + 4 * j)) := by
  have h : rowAt e (2 + 4 * j + 3) = _ := row_pos hj (r := 2) (by decide)
  rw [h, pos2 hj]
  rfl

theorem head_succ {j : Nat} (hj : j < e.n) :
    rowAt e (2 + 4 * (j + 1)) = iter (rowAt e (2 + 4 * j)) := by
  have h : rowAt e (2 + 4 * j + 4) = _ := row_pos hj (r := 3) (by decide)
  rw [show 2 + 4 * (j + 1) = 2 + 4 * j + 4 by omega, h, pos3 hj]
  rfl

theorem at2 : rowAt e 2 = (e.g0.setIfInBounds 3 e.g0[0], e.V) := rfl

/-- The byte loaded into `w4` is the byte stored from `w4`. -/
theorem roundtrip (g : Vector (BitVec 64) 31) (b : BitVec 8) (v : BitVec 64) :
    ((Sail.BitVec.castWidth (storeData 8 4#5
        (onGpr ((g.setIfInBounds 4 (loadVal 8 32 false (Sail.BitVec.castWidth b))).setIfInBounds
          1 v))) : BitVec (dbytes 8 * 8)).extractLsb' (8 * 0) 8) = b := by
  show ((Sail.BitVec.castWidth (storeData 8 4#5
        (onGpr ((g.setIfInBounds 4 (loadVal 8 32 false (Sail.BitVec.castWidth b))).setIfInBounds
          1 v))) : BitVec 8).extractLsb' 0 8) = b
  simp [storeData, loadVal, onGpr, Sail.BitVec.castWidth, Sail.BitVec.zeroExtend]
  try exact BitVec.eq_of_toNat_eq (by simp [BitVec.extractLsb, BitVec.extractLsb'])

/-- Registers and bytes after `j` trips with `c` bytes still to copy. -/
structure Inv (e : Ent) (j c : Nat) (p : Ent.Row) : Prop where
  x0 : p.1[0] = e.dst
  x1 : p.1[1] = e.src + BitVec.ofNat 64 j
  x2 : p.1[2] = BitVec.ofNat 64 c
  x3 : p.1[3] = e.dst + BitVec.ofNat 64 j
  x30 : p.1[30] = e.g0[30]
  out : ∀ q, ¬ (q - e.dst).toNat < j → p.2 q = e.V q
  done : ∀ i < j, p.2 (e.dst + BitVec.ofNat 64 i) = e.V (e.src + BitVec.ofNat 64 i)

theorem inv_zero (count : e.g0[2] = BitVec.ofNat 64 e.n) : Inv e 0 e.n (rowAt e 2) := by
  rw [at2]
  refine ⟨?_,?_,?_,?_,?_,fun _ _ => rfl,?_⟩ <;> simp [count]

theorem Inv.step {j c : Nat} {p : Ent.Row} (h : Inv e j (c + 1) p) (hj : j < e.n)
    (low : e.dst.toNat + e.n ≤ 2^55) (srcLow : e.src.toNat + e.n ≤ 2^55)
    (sep : e.dst.toNat + e.n ≤ e.src.toNat ∨ e.src.toNat + e.n ≤ e.dst.toNat)
    (rd : ∃ b, e.V (e.src + BitVec.ofNat 64 j) = some b) : Inv e (j + 1) c (iter p) := by
  obtain ⟨g,V⟩ := p
  obtain ⟨h0,h1,h2,h3,h30,out,dn⟩ := h
  simp only at h0 h1 h2 h3 h30 out dn
  obtain ⟨b,hb⟩ := rd
  have m1 : g[1] + 1#64 = e.src + BitVec.ofNat 64 (j + 1) := by
    rw [h1, BitVec.ofNat_add, BitVec.add_assoc]
  have m2 : g[2] - 1#64 = BitVec.ofNat 64 c := by
    rw [h2, BitVec.ofNat_add, BitVec.add_sub_cancel]
  have m3 : g[3] + 1#64 = e.dst + BitVec.ofNat 64 (j + 1) := by
    rw [h3, BitVec.ofNat_add, BitVec.add_assoc]
  have d1 : dbytes 8 = 1 := by decide
  have vw : (iter (g,V)).2 = patch V (e.dst + BitVec.ofNat 64 j) (dbytes 8) (fun _ => b) := by
    simp only [iter, body]
    have g3 : ∀ v w : BitVec 64, ((g.setIfInBounds 4 v).setIfInBounds 1 w)[3] = g[3] := by
      intro v w; simp
    simp only [g3, h1, h3]
    funext q
    unfold patch
    split
    · rename_i hit
      have z : (q - (e.dst + BitVec.ofNat 64 j)).toNat = 0 := by omega
      rw [z]
      dsimp only
      rw [roundtrip, out _ (by rcases sep with s | s <;> bv_omega), hb]
      rfl
    · rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simp [iter, body, h0]
  · simp [iter, body]
    exact m1
  · simp [iter, body]
    exact m2
  · simp [iter, body]
    exact m3
  · simp [iter, body, h30]
  · intro q hq
    rw [vw]
    unfold patch
    have ne : ¬ (q - (e.dst + BitVec.ofNat 64 j)).toNat < dbytes 8 := by
      rw [d1]
      intro k
      apply hq
      bv_omega
    simp only [ne, ↓reduceIte]
    exact out q (by intro k; apply hq; omega)
  · intro i hi
    rw [vw]
    unfold patch
    by_cases hit : i = j
    · subst hit
      have z : (e.dst + BitVec.ofNat 64 i - (e.dst + BitVec.ofNat 64 i)).toNat = 0 := by simp
      have d : 0 < dbytes 8 := by decide
      simp only [z, d, ↓reduceIte]
      exact hb.symm
    · have ne : ¬ (e.dst + BitVec.ofNat 64 i - (e.dst + BitVec.ofNat 64 j)).toNat < dbytes 8 := by
        rw [d1]
        bv_omega
      simp only [ne, ↓reduceIte]
      exact dn i (by omega)

/-- Entry facts for copying `n > 0` bytes from `src` to a disjoint `dst`. -/
structure Ok (e : Ent) (s₀ : State) : Prop where
  valid : (table e).Valid
  pos : 0 < e.n
  count : e.g0[2] = BitVec.ofNat 64 e.n
  low : e.dst.toNat + e.n ≤ 2^55
  srcLow : e.src.toNat + e.n ≤ 2^55
  sep : e.dst.toNat + e.n ≤ e.src.toNat ∨ e.src.toNat + e.n ≤ e.dst.toNat
  entryLow : e.entry.toNat + 28 ≤ 2^55
  readable : ∀ j < e.n, ∃ b, e.V (e.src + BitVec.ofNat 64 j) = some b
  normal : ∀ j < e.n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
    (e.src + BitVec.ofNat 64 j)
  store : ∀ j < e.n, StoreAccess s₀ (e.dst + BitVec.ofNat 64 j) (dbytes 8)
  site : (table e).ReturnSite s₀
  start : (table e).At s₀ 0 s₀

theorem len_body {j r : Nat} (hj : j < e.n) (hr : r < 4) : 2 + 4 * j + r + 1 < (table e).len := by
  show _ < 4 * e.n + 3
  omega

theorem pc_step {j r : Nat} (hj : j < e.n) (hr : r < 3) :
    (table e).pc (2 + 4 * j + r) + 4#64 = (table e).pc (2 + 4 * j + r + 1) := by
  have b : (table e).pc (2 + 4 * j + r + 1) = _ := pc_body hj (r := r + 1) (by omega)
  rw [pc_body hj (by omega), b]
  bv_omega

theorem gpr_step {j r : Nat} (hj : j < e.n) (hr : r < 4) :
    (table e).gpr (2 + 4 * j + r + 1) = (body r (rowAt e (2 + 4 * j + r))).1 :=
  congrArg Prod.fst (row_pos hj hr)

theorem view_step {j r : Nat} (hj : j < e.n) (hr : r < 4) :
    (table e).view (2 + 4 * j + r + 1) = (body r (rowAt e (2 + 4 * j + r))).2 :=
  congrArg Prod.snd (row_pos hj hr)

section
variable (ok : Ok e s₀)
include ok

/-- At the head of trip `j`, `c + 1` bytes remain with `c + j + 1 = n`. -/
theorem head_inv {j : Nat} (hj : j < e.n) :
    ∃ c, c + j + 1 = e.n ∧ Inv e j (c + 1) (rowAt e (2 + 4 * j)) := by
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
    exact inv.step (by omega) ok.low ok.srcLow ok.sep (ok.readable j (by omega))

theorem read0 {j : Nat} (hj : j < e.n) :
    (table e).ReadAt s₀ (2 + 4 * j + 0) (rowAt e (2 + 4 * j + 0)).1[1] 1
      (((rowAt e (2 + 4 * j + 0)).2 (rowAt e (2 + 4 * j + 0)).1[1]).getD 0#8) := by
  obtain ⟨c,hc,inv⟩ := head_inv ok hj
  have lo := ok.low
  have sl := ok.srcLow
  have sp := ok.sep
  obtain ⟨b,hb⟩ := ok.readable j hj
  have a1 : (rowAt e (2 + 4 * j + 0)).1[1] = e.src + BitVec.ofNat 64 j := inv.x1
  have val : (rowAt e (2 + 4 * j + 0)).2 (rowAt e (2 + 4 * j + 0)).1[1] = some b := by
    rw [a1]
    show (rowAt e (2 + 4 * j)).2 _ = _
    rw [inv.out _ (by rcases sp with s | s <;> bv_omega), hb]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    show (rowAt e (2 + 4 * j + 0)).2 _ = _
    rw [BitVec.add_zero, val]
    simp
  · intro i hi
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero, a1]
    exact ok.normal j hj
  · rw [a1]
    bv_omega

/-- `ldrb w4, [x1], #1`. -/
theorem row0 {j : Nat} (hj : j < e.n) : (table e).Block s₀ (2 + 4 * j + 0) 1 := by
  have hw : (table e).word (2 + 4 * j + 0) = 0x38401424#32 := word_body hj (r := 0) (by decide)
  walk_byte_post_at ok.valid, 0x38401424, hw, len_body hj (r := 0) (by decide), read0 ok hj
  · simp [Table.base, rd64G]
    rfl
  · exact pc_step hj (r := 0) (by decide)
  · have o : LdrbImmPost.offset ⟨1,1,4⟩ = 1#64 := by decide
    rw [gpr_step hj (r := 0) (by decide), o, ite_eq_right (by decide)]
    rfl
  · rfl
  · exact Eq.trans (by rfl) (view_step hj (r := 0) (by decide)).symm
  · exact fun t j' _ h => by omega

theorem write1 {j : Nat} (hj : j < e.n) :
    (table e).WriteAt s₀ (rowAt e (2 + 4 * j + 1)).1[3] (dbytes 8) := by
  obtain ⟨c,hc,inv⟩ := head_inv ok hj
  have eq : (rowAt e (2 + 4 * j + 1)).1[3] = e.dst + BitVec.ofNat 64 j := by
    rw [pos1 hj]
    simp [body]
    exact inv.x3
  rw [eq]
  refine ⟨ok.store j hj,?_⟩
  rintro q ⟨i,hi,rfl⟩
  obtain rfl : i = 0 := by
    have d1 : dbytes 8 = 1 := by decide
    omega
  exact ⟨j,by omega,by simp⟩

/-- `strb w4, [x3], #1`. -/
theorem row1 {j : Nat} (hj : j < e.n) : (table e).Block s₀ (2 + 4 * j + 1) 1 := by
  have hw : (table e).word (2 + 4 * j + 1) = 0x38001464#32 := word_body hj (r := 1) (by decide)
  walk_byte_post_at ok.valid, 0x38001464, hw, len_body hj (r := 1) (by decide), write1 ok hj
  · simp [Table.base, rd64G]
    rfl
  · exact pc_step hj (r := 1) (by decide)
  · have o : StrbImmPost.offset ⟨1,3,4⟩ = 1#64 := by decide
    rw [gpr_step hj (r := 1) (by decide), o, ite_eq_right (by decide)]
    rfl
  · rfl
  · rw [view_step hj (r := 1) (by decide)]
    rfl
  · exact fun t j' _ h => by omega

/-- `subs x2, x2, #1`: the zero flag says whether this was the last byte. -/
theorem row2 {j : Nat} (hj : j < e.n) : (table e).Block s₀ (2 + 4 * j + 2) 1 := by
  have hw : (table e).word (2 + 4 * j + 2) = 0xf1000442#32 := word_body hj (r := 2) (by decide)
  walk_reg_at ok.valid, 0xf1000442, hw, len_body hj (r := 2) (by decide)
  · exact pc_step hj (r := 2) (by decide)
  · refine Eq.trans ?_ (gpr_step hj (r := 2) (by decide)).symm
    show ((table e).gpr (2 + 4 * j + 2)).setIfInBounds 2
      (ArmFull.Functions.AddWithCarry ((table e).gpr (2 + 4 * j + 2))[2]
        (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 true 1#64)
        (IsaWitness.Forms.Impl.Forms.AddSubImm.cin true)).1 = _
    rw [awc_sub64]
    rfl
  · rfl
  · exact Eq.trans (by rfl) (view_step hj (r := 2) (by decide)).symm
  · intro u fl j' hj' eq
    obtain rfl : j' = j := by omega
    obtain ⟨c,hc,inv⟩ := head_inv ok hj
    have lo := ok.low
    have x2 : ((table e).gpr (2 + 4 * j' + 2))[2] = BitVec.ofNat 64 (c + 1) := by
      show (rowAt e (2 + 4 * j' + 2)).1[2] = _
      rw [pos2 hj]
      simp [body]
      exact inv.x2
    have z : u.regs.PSTATE.Z = Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry
        ((table e).gpr (2 + 4 * j' + 2))[2] (~~~ 1#64) 1#1).2 2 2 := fl.2.1
    rw [z, x2, IsaWitness.ModelIface.KitL1BitsM.awc64_snd, Lower.flagZ]
    by_cases last : j' + 1 = e.n
    · obtain rfl : c = 0 := by omega
      rw [ite_eq_left last]
      rfl
    · have nz : ArmFull.Functions.IsZero (BitVec.ofNat 64 (c + 1) + ~~~ 1#64 +
          (1#1).setWidth 64) = false := by
        change (BitVec.ofNat 64 (c + 1) + ~~~ 1#64 + (1#1).setWidth 64 == 0#64) = false
        exact beq_false_of_ne (by intro k; bv_omega)
      rw [nz, ite_eq_right last]
      rfl

end

/-- Where the latch lands: the loop head again, or the return. -/
theorem pc_after {j : Nat} (hj : j < e.n) :
    (table e).pc (2 + 4 * j + 3 + 1) =
      if j + 1 = e.n then e.entry + 24#64 else e.entry + 8#64 := by
  show pcAt e.entry e.g0[30] e.n (2 + 4 * j + 3 + 1) = _
  unfold pcAt sidx
  have a : 2 + 4 * j + 3 + 1 < 4 * e.n + 3 := by omega
  have b : ¬ 2 + 4 * j + 3 + 1 < 2 := by omega
  by_cases last : j + 1 = e.n
  · have d : ¬ 2 + 4 * j + 3 + 1 < 2 + 4 * e.n := by omega
    simp only [a, b, d, last, ↓reduceIte]
  · have d : 2 + 4 * j + 3 + 1 < 2 + 4 * e.n := by omega
    have m : (2 + 4 * j + 3 + 1 - 2) % 4 = 0 := by omega
    simp only [a, b, d, m, last, ↓reduceIte]

theorem dest3 {j : Nat} (hj : j < e.n) :
    Table.destination ((table e).pc (2 + 4 * j + 3)) (524285#19) = e.entry + 8#64 := by
  rw [pc_body hj (r := 3) (by decide)]
  unfold Table.destination
  rw [BitVec.add_assoc]
  exact congrArg _ (by decide +kernel)

theorem rows_start {k : Nat} (hk : k ≤ 1) : rowAt e k = (e.g0, e.V) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rowAt_succ, ih (by omega)]
    unfold step
    have a : ¬ k = 1 := by omega
    have c : ¬ (2 ≤ k ∧ k < 2 + 4 * e.n) := by omega
    simp only [a, c, ↓reduceIte]

theorem pcK {k : Nat} (hk : k < 2) (c : BitVec 64) (eq : BitVec.ofNat 64 (4 * initial k) = c) :
    (table e).pc k = e.entry + c := by
  show pcAt e.entry e.g0[30] e.n k = _
  unfold pcAt sidx
  have lt : k < 4 * e.n + 3 := by omega
  simp only [lt, hk, ↓reduceIte, eq]

theorem pc2 (pos : 0 < e.n) : (table e).pc 2 = e.entry + 8#64 :=
  pc_body (j := 0) pos (r := 0) (by decide)

theorem len_pre {k : Nat} (hk : k < 2) : k + 1 < (table e).len := by
  show _ < 4 * e.n + 3
  omega

theorem gpr_pre {k : Nat} (hk : k ≤ 1) : (table e).gpr k = e.g0 :=
  congrArg Prod.fst (rows_start hk)

theorem view_pre {k : Nat} (hk : k ≤ 1) : (table e).view k = e.V :=
  congrArg Prod.snd (rows_start hk)

theorem word_last : (table e).word (4 * e.n + 2) = 0xd65f03c0#32 := by
  show words (sidx e.n (4 * e.n + 2)) = _
  unfold sidx
  have a : ¬ 4 * e.n + 2 < 2 := by omega
  have c : ¬ 4 * e.n + 2 < 2 + 4 * e.n := by omega
  simp only [a, c, ↓reduceIte]
  rfl

theorem row_last : rowAt e (4 * e.n + 2 + 1) = rowAt e (4 * e.n + 2) := by
  rw [rowAt_succ]
  unfold step
  have a : ¬ 4 * e.n + 2 = 1 := by omega
  have c : ¬ (2 ≤ 4 * e.n + 2 ∧ 4 * e.n + 2 < 2 + 4 * e.n) := by omega
  simp only [a, c, ↓reduceIte]

section
variable (ok : Ok e s₀)
include ok

/-- `b.ne head`: taken unless this was the last byte. -/
theorem row3 {j : Nat} (hj : j < e.n) : (table e).Block s₀ (2 + 4 * j + 3) 1 := by
  have hw : (table e).word (2 + 4 * j + 3) = 0x54ffffa1#32 := word_body hj (r := 3) (by decide)
  walk_branch_at ok.valid, 0x54ffffa1, hw, len_body hj (r := 3) (by decide)
  · show (Table.destination _ (524285#19)).toNat < _
    rw [dest3 hj]
    have := ok.entryLow
    bv_omega
  · intro s h
    have f : Conds e (2 + 4 * j + 3) s := h.test
    have z := f j hj rfl
    show (if IsaWitness.Forms.Impl.Forms.Conditional.holds 1#4 s.regs.PSTATE = true then
      Table.destination _ (524285#19) else _) = _
    rw [dest3 hj, pc_after hj, pc_body hj (r := 3) (by decide)]
    by_cases last : j + 1 = e.n
    · rw [ite_eq_left last] at z
      rw [ite_eq_left last, Lower.neFall _ z]
      simp only [Bool.false_eq_true, ↓reduceIte]
      bv_omega
    · rw [ite_eq_right last] at z
      rw [ite_eq_right last, Lower.neTaken _ z]
      simp only [↓reduceIte]
  · exact (gpr_step hj (r := 3) (by decide)).symm
  · rfl
  · exact (view_step hj (r := 3) (by decide)).symm
  · exact fun t j' _ h => by omega

/-- One trip round the loop. -/
theorem trip {j : Nat} (hj : j < e.n) : (table e).Block s₀ (2 + 4 * j) 4 :=
  (((row0 ok hj).append (row1 ok hj)).append (row2 ok hj)).append (row3 ok hj)

/-- `cbz x2, ret`: the count is not zero. -/
theorem pre0 : (table e).Block s₀ 0 1 := by
  have hw : (table e).word 0 = 0xb40000c2#32 := rfl
  have lo := ok.entryLow
  have p0 := pcK (e := e) (k := 0) (by decide) 0#64 (by decide)
  have p1 := pcK (e := e) (k := 1) (by decide) 4#64 (by decide)
  walk_branch_at ok.valid, 0xb40000c2, hw, len_pre (by decide)
  · show (Table.destination _ (6#19)).toNat < _
    rw [p0, dest (e := e) 0#64 24#64 _ (by decide +kernel)]
    bv_omega
  · intro s h
    unfold Forms.Branch.Compare.operand Forms.Branch.Compare.gprValue
    rw [h.gpr]
    show (if ArmFull.Functions.IsZero (BitVec.setWidth 64 ((table e).gpr 0)[2]) = true
      then Table.destination _ (6#19) else _) = (table e).pc 1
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
  · exact fun t j' _ h => by omega

/-- `mov x3, x0`. -/
theorem pre1 : (table e).Block s₀ 1 1 := by
  have hw : (table e).word 1 = 0xaa0003e3#32 := rfl
  have p1 := pcK (e := e) (k := 1) (by decide) 4#64 (by decide)
  walk_reg_at ok.valid, 0xaa0003e3, hw, len_pre (by decide)
  · rw [p1, pc2 ok.pos]
    bv_omega
  · rw [Memmove.copyX]
    rfl
  · rfl
  · rfl
  · exact fun u _ j' _ h => by omega

/-- Everything before the return: `4n + 2` instructions. -/
theorem front : (table e).Block s₀ 0 (4 * e.n + 2) := by
  have head : (table e).Block s₀ 0 2 := (pre0 ok).append (pre1 ok)
  have all := Table.Block.loop (post := 0) head
    (fun j hj => by rw [Nat.mul_comm]; exact trip ok hj) (Table.Block.nil _ _ _)
  rwa [show 2 + e.n * 4 + 0 = 4 * e.n + 2 by omega] at all

/-- `memcpy` of `n > 0` bytes between disjoint ranges returns after `4n + 3` instructions;
every byte of `dst .. dst+n` reads as the source byte at entry, every low byte outside that
range reads as at entry, and `x0` is still `dst`. -/
theorem copied : ∃ t, (table e).Returned s₀ t ∧
    (∀ i < e.n, el0ReadByte? (seeReset t) (e.dst + BitVec.ofNat 64 i) =
      e.V (e.src + BitVec.ofNat 64 i)) ∧
    (∀ q, Untagged q → ¬ (q - e.dst).toNat < e.n → el0ReadByte? (seeReset t) q = e.V q) ∧
    t.regs.gpr[0] = e.dst := by
  have ck : ChecksFor (rebuildAvoid ++ fpLocs) (0xd65f03c0#32) :=
    ⟨by decide +kernel, by decide +kernel⟩
  have hw := word_last (e := e)
  have lo := ok.low
  have pos := ok.pos
  have inv : Inv e e.n 0 (rowAt e (4 * e.n + 2)) := by
    obtain ⟨c,hc,h⟩ := head_inv ok (j := e.n - 1) (by omega)
    obtain rfl : c = 0 := by omega
    have s := h.step (by omega) ok.low ok.srcLow ok.sep (ok.readable _ (by omega))
    rw [← head_succ (by omega)] at s
    rwa [show 2 + 4 * (e.n - 1 + 1) = 4 * e.n + 2 by omega,
      show e.n - 1 + 1 = e.n by omega] at s
  obtain ⟨t,ret,row⟩ := Table.returnLR ok.valid (i := 4 * e.n + 2) rfl ok.site (front ok) ok.start
    (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel)
    (by rw [hw]; decide +kernel) (by rw [hw]; exact ck.indirect rfl) inv.x30
    (by
      show e.g0[30] = pcAt e.entry e.g0[30] e.n (4 * e.n + 3)
      unfold pcAt
      simp only [Nat.lt_irrefl, ↓reduceIte])
    (congrArg Prod.fst row_last).symm rfl (congrArg Prod.snd row_last).symm
    (fun t j' _ h => by
      have k : 4 * e.n + 2 + 1 = 2 + 4 * j' + 3 := h
      omega)
  have last : rowAt e (table e).len = rowAt e (4 * e.n + 2) := row_last
  refine ⟨t,ret,?_,?_,?_⟩
  · intro i hi
    rw [row.view _ (by show _ < _; bv_omega)]
    show (rowAt e (table e).len).2 _ = _
    rw [last]
    exact inv.done i hi
  · intro q hq out
    rw [row.view q hq]
    show (rowAt e (table e).len).2 _ = _
    rw [last]
    exact inv.out q out
  · rw [row.gpr]
    show (rowAt e (table e).len).1[0] = _
    rw [last]
    exact inv.x0

end

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memcpy
end
