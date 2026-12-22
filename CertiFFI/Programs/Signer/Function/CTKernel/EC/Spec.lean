/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Region
public import CertiFFI.Math.WeierstrassJac
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Spec
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.Secp256k1Table

/-!
# Phase 2 EC Functional Specification (`ct_ec.c`)

Shared memory layout predicates (`GeMemAt`, `GejMemAt`, reusing `Word64At`, `FeMemAt`,
`FeCanonical`, and `Limbs4` directly from `FE.Spec` and `CertiFFI.Math.Limbs4`),
disjoint-memory framing lemmas, AAPCS64 callee-saved register preservation, and
cmov / table-select specifications for `ct_ec.c`.
-/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC

open IsaWitness.Std IsaWitness.Std.Translate
open CertiFFI.Card.Walk.Region
open CertiFFI.Math.Limbs4
open CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Programs.Signer.Function.CTKernel.EC.Secp256k1Table

set_option autoImplicit false

/-! ## Curve-Point Memory Layout Predicates (reusing `FE.Spec` `Word64At` / `FeMemAt`) -/

theorem secpP_eq_feP : secpP = feP := by decide

/-- Affine point `ge_t` (`{ fe_t x; fe_t y; uint64_t inf; }`, 72 bytes) stored at `ptr`. -/
structure GeVal where
  x : Limbs4
  y : Limbs4
  inf : BitVec 64
  deriving DecidableEq

/-- Canonical affine point (`x, y < secpP`). -/
def GeCanonical (p : GeVal) : Prop := FeCanonical p.x ∧ FeCanonical p.y

/-- `ge_t` stored at `[ptr, ptr + 72)`. -/
def GeMemAt (s : State) (ptr : BitVec 64) (p : GeVal) : Prop :=
  FeMemAt s ptr p.x ∧
  FeMemAt s (ptr + 32#64) p.y ∧
  Word64At s (ptr + 64#64) p.inf

/-- Jacobian point `gej_t` (`{ fe_t x; fe_t y; fe_t z; }`, 96 bytes) stored at `ptr`. -/
structure GejVal where
  x : Limbs4
  y : Limbs4
  z : Limbs4
  deriving DecidableEq

/-- Canonical Jacobian point (`x, y, z < secpP`). -/
def GejCanonical (p : GejVal) : Prop := FeCanonical p.x ∧ FeCanonical p.y ∧ FeCanonical p.z

/-- `gej_t` stored at `[ptr, ptr + 96)`. -/
def GejMemAt (s : State) (ptr : BitVec 64) (p : GejVal) : Prop :=
  FeMemAt s ptr p.x ∧
  FeMemAt s (ptr + 32#64) p.y ∧
  FeMemAt s (ptr + 64#64) p.z

/-! ## Framing & Disjointness Helpers -/

/-- EL0 memory agreement between states `s` and `t` on all addresses satisfying `P`. -/
def MemAgreeOn (P : BitVec 64 → Prop) (s t : State) : Prop :=
  ∀ va, P va → el0ReadByte? t va = el0ReadByte? s va

theorem MemAgreeOn.refl (P : BitVec 64 → Prop) (s : State) : MemAgreeOn P s s :=
  fun _ _ => rfl

theorem MemAgreeOn.trans {P : BitVec 64 → Prop} {s u t : State}
    (h1 : MemAgreeOn P s u) (h2 : MemAgreeOn P u t) : MemAgreeOn P s t :=
  fun va h => (h2 va h).trans (h1 va h)

theorem MemAgreeOn.mono {P Q : BitVec 64 → Prop} {s t : State}
    (hPQ : ∀ va, Q va → P va) (h : MemAgreeOn P s t) : MemAgreeOn Q s t :=
  fun va hq => h va (hPQ va hq)

/-- Byte range `[base, base + len)` (no wrap). -/
def InRange (base : BitVec 64) (len : Nat) (va : BitVec 64) : Prop :=
  ∃ j : Nat, j < len ∧ va = base + BitVec.ofNat 64 j

/-- Callee stack scratch region `[sp - depth, sp)` below `SP_EL0` at call entry. -/
def InStackScratch (sp : BitVec 64) (depth : Nat) (va : BitVec 64) : Prop :=
  InRange (sp - BitVec.ofNat 64 depth) depth va

theorem inStackScratch_mono {sp : BitVec 64} {d1 d2 : Nat} (hle : d1 ≤ d2) {q : BitVec 64}
    (h : InStackScratch sp d1 q) : InStackScratch sp d2 q := by
  obtain ⟨j, hj, rfl⟩ := h
  refine ⟨d2 - d1 + j, by omega, ?_⟩
  have h1 : BitVec.ofNat 64 d2 = BitVec.ofNat 64 (d2 - d1) + BitVec.ofNat 64 d1 := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hle]
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, h1]
  generalize BitVec.ofNat 64 (d2 - d1) = x; generalize BitVec.ofNat 64 d1 = y; bv_omega

theorem word64At_frame {s t : State} {va v : BitVec 64} {P : BitVec 64 → Prop}
    (hw : Word64At s va v) (hag : MemAgreeOn P s t)
    (hin : ∀ j : Nat, j < 8 → P (va + BitVec.ofNat 64 j)) : Word64At t va v :=
  hw.mono (fun j hj => hag _ (hin j hj))

theorem feMemAt_frame {s t : State} {ptr : BitVec 64} {a : Limbs4} {P : BitVec 64 → Prop}
    (hf : FeMemAt s ptr a) (hag : MemAgreeOn P s t)
    (h0 : ∀ j < 8, P (ptr + BitVec.ofNat 64 j))
    (h1 : ∀ j < 8, P (ptr + 8#64 + BitVec.ofNat 64 j))
    (h2 : ∀ j < 8, P (ptr + 16#64 + BitVec.ofNat 64 j))
    (h3 : ∀ j < 8, P (ptr + 24#64 + BitVec.ofNat 64 j)) : FeMemAt t ptr a :=
  ⟨word64At_frame hf.1 hag h0, word64At_frame hf.2.1 hag h1,
   word64At_frame hf.2.2.1 hag h2, word64At_frame hf.2.2.2 hag h3⟩

/-! ## AAPCS64 Callee-Saved Register & Stack Preservation -/

/-- Read general-purpose register `i < 31` from state `s`. -/
def gprAt (s : State) (i : Nat) : BitVec 64 :=
  s.regs.gpr.getD i 0#64

/-- AAPCS64 callee-saved GPRs (`x19..x29`), link register (`x30`), and `SP_EL0` preserved. -/
def CalleeSavedEq (s t : State) : Prop :=
  (∀ i : Nat, 19 ≤ i → i ≤ 30 → gprAt t i = gprAt s i) ∧
  t.regs.SP_EL0 = s.regs.SP_EL0

theorem CalleeSavedEq.refl (s : State) : CalleeSavedEq s s :=
  ⟨fun _ _ _ => rfl, rfl⟩

theorem CalleeSavedEq.trans {s u t : State}
    (h1 : CalleeSavedEq s u) (h2 : CalleeSavedEq u t) : CalleeSavedEq s t :=
  ⟨fun i hlo hhi => (h2.1 i hlo hhi).trans (h1.1 i hlo hhi), h2.2.trans h1.2⟩

/-! ## Conditional Move Semantics (pure functional specs for `ct_ge_cmov` / `ct_gej_cmov`) -/

/-- Pure limb-level conditional move matching `ct_fe_cmov`: selects `a` if `flag &&& 1 = 1`, else `r`. -/
def feCmovVal (r a : Limbs4) (flag : BitVec 64) : Limbs4 :=
  if (flag &&& 1#64) == 1#64 then a else r

/-- Pure affine conditional move matching `ct_ge_cmov`. -/
def geCmovVal (r a : GeVal) (flag : BitVec 64) : GeVal :=
  if (flag &&& 1#64) == 1#64 then a else r

/-- Pure Jacobian conditional move matching `ct_gej_cmov`. -/
def gejCmovVal (r a : GejVal) (flag : BitVec 64) : GejVal :=
  if (flag &&& 1#64) == 1#64 then a else r

/-- Pure bit-level identity for `ct_ge_cmov`'s `inf` update:
    `(r.inf &&& ~~~mask) ||| (a.inf &&& mask)` where `mask = 0 - (flag &&& 1)`. -/
theorem cmov_word64_eq (r a flag : BitVec 64) :
    let mask : BitVec 64 := 0#64 - (flag &&& 1#64)
    ((r &&& ~~~mask) ||| (a &&& mask)) = (if (flag &&& 1#64) == 1#64 then a else r) := by
  have hall : ∀ x : BitVec 64, x &&& (0#64 - 1#64) = x := fun x => BitVec.and_allOnes
  have hnot0 : ∀ x : BitVec 64, x &&& ~~~(0#64 : BitVec 64) = x := fun x => BitVec.and_allOnes
  by_cases h : (flag &&& 1#64) = 1#64
  · dsimp only; rw [h]; simp only [beq_self_eq_true, ↓reduceIte]
    have hnot1 : ~~~(0#64 - 1#64 : BitVec 64) = 0#64 := rfl
    rw [hnot1, BitVec.and_zero, BitVec.zero_or, hall]
  · have h0 : (flag &&& 1#64) = 0#64 := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        cases hf : flag[0]
        · simp [hf]
        · exfalso; apply h; apply BitVec.eq_of_getElem_eq; intro j hj
          by_cases hj0 : j = 0
          · subst hj0; simp [hf]
          · simp [hj0]
      · simp [hi0]
    dsimp only; rw [h0]
    have hne : ((0#64 : BitVec 64) == 1#64) = false := rfl
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, BitVec.and_zero, BitVec.or_zero, hnot0]

/-- Source-level XOR-mask variant matching `ct_ec.c:16` (`r ^ ((r ^ a) & mask)`). -/
theorem cmov_word64_xor_eq (r a flag : BitVec 64) :
    let mask : BitVec 64 := 0#64 - (flag &&& 1#64)
    (r ^^^ ((r ^^^ a) &&& mask)) = (if (flag &&& 1#64) == 1#64 then a else r) := by
  rw [← cmov_word64_eq]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
  cases r[i] <;> cases a[i] <;> cases (0#64 - (flag &&& 1#64))[i] <;> rfl

/-- `ct_fe_cmov` callee contract shape (full call `entry -> retPC`), parameterized by
stack scratch depth `stackDepth` and total-correctness memory/stack precondition `Pre`. -/
def FeCmovCalleeContract (E : Env) (feCmovPC : BitVec 64)
    (stackDepth : Nat) (Pre : BitVec 64 → BitVec 64 → State → Prop) : Prop :=
  ∀ (s0 : State) (retPC rPtr aPtr flag : BitVec 64) (r a : Limbs4) (P : BitVec 64 → Prop),
    (∀ va, P va → va.toNat < 2 ^ 55) →
    (∀ va, P va → ¬ InRange rPtr 32 va) →
    (∀ va, P va → ¬ InStackScratch s0.regs.SP_EL0 stackDepth va) →
    Contract E feCmovPC retPC
      (fun s =>
        s = s0 ∧
        Pre rPtr aPtr s ∧
        gprAt s 0 = rPtr ∧ gprAt s 1 = aPtr ∧ gprAt s 2 = flag ∧
        gprAt s 30 = retPC ∧
        FeMemAt s rPtr r ∧ FeMemAt s aPtr a)
      (fun t =>
        FeMemAt t rPtr (feCmovVal r a flag) ∧
        CalleeSavedEq s0 t ∧
        MemAgreeOn P s0 t)

/-! ## Component-Wise CMOV Composition (`ct_gej_cmov`, `ct_ge_cmov`) -/

theorem gejMemAt_cmov {s : State} {rPtr flag : BitVec 64} {r a : GejVal}
    (hx : FeMemAt s rPtr (feCmovVal r.x a.x flag))
    (hy : FeMemAt s (rPtr + 32#64) (feCmovVal r.y a.y flag))
    (hz : FeMemAt s (rPtr + 64#64) (feCmovVal r.z a.z flag)) :
    GejMemAt s rPtr (gejCmovVal r a flag) := by
  unfold gejCmovVal feCmovVal at *
  by_cases h : ((flag &&& 1#64) == 1#64) = true
  · simp only [h] at hx hy hz ⊢
    exact ⟨hx, hy, hz⟩
  · simp only [h] at hx hy hz ⊢
    exact ⟨hx, hy, hz⟩

theorem geMemAt_cmov {s : State} {rPtr flag : BitVec 64} {r a : GeVal}
    (hx : FeMemAt s rPtr (feCmovVal r.x a.x flag))
    (hy : FeMemAt s (rPtr + 32#64) (feCmovVal r.y a.y flag))
    (hinf : Word64At s (rPtr + 64#64)
      ((r.inf &&& ~~~(0#64 - (flag &&& 1#64))) ||| (a.inf &&& (0#64 - (flag &&& 1#64))))) :
    GeMemAt s rPtr (geCmovVal r a flag) := by
  rw [cmov_word64_eq] at hinf
  unfold geCmovVal feCmovVal at *
  by_cases h : ((flag &&& 1#64) == 1#64) = true
  · simp only [h] at hx hy hinf ⊢
    exact ⟨hx, hy, hinf⟩
  · simp only [h] at hx hy hinf ⊢
    exact ⟨hx, hy, hinf⟩

/-! ## Constant-Time Linear Table Scan Soundness (`ct_table_select`) -/

/-- Exact bit-level equality test `ct_eq_u64(a, b) = (~(x | -x)) >> 63` where `x = a ^ b`. -/
def ctEqU64 (a b : BitVec 64) : BitVec 64 :=
  let x := a ^^^ b
  (~~~(x ||| (0#64 - x))) >>> 63

theorem ctEqU64_eq (a b : BitVec 64) :
    ctEqU64 a b = if a == b then 1#64 else 0#64 := by
  unfold ctEqU64
  by_cases h : a = b
  · subst h
    simp only [BitVec.xor_self, BitVec.sub_zero, BitVec.or_self, beq_self_eq_true, ↓reduceIte]
    rfl
  · have hne : (a == b) = false := beq_false_of_ne h
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hx : a ^^^ b ≠ 0#64 := fun hz => h (BitVec.xor_eq_zero_iff.mp hz)
    -- For any nonzero 64-bit x, the MSB of (x ||| (0 - x)) is 1, so (~(x ||| -x)) >>> 63 = 0.
    have hmsb : ((a ^^^ b) ||| (0#64 - (a ^^^ b)))[63] = true := by
      have hpos : 0 < (a ^^^ b).toNat := by
        have hnz : (a ^^^ b).toNat ≠ 0 := fun h0 => hx (BitVec.eq_of_toNat_eq h0)
        omega
      have hlt : (a ^^^ b).toNat < 2 ^ 64 := (a ^^^ b).isLt
      cases h63 : (a ^^^ b)[63]
      · simp only [BitVec.getElem_or, h63, Bool.false_or]
        -- Since 0 < x.toNat < 2^63 (as x[63] = false), (2^64 - x.toNat) >= 2^63, so (-x)[63] = true.
        have hlt63 : (a ^^^ b).toNat < 2 ^ 63 := by
          have hb := BitVec.getElem_eq_testBit_toNat (a ^^^ b) 63 (by omega)
          rw [h63, Nat.testBit_eq_decide_div_mod_eq] at hb
          have hne1 : (a ^^^ b).toNat / 2 ^ 63 % 2 ≠ 1 := by
            intro h1
            rw [h1] at hb
            exact Bool.noConfusion hb
          omega
        have hsub : (0#64 - (a ^^^ b)).toNat = 2 ^ 64 - (a ^^^ b).toNat := by
          rw [BitVec.toNat_sub]
          have h0 : (0#64).toNat = 0 := rfl
          rw [h0]
          omega
        have hge : 2 ^ 63 ≤ (0#64 - (a ^^^ b)).toNat := by omega
        have hb2 := BitVec.getElem_eq_testBit_toNat (0#64 - (a ^^^ b)) 63 (by omega)
        have hq : (0#64 - (a ^^^ b)).toNat / 2 ^ 63 = 1 := by
          have := (0#64 - (a ^^^ b)).isLt
          omega
        rw [hb2, Nat.testBit_eq_decide_div_mod_eq, hq]
        rfl
      · simp [h63]
    generalize hy : ((a ^^^ b) ||| (0#64 - (a ^^^ b))) = y at hmsb ⊢
    apply BitVec.eq_of_getElem_eq
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      simp [hmsb]
    · simp only [BitVec.getElem_ushiftRight, BitVec.getElem_zero]
      have hge64 : ¬ (63 + i < 64) := by omega
      simp [hge64]

/-- Pure functional model of `ct_table_select`'s 15-step linear scan over `tbl : Nat → GeVal`. -/
def tableSelectLoop (tbl : Nat → GeVal) (idx : BitVec 64) : Nat → GeVal
  | 0 => tbl 0
  | n + 1 => geCmovVal (tableSelectLoop tbl idx n) (tbl (n + 1)) (ctEqU64 idx (BitVec.ofNat 64 (n + 1)))

theorem tableSelectLoop_sound (tbl : Nat → GeVal) (idx : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) :
    tableSelectLoop tbl idx n = if idx.toNat ≤ n then tbl idx.toNat else tbl 0 := by
  induction n with
  | zero =>
    simp only [tableSelectLoop]
    by_cases h0 : idx.toNat = 0
    · simp [h0]
    · have : ¬ idx.toNat ≤ 0 := by omega
      simp [this]
  | succ k ih =>
    simp only [tableSelectLoop]
    rw [ih (by omega), ctEqU64_eq]
    by_cases heq : idx = BitVec.ofNat 64 (k + 1)
    · have hval : idx.toNat = k + 1 := by
        rw [heq, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
      have hbeq : (idx == BitVec.ofNat 64 (k + 1)) = true := by simp [heq]
      simp [geCmovVal, hbeq, hval]
    · have hval : idx.toNat ≠ k + 1 := by
        intro h1; apply heq; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact h1
      have hbeq : (idx == BitVec.ofNat 64 (k + 1)) = false := beq_false_of_ne heq
      have hiff : (idx.toNat ≤ k + 1) ↔ (idx.toNat ≤ k) := by omega
      simp [geCmovVal, hbeq, hiff]

/-- Exact soundness of `ct_table_select`: for any `idx < 16`, the 16-entry linear scan returns `tbl idx`. -/
theorem tableSelect_sound (tbl : Nat → GeVal) (idx : BitVec 64) (hidx : idx.toNat < 16) :
    tableSelectLoop tbl idx 15 = tbl idx.toNat := by
  rw [tableSelectLoop_sound tbl idx 15 (by omega)]
  have hle : idx.toNat ≤ 15 := by omega
  simp [hle]

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
