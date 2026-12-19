/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.TraceMem
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Site
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
/-!
# `Release.TwoRun.CalleeSummary.Push.View`: what the push trace's loads read (D2309 C1)

The object header `[a, a + 24)` (`m_rc`, size, capacity) is untouched through step 15, and the
saved `X19` / `X29`, `X30` stay in the frame until steps 16 and 17 reload them. From these and
`Inv.view`, the value each load site binds (`ldVal`, `rdv`).
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
set_option autoImplicit false

namespace Ent
variable (e : Ent)

/-- **The object header is untouched through step 15.** -/
theorem viewAt_hdr (h : e.Ok) (k i : Nat) (hk : k ≤ 15) (hi : i < 24) :
    e.viewAt k (e.a + BitVec.ofNat 64 i) = e.V (e.a + BitVec.ofNat 64 i) := by
  obtain ⟨-, room, -, ⟨sp1, sp2⟩, -, aL, dS, -, -, -, -, -⟩ := h
  have hx : (e.a + BitVec.ofNat 64 i).toNat = e.a.toNat + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hxl : (e.a + BitVec.ofNat 64 i).toNat < 2 ^ 55 := by rw [hx]; omega
  have spm32 : (e.sp - 32#64).toNat = e.sp.toNat - 32 := by
    rw [BitVec.toNat_sub]; simp; omega
  have spm16 : (e.sp - 16#64).toNat = e.sp.toNat - 16 := by
    rw [BitVec.toNat_sub]; simp; omega
  induction k with
  | zero => rfl
  | succ k ih =>
    show e.stepV k (e.viewAt k) _ = _
    unfold stepV
    split
    · rw [wr_miss hxl (by rw [spm32]; omega) (by rw [hx, spm32]; omega)]; exact ih (by omega)
    · rw [wr_miss hxl (by rw [spm16]; omega) (by rw [hx, spm16]; omega)]; exact ih (by omega)
    · have hn : e.n.toNat < 2 ^ 55 := by omega
      have an : (e.a + e.n + 24#64).toNat = e.a.toNat + e.n.toNat + 24 := by
        rw [BitVec.toNat_add, BitVec.toNat_add]; simp; omega
      rw [wr_miss hxl (by rw [an]; omega) (by rw [hx, an]; omega)]; exact ih (by omega)
    · omega
    · exact ih (by omega)

end Ent

/-- `X0` through the trajectory up to the `ret`. -/
theorem gAt_0 (e : Ent) (k : Nat) (hk : k ≤ 19) : (e.gAt k)[0] = e.a := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
    k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨
    k = 19) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
  · simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds]; try simp

/-- The base `X0` at a site state is the object. -/
theorem base0 {e : Ent} {s0 s : State} {k : Nat} (hI : Inv e s0 k s) (hk : k ≤ 19) :
    KitLdpPost.baseVal 0#5 (seeReset s).regs = e.a := by
  rw [Step.baseVal_rd64 (by decide)]
  show (seeReset s).regs.gpr[0] = _
  rw [show (seeReset s).regs.gpr = s.regs.gpr from rfl, hI.gpr]
  exact gAt_0 e k hk

/-- **Header reads at a site** (through step 15). -/
theorem Inv.rdHdr {e : Ent} {s0 s : State} {k : Nat} (hok : e.Ok) (hI : Inv e s0 k s)
    (hk : k ≤ 15) (i : Nat) (hi : i < 24) :
    el0ReadByte? (seeReset s) (e.a + BitVec.ofNat 64 i) = e.V (e.a + BitVec.ofNat 64 i) := by
  rw [hI.view _ (KitMem.Untagged.of_lt ?_), e.viewAt_hdr hok k i hk hi]
  have := hok.aLo
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **Step 8's load**: `ldr w8, [x0]` reads `m_rc`. -/
theorem ldVal8 {e : Ent} {s0 s : State} (hok : e.Ok) (hI : Inv e s0 8 s) :
    ldVal 4 0#5 0#64 (seeReset s) = e.rc.setWidth 64 := by
  unfold ldVal
  rw [base0 hI (by decide), BitVec.add_zero]
  congr 1
  apply rdv_eq
  intro j hj
  rw [hI.rdHdr hok (by decide) j (by omega)]
  exact hok.vRc j hj

/-- **Step 11's load**: `ldr x8, [x0, #8]` reads the size. -/
theorem ldVal11 {e : Ent} {s0 s : State} (hok : e.Ok) (hI : Inv e s0 11 s) :
    ldVal 8 0#5 8#64 (seeReset s) = e.n := by
  unfold ldVal
  rw [base0 hI (by decide), BitVec.setWidth_eq]
  apply rdv_eq
  intro j hj
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (8 + j) by
    apply BitVec.eq_of_toNat_eq; simp <;> omega]
  rw [hI.rdHdr hok (by decide) (8 + j) (by omega), ← show (8#64 : BitVec 64) + BitVec.ofNat 64 j =
    BitVec.ofNat 64 (8 + j) by apply BitVec.eq_of_toNat_eq; simp <;> omega, ← BitVec.add_assoc]
  exact hok.vN j hj

/-- The `SP` base at a site in the frame (steps 1 to 17) is `sp - 32`. -/
theorem base31 {e : Ent} {s0 s : State} {k : Nat} (hI : Inv e s0 k s) (hk1 : 1 ≤ k)
    (hk2 : k ≤ 17) : KitLdpPost.baseVal 31#5 (seeReset s).regs = e.sp - 32#64 := by
  unfold KitLdpPost.baseVal
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]
  show s.regs.SP_EL0 = _
  rw [hI.sp]
  unfold Ent.spAt
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hk1, hk2⟩)]

namespace Ent
variable (e : Ent)

/-- **The saved `X19` stays in the frame** from step 2 on. -/
theorem viewAt_x19 (h : e.Ok) (k j : Nat) (hk : 2 ≤ k) (hj : j < 8) :
    e.viewAt k (e.sp - 16#64 + BitVec.ofNat 64 j) = some (le e.g0[19] j) := by
  obtain ⟨-, room, -, ⟨sp1, sp2⟩, -, aL, dS, -, -, -, -, -⟩ := h
  have spm16 : (e.sp - 16#64).toNat = e.sp.toNat - 16 := by
    rw [BitVec.toNat_sub]; simp; omega
  have hx : (e.sp - 16#64 + BitVec.ofNat 64 j).toNat = e.sp.toNat - 16 + j := by
    rw [BitVec.toNat_add, spm16]; simp; omega
  have hxl : (e.sp - 16#64 + BitVec.ofNat 64 j).toNat < 2 ^ 55 := by rw [hx]; omega
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : k = 1 := by omega
      show wr _ (e.sp - 16#64) 8 (le e.g0[19]) _ = _
      unfold wr
      have : (e.sp - 16#64 + BitVec.ofNat 64 j - (e.sp - 16#64)).toNat = j := by
        rw [BitVec.toNat_sub, hx, spm16]; omega
      rw [this, ite_eq_left_of_eq_true _ _ (eq_true hj)]
    replace ih := ih hk2
    show e.stepV k (e.viewAt k) _ = _
    unfold stepV
    split
    · omega
    · omega
    · have hn : e.n.toNat < 2 ^ 55 := by omega
      have an : (e.a + e.n + 24#64).toNat = e.a.toNat + e.n.toNat + 24 := by
        rw [BitVec.toNat_add, BitVec.toNat_add]; simp; omega
      rw [wr_miss hxl (by rw [an]; omega) (by rw [hx, an]; omega)]; exact ih
    · have a8 : (e.a + 8#64).toNat = e.a.toNat + 8 := by
        rw [BitVec.toNat_add]; simp; omega
      rw [wr_miss hxl (by rw [a8]; omega) (by rw [hx, a8]; omega)]; exact ih
    · exact ih

/-- **The saved `X29`, `X30` stay in the frame** from step 1 on. -/
theorem viewAt_fp (h : e.Ok) (k j : Nat) (hk : 1 ≤ k) (hj : j < 16) :
    e.viewAt k (e.sp - 32#64 + BitVec.ofNat 64 j) = some (le (e.g0[30] ++ e.g0[29]) j) := by
  obtain ⟨-, room, -, ⟨sp1, sp2⟩, -, aL, dS, -, -, -, -, -⟩ := h
  have spm16 : (e.sp - 16#64).toNat = e.sp.toNat - 16 := by
    rw [BitVec.toNat_sub]; simp; omega
  have spm32 : (e.sp - 32#64).toNat = e.sp.toNat - 32 := by
    rw [BitVec.toNat_sub]; simp; omega
  have hx : (e.sp - 32#64 + BitVec.ofNat 64 j).toNat = e.sp.toNat - 32 + j := by
    rw [BitVec.toNat_add, spm32]; simp; omega
  have hxl : (e.sp - 32#64 + BitVec.ofNat 64 j).toNat < 2 ^ 55 := by rw [hx]; omega
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 1 with hk2 | hk2
    · obtain rfl : k = 0 := by omega
      show wr _ (e.sp - 32#64) 16 (le (e.g0[30] ++ e.g0[29])) _ = _
      unfold wr
      have : (e.sp - 32#64 + BitVec.ofNat 64 j - (e.sp - 32#64)).toNat = j := by
        rw [BitVec.toNat_sub, hx, spm32]; omega
      rw [this, ite_eq_left_of_eq_true _ _ (eq_true hj)]
    replace ih := ih hk2
    show e.stepV k (e.viewAt k) _ = _
    unfold stepV
    split
    · omega
    · rw [wr_miss hxl (by rw [spm16]; omega) (by rw [hx, spm16]; omega)]; exact ih
    · have hn : e.n.toNat < 2 ^ 55 := by omega
      have an : (e.a + e.n + 24#64).toNat = e.a.toNat + e.n.toNat + 24 := by
        rw [BitVec.toNat_add, BitVec.toNat_add]; simp; omega
      rw [wr_miss hxl (by rw [an]; omega) (by rw [hx, an]; omega)]; exact ih
    · have a8 : (e.a + 8#64).toNat = e.a.toNat + 8 := by
        rw [BitVec.toNat_add]; simp; omega
      rw [wr_miss hxl (by rw [a8]; omega) (by rw [hx, a8]; omega)]; exact ih
    · exact ih

end Ent

/-- **Step 16's load**: `ldr x19, [sp, #16]` reads the saved `X19`. -/
theorem ldVal16 {e : Ent} {s0 s : State} (hok : e.Ok) (hI : Inv e s0 16 s) :
    ldVal 8 31#5 16#64 (seeReset s) = e.g0[19] := by
  unfold ldVal
  rw [base31 hI (by decide) (by decide), BitVec.setWidth_eq,
    show e.sp - 32#64 + 16#64 = e.sp - 16#64 by bv_omega]
  apply rdv_eq
  intro j hj
  have := hok.spLo
  rw [hI.view _ (KitMem.Untagged.of_lt ?_), e.viewAt_x19 hok 16 j (by decide) hj]
  rw [BitVec.toNat_add, BitVec.toNat_sub]
  simp
  omega

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
