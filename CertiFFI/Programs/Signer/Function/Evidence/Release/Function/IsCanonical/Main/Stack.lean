/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Main.Trace
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Tail.Trace
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HM4
public import CertiFFI.Card.Rules.Release.Export.SvebAbiView

/-! Recover the saved register slots at the return epilogue. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Main
open IsaWitness.Release IsaWitness.Release.Export
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std.UserView.Abi IsaWitness.Release.Export
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Ent (wr le)
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push (le_app_lo le_app_hi)
set_option autoImplicit false

private theorem hit (V : VA → Option (BitVec 8)) (p : VA) (n : Nat) (f : Nat → BitVec 8)
    (i : Nat) (hi : i < n) (hn : n ≤ 16) :
    wr V p n f (addr p i) = some (f i) := by
  have he : (addr p i - p).toNat = i := by
    unfold addr
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [wr, he, hi, ↓reduceIte]

private theorem miss (V : VA → Option (BitVec 8)) (p : VA) (n : Nat) (f : Nat → BitVec 8)
    (a b i : Nat) (hi : i < 16) (ha : a ≤ 64) (hb : b ≤ 64) (hn : n ≤ 16)
    (h : b + i < a ∨ a + n ≤ b + i) :
    wr V (addr p a) n f (addr (addr p b) i) = V (addr (addr p b) i) := by
  apply CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Ent.wr_out (by omega)
  rintro ⟨j, hj, he⟩
  unfold addr at he
  rw [BitVec.add_assoc, BitVec.add_assoc] at he
  have cancel (a b : VA) (h : p + a = p + b) : a = b := by bv_omega
  have he' := congrArg BitVec.toNat (cancel _ _ he)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at he'
  omega


private theorem slots (e : Ent) (x : VA) :
    e.viewAt 23 x =
    let p := e.sp - 64#64
    let a := wr e.V (addr p 0) 16 (le (e.g0[30] ++ e.g0[29]))
    let b := wr a (addr p 16) 8 (le e.g0[23])
    let c := wr b (addr p 32) 16 (le (e.g0[21] ++ e.g0[22]))
    wr c (addr p 48) 16 (le (e.g0[19] ++ e.g0[20])) x := by
  dsimp only
  rw [show addr (e.sp - 64#64) 0 = e.sp - 64#64 from BitVec.add_zero _,
    show addr (e.sp - 64#64) 16 = e.sp - 48#64 by unfold addr; bv_omega,
    show addr (e.sp - 64#64) 32 = e.sp - 32#64 by unfold addr; bv_omega,
    show addr (e.sp - 64#64) 48 = e.sp - 16#64 by unfold addr; bv_omega]
  rfl

private theorem read0 (e : Ent) (i : Nat) (hi : i < 16) :
    e.viewAt 23 (addr (addr (e.sp - 64#64) 0) i) = some (le (e.g0[30] ++ e.g0[29]) i) := by
  rw [slots]
  rw [miss _ _ 16 _ 48 0 i (by omega) (by decide) (by decide) (by decide) (by omega)]
  rw [miss _ _ 16 _ 32 0 i (by omega) (by decide) (by decide) (by decide) (by omega)]
  rw [miss _ _ 8 _ 16 0 i (by omega) (by decide) (by decide) (by decide) (by omega)]
  exact hit _ _ _ _ _ hi (by decide)

private theorem read16 (e : Ent) (i : Nat) (hi : i < 8) :
    e.viewAt 23 (addr (addr (e.sp - 64#64) 16) i) = some (le e.g0[23] i) := by
  rw [slots]
  rw [miss _ _ 16 _ 48 16 i (by omega) (by decide) (by decide) (by decide) (by omega)]
  rw [miss _ _ 16 _ 32 16 i (by omega) (by decide) (by decide) (by decide) (by omega)]
  exact hit _ _ _ _ _ hi (by decide)

private theorem read32 (e : Ent) (i : Nat) (hi : i < 16) :
    e.viewAt 23 (addr (addr (e.sp - 64#64) 32) i) = some (le (e.g0[21] ++ e.g0[22]) i) := by
  rw [slots]
  rw [miss _ _ 16 _ 48 32 i (by omega) (by decide) (by decide) (by decide) (by omega)]
  exact hit _ _ _ _ _ hi (by decide)

private theorem read48 (e : Ent) (i : Nat) (hi : i < 16) :
    e.viewAt 23 (addr (addr (e.sp - 64#64) 48) i) = some (le (e.g0[19] ++ e.g0[20]) i) := by
  rw [slots]
  exact hit _ _ _ _ _ hi (by decide)


/-- The only byte frame required across all three callees is the saved frame. -/
theorem tailOk (e : Ent) (hok : e.Ok) (g : Vector VA 31) (V : VA → Option (BitVec 8))
    (lr : e.g0[30].toNat < 2 ^ 55)
    (hv : ∀ i < 64, V (addr (e.sp - 64#64) i) = e.viewAt 23 (addr (e.sp - 64#64) i)) :
    (Tail.Ent.mk g e.g0 (e.sp - 64#64) V e.b).Ok := by
  have := hok.spLo
  have := hok.spAl
  refine ⟨?_, ?_, lr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hok.hb, hok.hl⟩
  · simp only; bv_omega
  · simp only; bv_omega
  · intro i hi
    change i < 8 at hi
    change V (addr (e.sp - 64#64) i) = _
    rw [hv _ (by omega)]
    have hr := read0 e i (by omega)
    rw [le_app_lo _ _ i hi] at hr
    unfold addr at hr ⊢
    simp only [BitVec.add_assoc, BitVec.zero_add] at hr ⊢
    exact hr
  · intro i hi
    change i < 8 at hi
    change V (addr (addr (e.sp - 64#64) 8) i) = _
    rw [show addr (addr (e.sp - 64#64) 8) i = addr (e.sp - 64#64) (8 + i)
      by unfold addr; rw [BitVec.add_assoc, BitVec.ofNat_add]]
    rw [hv _ (by omega)]
    have hr := read0 e (8 + i) (by omega)
    rw [le_app_hi _ _ i hi] at hr
    unfold addr at hr ⊢
    simp only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.zero_add] at hr ⊢
    exact hr
  · intro i hi
    change i < 8 at hi
    change V (addr (addr (e.sp - 64#64) 16) i) = _
    rw [show addr (addr (e.sp - 64#64) 16) i = addr (e.sp - 64#64) (16 + i)
      by unfold addr; rw [BitVec.add_assoc, BitVec.ofNat_add]]
    rw [hv _ (by omega)]
    have hr := read16 e i (by omega)
    unfold addr at hr ⊢
    simp only [BitVec.ofNat_add, BitVec.add_assoc] at hr ⊢
    exact hr
  · intro i hi
    change i < 8 at hi
    change V (addr (addr (e.sp - 64#64) 32) i) = _
    rw [show addr (addr (e.sp - 64#64) 32) i = addr (e.sp - 64#64) (32 + i)
      by unfold addr; rw [BitVec.add_assoc, BitVec.ofNat_add]]
    rw [hv _ (by omega)]
    have hr := read32 e i (by omega)
    rw [le_app_lo _ _ i hi] at hr
    unfold addr at hr ⊢
    simp only [BitVec.ofNat_add, BitVec.add_assoc] at hr ⊢
    exact hr
  · intro i hi
    change i < 8 at hi
    change V (addr (addr (e.sp - 64#64) 40) i) = _
    rw [show addr (addr (e.sp - 64#64) 40) i = addr (e.sp - 64#64) (40 + i)
      by unfold addr; rw [BitVec.add_assoc, BitVec.ofNat_add]]
    rw [hv _ (by omega)]
    have hr := read32 e (8 + i) (by omega)
    rw [le_app_hi _ _ i hi] at hr
    unfold addr at hr ⊢
    simp only [BitVec.ofNat_add, BitVec.add_assoc] at hr ⊢
    rw [← BitVec.add_assoc (BitVec.ofNat 64 32)] at hr
    exact hr
  · intro i hi
    change i < 8 at hi
    change V (addr (addr (e.sp - 64#64) 48) i) = _
    rw [show addr (addr (e.sp - 64#64) 48) i = addr (e.sp - 64#64) (48 + i)
      by unfold addr; rw [BitVec.add_assoc, BitVec.ofNat_add]]
    rw [hv _ (by omega)]
    have hr := read48 e i (by omega)
    rw [le_app_lo _ _ i hi] at hr
    unfold addr at hr ⊢
    simp only [BitVec.ofNat_add, BitVec.add_assoc] at hr ⊢
    exact hr
  · intro i hi
    change i < 8 at hi
    change V (addr (addr (e.sp - 64#64) 56) i) = _
    rw [show addr (addr (e.sp - 64#64) 56) i = addr (e.sp - 64#64) (56 + i)
      by unfold addr; rw [BitVec.add_assoc, BitVec.ofNat_add]]
    rw [hv _ (by omega)]
    have hr := read48 e (8 + i) (by omega)
    rw [le_app_hi _ _ i hi] at hr
    unfold addr at hr ⊢
    simp only [BitVec.ofNat_add, BitVec.add_assoc] at hr ⊢
    rw [← BitVec.add_assoc (BitVec.ofNat 64 48)] at hr
    exact hr

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Main
