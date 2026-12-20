/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.Inv

/-! The trajectory view of the direct free is monotone in the entry view. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj
set_option autoImplicit false

private theorem wr_mono {W W' : BitVec 64 → Option (BitVec 8)} {a q : BitVec 64} {n : Nat}
    {f : Nat → BitVec 8} {b : BitVec 8} (h : W q = some b → W' q = some b) :
    Push.Ent.wr W a n f q = some b → Push.Ent.wr W' a n f q = some b := by
  unfold Push.Ent.wr
  split
  · exact id
  · exact h

/-- The entry data with another entry view. -/
def Ent.over (e : Ent) (V : BitVec 64 → Option (BitVec 8)) : Ent := { e with V := V }

theorem Ent.stepV_over (e : Ent) (V : BitVec 64 → Option (BitVec 8)) (k : Nat)
    (W : BitVec 64 → Option (BitVec 8)) : (e.over V).stepV k W = e.stepV k W := rfl

theorem Ent.stepV_mono (e : Ent) (k : Nat) {W W' : BitVec 64 → Option (BitVec 8)}
    (h : ∀ q b, W q = some b → W' q = some b) :
    ∀ q b, e.stepV k W q = some b → e.stepV k W' q = some b := by
  intro q b
  by_cases h24 : k = 24
  · subst h24; exact wr_mono (h q b)
  by_cases h25 : k = 25
  · subst h25; exact wr_mono (h q b)
  by_cases h27 : k = 27
  · subst h27; exact wr_mono (h q b)
  have same : ∀ U : BitVec 64 → Option (BitVec 8), e.stepV k U = U := by
    intro U
    unfold Ent.stepV
    split <;> first | rfl | contradiction
  rw [same, same]
  exact h q b

/-- A trajectory byte over a view is the same byte over any view extending it. -/
theorem Ent.viewAt_mono (e : Ent) {V V' : BitVec 64 → Option (BitVec 8)}
    (h : ∀ q b, V q = some b → V' q = some b) :
    ∀ k q b, (e.over V).viewAt k q = some b → (e.over V').viewAt k q = some b := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih =>
    intro q b
    rw [Ent.viewAt, Ent.viewAt, Ent.stepV_over, Ent.stepV_over]
    exact e.stepV_mono k ih q b

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj
end
