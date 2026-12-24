/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.High.Descent

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
open ArchWitness
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Arch.L3A.Chain (startLevel0)
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {c : Cfg} {v : BitVec 64}

def walk (c : Cfg) (v : BitVec 64) :=
  (c.walkFrom (memOf stateH) v 4 c.startLevel c.tableBase0 {}).2

theorem route (hc : Low c) (hv : untag v < 2^48) :
    (Inside(untag v) ∧ walk c v =
      (c.walkFrom (memOf stateH) v 1 3 (baseAt (5 + Δ(untag v) / 2^21)) {}).2) ∨
    (¬Inside(untag v) ∧ ∃ l, walk c v = .error (.translation,l)) := by
  unfold walk
  rw [startLevel0 hc.g4 hc.ia,hc.base]
  change (_ ∧ (c.walkFrom (memOf stateH) v 4 0 (baseAt 0) {}).2 = _) ∨
    (_ ∧ ∃ l, (c.walkFrom (memOf stateH) v 4 0 (baseAt 0) {}).2 = _)
  unfold untag at *
  have a := indexAt hc v 0 0 (by decide)
  by_cases h0 : v.toNat % 2^56 / 2^39 = 451
  · have eq0 : c.descAddr 0 (baseAt 0) v = atWord 451 := by rw [a]; congr 1; omega
    rw [walkStep hc 3 (q := 1) (by decide) (by decide) (by decide) eq0 rfl]
    let j := 512 + v.toNat / 2^30 % 512
    have eq1 : c.descAddr 1 (baseAt 1) v = atWord j := indexAt hc v 1 1 (by decide)
    by_cases h1 : 616 ≤ j ∧ j < 619
    · have ptr : (slot j).toNat = root + (j-616+2)*4096 + 3 := by
        unfold slot root; rw [BitVec.toNat_ofNat]; (repeat' split) <;> omega
      rw [walkStep hc 2 (by decide) (by omega) (by omega) eq1 ptr]
      let k := (j-616+2)*512 + v.toNat / 2^21 % 512
      have eq2 : c.descAddr 2 (baseAt (j-616+2)) v = atWord k := indexAt hc v _ 2 (by decide)
      by_cases h2 : W ≤ v.toNat % 2^56 ∧ v.toNat % 2^56 < W + 2^31
      · left; refine ⟨.inl h2,?_⟩
        have pl := placeOf (.inl h2)
        refine walkStep hc 1 (by decide) (by omega) (by omega) eq2 ?_
        have e : (slot k).toNat = root + (k-1177+5)*4096 + 3 := by
          have hk : 1177 ≤ k ∧ k < 2201 := by omega
          unfold slot root; rw [BitVec.toNat_ofNat]; (repeat' split) <;> omega
        rw [e]; omega
      · right; exact ⟨by omega,2,invalid hc 1 (by omega) eq2 (slotZero (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))⟩
    · right; exact ⟨by omega,1,invalid hc 2 (by omega) eq1 (slotZero (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))⟩
  by_cases g0 : v.toNat % 2^56 / 2^39 = 511
  · have eq0 : c.descAddr 0 (baseAt 0) v = atWord 511 := by rw [a]; congr 1; omega
    rw [walkStep hc 3 (q := 1030) (by decide) (by decide) (by decide) eq0 rfl]
    let j := 1030*512 + v.toNat / 2^30 % 512
    have eq1 : c.descAddr 1 (baseAt 1030) v = atWord j := indexAt hc v 1030 1 (by decide)
    by_cases h1 : j = 1030*512 + 511
    · have ptr : (slot j).toNat = root + 1031*4096 + 3 := by rw [h1]; rfl
      rw [walkStep hc 2 (q := 1031) (by decide) (by omega) (by decide) eq1 ptr]
      let k := 1031*512 + v.toNat / 2^21 % 512
      have eq2 : c.descAddr 2 (baseAt 1031) v = atWord k := indexAt hc v 1031 2 (by decide)
      by_cases h2 : k = 1031*512 + 91
      · left
        have ins : Inside(v.toNat % 2^56) := by omega
        have pl := placeOf ins
        refine ⟨ins,?_⟩
        refine walkStep hc 1 (by decide) (by omega) (by omega) eq2 ?_
        have e : (slot k).toNat = root + 1029*4096 + 3 := by rw [h2]; rfl
        rw [e]; omega
      · right; exact ⟨by omega,2,invalid hc 1 (by omega) eq2 (slotZero (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))⟩
    · right; exact ⟨by omega,1,invalid hc 2 (by omega) eq1 (slotZero (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))⟩
  · right; exact ⟨by omega,0,invalid hc 3 (by omega) a (slotZero (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))⟩

theorem lastWord (hc : Low c) (hv : Inside(untag v)) :
    c.descAddr 3 (baseAt (5 + Δ(untag v) / 2^21)) v = atWord (2560 + Δ(untag v) / 4096) := by
  rw [indexAt hc _ _ _ (by decide)]
  have pl := placeOf hv
  congr 1; unfold untag at *; omega

end CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
end
