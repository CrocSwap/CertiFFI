/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Descent

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
variable {bt : ProgramWitness.Boot}
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Arch.L3A.Chain (startLevel0)
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {c : Cfg} {v : BitVec 64}

def walk (bt : ProgramWitness.Boot) (c : Cfg) (v : BitVec 64) :=
  (c.walkFrom (memOf (stateOf bt)) v 4 c.startLevel c.tableBase0 {}).2

theorem route (hc : Low c) (hv : untag v < 2^48) :
    (untag v < 2^31 ∧ walk bt c v =
      (c.walkFrom (memOf (stateOf bt)) v 1 3 (baseAt (4 + untag v / 2^21)) {}).2) ∨
    (2^31 ≤ untag v ∧ ∃ l, walk bt c v = .error (.translation,l)) := by
  unfold walk
  rw [startLevel0 hc.g4 hc.ia,hc.base]
  change (untag v < 2^31 ∧ (c.walkFrom (memOf (stateOf bt)) v 4 0 (baseAt 0) {}).2 = _) ∨
    (2^31 ≤ untag v ∧ ∃ l, (c.walkFrom (memOf (stateOf bt)) v 4 0 (baseAt 0) {}).2 = _)
  unfold untag at *
  have a := indexAt hc v 0 0 (by decide)
  by_cases h0 : v.toNat % 2^56 < 2^39
  · have eq0 : c.descAddr 0 (baseAt 0) v = atWord 0 := by rw [a]; congr 1; omega
    rw [walkStep hc 3 (q := 1) (by decide) (by decide) (by decide) eq0 rfl]
    let j := 512 + v.toNat / 2^30 % 512
    have eq1 : c.descAddr 1 (baseAt 1) v = atWord j := indexAt hc v 1 1 (by decide)
    by_cases h1 : v.toNat % 2^56 < 2^31
    · left; refine ⟨h1,?_⟩
      have ptr : (slot j).toNat = root + (2 + v.toNat % 2^56 / 2^30)*4096 + 3 := by
        unfold j
        rw [slot,ite_eq_right (by omega),ite_eq_left (by omega),BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold root; omega)]
        omega
      rw [walkStep hc 2 (by decide) (by unfold j; omega) (by omega) eq1 ptr]
      let k := 1024 + v.toNat % 2^56 / 2^21
      have eq2 : c.descAddr 2 (baseAt (2 + v.toNat % 2^56 / 2^30)) v = atWord k := by
        rw [indexAt hc v _ 2 (by decide)]
        congr 1; unfold k; omega
      refine walkStep hc 1 (by decide) (by unfold k; omega) (by omega) eq2 ?_
      unfold k
      rw [slot,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
        BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold root; omega)]
      omega
    · right; refine ⟨by omega,1,invalid hc 2 (by unfold j; omega) eq1 ?_⟩
      unfold j
      rw [slot,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega)]
      rfl
  · right; refine ⟨by omega,0,invalid hc 3 (by omega) a ?_⟩
    rw [slot,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega)]
    rfl

theorem lastWord (hc : Low c) (hv : untag v < 2^31) :
    c.descAddr 3 (baseAt (4 + untag v / 2^21)) v = atWord (2048 + untag v / 4096) := by
  rw [indexAt hc _ _ _ (by decide)]
  congr 1; unfold untag at *; omega

end CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
end
