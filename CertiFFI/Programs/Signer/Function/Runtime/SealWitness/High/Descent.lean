/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.High.Backed

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
open ArchWitness
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Arch.L3A.Chain (startLevel0 or_page)
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {c : Cfg}

theorem walkStep (hc : Low c) {v : BitVec 64} {p l j q : Nat} (fuel : Nat)
    (hl : l < 3) (hj : j < 1032*512) (hq : q < 1032)
    (addr : c.descAddr l (baseAt p) v = atWord j)
    (ptr : (slot j).toNat = root + q*4096 + 3) :
    (c.walkFrom (memOf stateH) v (fuel+1) l (baseAt p) {}).2 =
    (c.walkFrom (memOf stateH) v fuel (l+1) (baseAt q) {}).2 := by
  have skip : (if c.hpd then ({} : TablePerms) else ({} : TablePerms).add (root+q*4096+3)) = {} := by
    have e : ({} : TablePerms).add (root+q*4096+3) = {} := by
      simp [TablePerms.add,field,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq,root]
      all_goals omega
    simp [e]
  have t0 : (root+q*4096+3).testBit 0 = true := by
    simp [Nat.testBit_eq_decide_div_mod_eq,root]; omega
  have rd : readDesc (memOf stateH) c.ee (atWord j) = slot j := by
    rw [hc.ee]; exact tableWord j (by omega)
  have oa := within hc (a := atWord j) (by unfold atWord root; omega)
  obtain ⟨t1,nt⟩ := next hc hq
  rw [Cfg.walkFrom]
  simp only [addr,oa,rd,ptr,t0,t1,show (l != 3) = true by simp; omega,
    Bool.not_true,Bool.and_self, Bool.false_eq_true,↓reduceIte,nt,skip]
  rfl

theorem invalid (hc : Low c) {v : BitVec 64} {p l j : Nat} (fuel : Nat)
    (hj : j < 1032*512) (addr : c.descAddr l (baseAt p) v = atWord j)
    (zero : slot j = 0) :
    (c.walkFrom (memOf stateH) v (fuel+1) l (baseAt p) {}).2 = .error (.translation,l) := by
  have rd : readDesc (memOf stateH) c.ee (atWord j) = slot j := by
    rw [hc.ee]; exact tableWord j (by omega)
  have oa := within hc (a := atWord j) (by unfold atWord root; omega)
  rw [Cfg.walkFrom]
  simp [addr,oa,rd,zero]

end CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
end
