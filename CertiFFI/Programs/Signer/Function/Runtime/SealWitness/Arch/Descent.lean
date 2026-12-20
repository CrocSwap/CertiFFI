/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Backed

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
variable {bt : ProgramWitness.Boot}
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Arch.L3A.Chain (startLevel0 or_page)
set_option autoImplicit false
set_option maxHeartbeats 2000000

def untag (v : BitVec 64) := v.toNat % 2^56
def baseAt (p : Nat) := root + p*4096
def atWord (j : Nat) := root + 8*j

variable {c : Cfg}

theorem within (hc : Low c) {a : Nat} (ha : a < 2^36) : c.oaOutOfRange a = false := by
  have lt : a < 2^c.oaBits := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hc.oa.1)
  simp [Cfg.oaOutOfRange,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt lt]

theorem indexAt (hc : Low c) (v : BitVec 64) (p l : Nat) (hl : l ≤ 3) :
    c.descAddr l (baseAt p) v =
    atWord (p*512 + v.toNat / 2^((3-l)*9+12) % 512) := by
  have bits : (if l = c.startLevel then c.iaBits - 1 else
      (3-l)*9+12+9-1) = (3-l)*9+12+8 := by
    rw [startLevel0 hc.g4 hc.ia,hc.ia]
    split <;> omega
  unfold Cfg.descAddr
  simp only [hc.g4,show stride .TGx_4KB = 9 by rfl,show granuleBits .TGx_4KB = 12 by rfl,
    beq_iff_eq,bits,field,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
    show (3-l)*9+12+8+1-((3-l)*9+12) = 9 by omega]
  rw [or_page (by unfold baseAt root; omega) (by omega)]
  unfold atWord baseAt; omega

theorem walkStep (hc : Low c) {v : BitVec 64} {p l j q : Nat} (fuel : Nat)
    (hl : l < 3) (hj : j < 1028*512) (hq : q < 1028)
    (addr : c.descAddr l (baseAt p) v = atWord j)
    (ptr : (slot j).toNat = root + q*4096 + 3) :
    (c.walkFrom (memOf (stateOf bt)) v (fuel+1) l (baseAt p) {}).2 =
    (c.walkFrom (memOf (stateOf bt)) v fuel (l+1) (baseAt q) {}).2 := by
  have skip : (if c.hpd then ({} : TablePerms) else ({} : TablePerms).add (root+q*4096+3)) = {} := by
    have e : ({} : TablePerms).add (root+q*4096+3) = {} := by
      simp [TablePerms.add,field,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq,root]
      all_goals omega
    simp [e]
  have t0 : (root+q*4096+3).testBit 0 = true := by
    simp [Nat.testBit_eq_decide_div_mod_eq,root]; omega
  have rd : readDesc (memOf (stateOf bt)) c.ee (atWord j) = slot j := by
    rw [hc.ee]; exact tableWord j (by omega)
  have oa := within hc (a := atWord j) (by unfold atWord root; omega)
  obtain ⟨t1,nt⟩ := next hc hq
  rw [Cfg.walkFrom]
  simp only [addr,oa,rd,ptr,t0,t1,show (l != 3) = true by simp; omega,
    Bool.not_true,Bool.and_self, Bool.false_eq_true,↓reduceIte,nt,skip]
  rfl

theorem invalid (hc : Low c) {v : BitVec 64} {p l j : Nat} (fuel : Nat)
    (hj : j < 1028*512) (addr : c.descAddr l (baseAt p) v = atWord j)
    (zero : slot j = 0) :
    (c.walkFrom (memOf (stateOf bt)) v (fuel+1) l (baseAt p) {}).2 = .error (.translation,l) := by
  have rd : readDesc (memOf (stateOf bt)) c.ee (atWord j) = slot j := by
    rw [hc.ee]; exact tableWord j (by omega)
  have oa := within hc (a := atWord j) (by unfold atWord root; omega)
  rw [Cfg.walkFrom]
  simp [addr,oa,rd,zero]

end CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
end
