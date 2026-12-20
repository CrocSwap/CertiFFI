/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Route

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
variable {bt : ProgramWitness.Boot}
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Arch.L3A.Chain (or_page)
open ProgramWitness
set_option autoImplicit false
set_option maxHeartbeats 3000000

def vpn (v : BitVec 64) := untag v / 4096
def pte (v : BitVec 64) := BitVec.ofNat 64 (leaf (vpn v * 4096))
def physAt (v : BitVec 64) := 0x400000000 + untag v

structure PteFacts (c : Cfg) (v : BitVec 64) (d : Nat) (w x : Bool) : Prop where
  valid : d.testBit 0 = true
  typ : d.testBit 1 = true
  idx : field d 4 2 = 0
  ap : field d 7 6 = if w then 1 else 3
  af : d.testBit 10 = true
  dbm : d.testBit 51 = false
  cont : d.testBit 52 = false
  uxn : d.testBit 54 = !x
  page : c.leafBase 3 d = 0x400000000 + vpn v * 4096

variable {c : Cfg} {v : BitVec 64} {w x : Bool}

theorem facts (hc : Low c) (hv : untag v < 2^31)
    (pc : pageClass (vpn v * 4096) = some (w,x)) :
    PteFacts c v (pte v).toNat w x := by
  have hk : vpn v < 0x80000 := by unfold vpn; omega
  unfold pte leaf
  rw [pc]
  cases w <;> cases x <;> constructor <;>
    simp [Cfg.leafBase,hc.g4,granuleBits,isG64,field,Nat.shiftRight_eq_div_pow,
        Nat.shiftLeft_eq,Nat.testBit_eq_decide_div_mod_eq] <;> omega

theorem perms (hc : Low c) (hv : untag v < 2^31)
    (pc : pageClass (vpn v * 4096) = some (w,x)) :
    c.el0Perms {} (pte v).toNat = ⟨true,w,x⟩ := by
  have f := facts hc hv pc
  have wx : ¬ (w = true ∧ x = true) := by
    rintro ⟨rfl,rfl⟩
    unfold pageClass at pc
    split at pc
    · contradiction
    split at pc
    · contradiction
    split at pc
    · contradiction
    split at pc <;> contradiction
  cases w <;> cases x <;> first | exact False.elim (wx ⟨rfl,rfl⟩) |
    simp [Cfg.el0Perms,Cfg.dbmWritable,f.dbm,f.ap,f.uxn]

theorem target (hc : Low c) (hv : untag v < 2^31)
    (pc : pageClass (vpn v * 4096) = some (w,x)) :
    c.outputAddr 3 (c.leafBase 3 (pte v).toNat) (pte v).toNat v = physAt v := by
  have f := facts hc hv pc
  simp [Cfg.outputAddr,f.page,Cfg.contiguous,hc.g4,granuleBits,isG4,isG16,isG64,f.cont,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  rw [or_page (by omega) (by omega)]
  unfold vpn physAt untag; omega

theorem reach (hc : Low c) (hv : untag v < 2^31)
    (pc : pageClass (vpn v * 4096) = some (w,x)) :
    walk bt c v = .ok (3,atWord (2048 + vpn v),pte v,{}) := by
  have f := facts hc hv pc
  have hk : vpn v < 0x80000 := by unfold vpn; omega
  have rd : readDesc (memOf (stateOf bt)) c.ee (atWord (2048 + vpn v)) = pte v := by
    rw [hc.ee,atWord,tableWord _ (by omega),slot,ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
    rfl
  have oa := within hc (a := atWord (2048 + vpn v)) (by unfold atWord root; omega)
  have out := within hc (a := physAt v) (by unfold physAt; omega)
  have addr : c.descAddr 3 (baseAt (4 + untag v / 2^21)) v = atWord (2048 + vpn v) :=
    lastWord hc hv
  rcases route (bt := bt) hc (v := v) (by omega) with ⟨_,h⟩|⟨h,_⟩
  · rw [h,Cfg.walkFrom]
    simp [addr,oa,rd,f.valid,f.typ,f.af,target hc hv pc,out,Cfg.contiguous,f.cont]
  · omega

end CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
end
