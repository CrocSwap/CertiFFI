/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Pte
import CertiFFI.Card.Rules.Release.Export.CT0Frame
import CertiFFI.Card.Rules.Release.Export.SveV1Closed

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
variable {bt : ProgramWitness.Boot}
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open ProgramWitness
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

variable {c : Cfg} {v : BitVec 64} {w x : Bool}

theorem lowConfig (hv : untag v < 2^31) :
    ∃ c, cfgAt (stateOf bt) v = some c ∧ Low c ∧ c.tbid = false := by
  obtain ⟨c,hc,h⟩ := half (bt := bt) v
  have lo : upperHalf v = false := by
    change v.toNat.testBit 55 = false
    unfold untag at hv
    simp [Nat.testBit_eq_decide_div_mod_eq]; omega
  rcases h with ⟨_,l⟩|⟨h,_⟩
  · refine ⟨c,hc,l,?_⟩
    have hr : (stateOf bt).regs = (initial bt ∅).regs := by
      have h : ∀ m, (initial bt m).regs = (initial bt ∅).regs := fun _ => rfl
      exact h (memoryOf bt)
    rw [IsaWitness.Release.TwoRun.cfgAt_sameRegs hr,cfgAt_sameVARange _ v 0#64 lo] at hc
    have no : (cfgAt (initial bt ∅) 0#64).any (fun d => !d.tbid) = true := by cases bt <;> decide +kernel
    rw [hc] at no
    simpa using no
  · rw [lo] at h; contradiction

theorem unchanged (d : BitVec 64) (h : d.toNat.testBit 10 = true) (a : Nat) (b : Bool) :
    leafUpdate a d b false = none := by
  have mask : (1#64 <<< 10 : BitVec 64).toNat = 2 ^ 10 := by decide
  have same : d ||| (1#64 <<< 10) = d := by
    apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq
    intro i
    rw [BitVec.toNat_or, Nat.testBit_or, mask, Nat.testBit_two_pow]
    by_cases hi : i = 10
    · subst i; simp [h]
    · simp [Ne.symm hi]
  cases b <;> simp [leafUpdate]
  exact same

def allowed (a : Access) (w x : Bool) : Bool :=
  if a.fetch then x else !(a.write && !w)

def good (c : Cfg) (v : BitVec 64) (a : Access) : Alt :=
  ⟨.ok (physAt v) (c.attrs a (pte v).toNat) ((pte v).toNat.testBit 11)
    ((pte v).toNat.testBit 50),none⟩

theorem translations (hc : Low c) (tb : c.tbid = false) (hv : untag v < 2^31)
    (pc : pageClass (vpn v * 4096) = some (w,x)) (a : Access) :
    let r := translate c (memOf (stateOf bt)) a v
    r.leaf = some (3,atWord (2048 + vpn v),pte v,{}) ∧ r.residuals = [] ∧
    r.alts = if allowed a w x then [good c v a] else [⟨.fault .permission 3,none⟩] := by
  have f := facts hc hv pc
  have lo : upperHalf v = false := by
    change v.toNat.testBit 55 = false
    unfold untag at hv
    simp [Nat.testBit_eq_decide_div_mod_eq]; omega
  have ok : c.vaOutOfRange a v = false := by
    unfold untag at hv
    simp [Cfg.vaOutOfRange,Cfg.addrTop,tb,hc.tbi,hc.ia,lo,field,Nat.shiftRight_eq_div_pow]
    omega
  have dev : (c.attrs a (pte v).toNat).device = false := by
    simp [Cfg.attrs,f.idx,hc.mair,Attrs.device]
  have e := reach (bt := bt) hc hv pc
  unfold walk at e
  generalize h : c.walkFrom (memOf (stateOf bt)) v 4 c.startLevel c.tableBase0 {} = z at e
  obtain ⟨rs,z⟩ := z
  change z = _ at e
  subst z
  dsimp only
  unfold translate
  simp only [hc.epd,hc.e0pd,ok,Bool.or_self,Bool.false_eq_true,↓reduceIte,h,dev,
    perms hc hv pc,target hc hv pc,Cfg.dbmWritable,f.dbm,f.af,unchanged _ f.af,
    Bool.and_false,Bool.false_and,Bool.not_true,Bool.or_false,Bool.false_or]
  cases a with
  | mk fetch read write aligned =>
    cases fetch <;> cases write <;> cases w <;> cases x <;>
      simp [allowed,good,unchanged _ f.af]

end CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
end
