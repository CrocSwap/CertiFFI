/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Start

/-! The page table walk of the start state over a memory whose last-level words may differ, and the
walk to a page whose last-level word is zero: the same table reads, then a translation fault. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageFault
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Arch.L3A.Chain (startLevel0)
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

variable {c : Cfg} {v : BitVec 64} {M : PhysMem}

/-- The words of the first three levels are those of the start state. -/
def Upper (M : PhysMem) : Prop := ∀ j < 2048, readDesc M false (atWord j) = slot j

theorem stepW (hc : Low c) (T : Upper M) {p l j q : Nat} (fuel : Nat)
    (hl : l < 3) (hj : j < 2048) (hq : q < 1028)
    (addr : c.descAddr l (baseAt p) v = atWord j)
    (ptr : (ArchWitness.slot j).toNat = root + q*4096 + 3) :
    c.walkFrom M v (fuel+1) l (baseAt p) {} =
      (atWord j :: (c.walkFrom M v fuel (l+1) (baseAt q) {}).1,
        (c.walkFrom M v fuel (l+1) (baseAt q) {}).2) := by
  have skip : (if c.hpd then ({} : TablePerms) else ({} : TablePerms).add (root+q*4096+3)) = {} := by
    have e : ({} : TablePerms).add (root+q*4096+3) = {} := by
      simp [TablePerms.add,field,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq,root]
      all_goals omega
    simp [e]
  have t0 : (root+q*4096+3).testBit 0 = true := by
    simp [Nat.testBit_eq_decide_div_mod_eq,root]; omega
  have rd : readDesc M c.ee (atWord j) = slot j := by rw [hc.ee]; exact T j hj
  have oa := within hc (a := atWord j) (by unfold atWord root; omega)
  obtain ⟨t1,nt⟩ := next hc hq
  rw [Cfg.walkFrom]
  simp only [addr,oa,rd,ptr,t0,t1,show (l != 3) = true by simp; omega,
    Bool.not_true,Bool.and_self, Bool.false_eq_true,↓reduceIte,nt,skip]
  rfl

theorem invalidW (hc : Low c) (T : Upper M) {p l j : Nat} (fuel : Nat)
    (hj : j < 2048) (addr : c.descAddr l (baseAt p) v = atWord j) (zero : ArchWitness.slot j = 0) :
    c.walkFrom M v (fuel+1) l (baseAt p) {} = ([atWord j], .error (.translation,l)) := by
  have rd : readDesc M c.ee (atWord j) = slot j := by rw [hc.ee]; exact T j hj
  have oa := within hc (a := atWord j) (by unfold atWord root; omega)
  rw [Cfg.walkFrom]
  simp [addr,oa,rd,zero]

/-- The table words a walk to a low address reads. -/
def path (v : BitVec 64) : List Nat :=
  [atWord 0, atWord (512 + v.toNat / 2^30 % 512), atWord (1024 + untag v / 2^21),
    atWord (2048 + vpn v)]

theorem lastW (hc : Low c) (hv : untag v < 2^31) :
    (c.walkFrom M v 1 3 (baseAt (4 + untag v / 2^21)) {}).1 = [atWord (2048 + vpn v)] ∧
    (readDesc M false (atWord (2048 + vpn v)) = 0 →
      (c.walkFrom M v 1 3 (baseAt (4 + untag v / 2^21)) {}).2 = .error (.translation,3)) := by
  have hk : vpn v < 0x80000 := by unfold vpn; omega
  have oa := within hc (a := atWord (2048 + vpn v)) (by unfold atWord root; omega)
  have addr : c.descAddr 3 (baseAt (4 + untag v / 2^21)) v = atWord (2048 + vpn v) := lastWord hc hv
  constructor
  · rw [Cfg.walkFrom]
    simp only [addr,oa,Bool.false_eq_true,↓reduceIte,bne_self_eq_false,Bool.and_false]
    congr 1
    repeat' split
    all_goals rfl
  · intro z
    rw [Cfg.walkFrom]
    simp [addr,oa,hc.ee,z]

theorem routeW (hc : Low c) (T : Upper M) (hv : untag v < 2^48) :
    (untag v < 2^31 ∧ c.walkFrom M v 4 c.startLevel c.tableBase0 {} =
      (path v, (c.walkFrom M v 1 3 (baseAt (4 + untag v / 2^21)) {}).2)) ∨
    (2^31 ≤ untag v ∧ ∃ rs l, c.walkFrom M v 4 c.startLevel c.tableBase0 {} =
      (rs, .error (.translation,l)) ∧ ∀ d ∈ rs, ∃ j < 2048, d = atWord j) := by
  rw [startLevel0 hc.g4 hc.ia,hc.base]
  change (_ ∧ c.walkFrom M v 4 0 (baseAt 0) {} = _) ∨
    (_ ∧ ∃ rs l, c.walkFrom M v 4 0 (baseAt 0) {} = _ ∧ _)
  have a := indexAt hc v 0 0 (by decide)
  by_cases h0 : untag v < 2^39
  · have eq0 : c.descAddr 0 (baseAt 0) v = atWord 0 := by
      rw [a]; congr 1; unfold untag at *; omega
    rw [stepW hc T 3 (q := 1) (by decide) (by decide) (by decide) eq0 rfl]
    have eq1 : c.descAddr 1 (baseAt 1) v = atWord (512 + v.toNat / 2^30 % 512) :=
      indexAt hc v 1 1 (by decide)
    by_cases h1 : untag v < 2^31
    · left; refine ⟨h1,?_⟩
      have ptr : (ArchWitness.slot (512 + v.toNat / 2^30 % 512)).toNat = root + (2 + untag v / 2^30)*4096 + 3 := by
        unfold untag at *
        rw [ArchWitness.slot,ite_eq_right (by omega),ite_eq_left (by omega),BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold root; omega)]
        omega
      rw [stepW hc T 2 (by decide) (by omega) (by omega) eq1 ptr]
      have eq2 : c.descAddr 2 (baseAt (2 + untag v / 2^30)) v = atWord (1024 + untag v / 2^21) := by
        rw [indexAt hc v _ 2 (by decide)]
        congr 1; unfold untag at *; omega
      rw [stepW hc T 1 (q := 4 + untag v / 2^21) (by decide) (by omega) (by omega) eq2 ?_,
        (lastW (M := M) hc h1).1]
      · rfl
      rw [ArchWitness.slot,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
        BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold root; omega)]
      omega
    · right
      refine ⟨by omega,[atWord 0, atWord (512 + v.toNat / 2^30 % 512)],1,?_,?_⟩
      · rw [invalidW hc T 2 (by omega) eq1 ?_]
        rw [ArchWitness.slot,ite_eq_right (by omega),ite_eq_right (by unfold untag at *; omega),
          ite_eq_right (by omega),ite_eq_right (by omega)]
        rfl
      · intro d hd
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
        rcases hd with rfl | rfl
        · exact ⟨0,by decide,rfl⟩
        · exact ⟨_,by omega,rfl⟩
  · right
    refine ⟨by omega,_,0,invalidW hc T 3 (by omega) a ?_,?_⟩
    · rw [ArchWitness.slot,ite_eq_right (by unfold untag at *; omega),ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_right (by omega)]
      rfl
    · intro d hd
      rw [List.mem_singleton] at hd
      exact ⟨_,by omega,hd⟩

theorem open_ (hc : Low c) (tb : c.tbid = false) (hv : untag v < 2^31) (a : Access) :
    (c.epd || c.vaOutOfRange a v || c.e0pd) = false := by
  have lo : upperHalf v = false := by
    change v.toNat.testBit 55 = false
    unfold untag at hv
    simp [Nat.testBit_eq_decide_div_mod_eq]; omega
  have ok : c.vaOutOfRange a v = false := by
    unfold untag at hv
    simp [Cfg.vaOutOfRange,Cfg.addrTop,tb,hc.tbi,hc.ia,lo,field,Nat.shiftRight_eq_div_pow]
    omega
  simp [hc.epd,hc.e0pd,ok]

/-- A translation of a low address reads the same four words over every such memory. -/
theorem readsW (hc : Low c) (tb : c.tbid = false) (T : Upper M) (hv : untag v < 2^31) (a : Access) :
    (translate c M a v).reads = path v := by
  rcases routeW (M := M) hc T (v := v) (by omega) with ⟨_,h⟩ | ⟨h,_⟩
  · unfold translate
    rw [ite_eq_right (by rw [open_ hc tb hv a]; decide),h]
    dsimp only
    split <;> rfl
  · omega

/-- With a zero last-level word it is a translation fault that asks for no table update. -/
theorem goneW (hc : Low c) (tb : c.tbid = false) (T : Upper M) (hv : untag v < 2^31)
    (z : readDesc M false (atWord (2048 + vpn v)) = 0) (a : Access) :
    translate c M a v = ⟨path v, none, [⟨.fault .translation 3, none⟩], []⟩ := by
  rcases routeW (M := M) hc T (v := v) (by omega) with ⟨_,h⟩ | ⟨h,_⟩
  · unfold translate
    rw [ite_eq_right (by rw [open_ hc tb hv a]; decide),h,(lastW (M := M) hc hv).2 z]
  · omega

/-- Every table word a translation reads belongs to the first three levels, or is the last-level
word of the address. -/
theorem wordsW (hc : Low c) (T : Upper M) (a : Access) :
    upperHalf v = false → ∀ d ∈ (translate c M a v).reads,
      (∃ j < 2048, d = atWord j) ∨ (untag v < 2^31 ∧ d = atWord (2048 + vpn v)) := by
  intro lo d hd
  by_cases stop : (c.epd || c.vaOutOfRange a v || c.e0pd) = true
  · rw [IsaWitness.Std.Translate.translate_noleaf _ _ _ _ stop] at hd
    cases hd
  have lt : untag v < 2^48 := by
    unfold untag
    cases t : c.tbid && a.fetch <;>
      simp [Cfg.vaOutOfRange,Cfg.addrTop,t,hc.tbi,hc.ia,hc.epd,hc.e0pd,lo,field,
        Nat.shiftRight_eq_div_pow] at stop <;> omega
  unfold translate at hd
  rw [ite_eq_right stop] at hd
  rcases routeW (M := M) hc T lt with ⟨low,h⟩ | ⟨_,rs,l,h,all⟩
  · rw [h] at hd
    have hd' : d ∈ path v := by
      revert hd; dsimp only; split <;> exact id
    simp only [path,List.mem_cons,List.not_mem_nil,or_false] at hd'
    rcases hd' with rfl | rfl | rfl | rfl
    · exact .inl ⟨0,by decide,rfl⟩
    · exact .inl ⟨_,by omega,rfl⟩
    · exact .inl ⟨_,by omega,rfl⟩
    · exact .inr ⟨low,rfl⟩
  · rw [h] at hd
    exact .inl (all d hd)

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageFault
end
