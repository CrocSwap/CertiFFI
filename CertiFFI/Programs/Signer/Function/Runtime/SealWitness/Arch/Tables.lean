/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Config

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
variable {bt : ProgramWitness.Boot}
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Arch.L3A.Tree
open ProgramWitness
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def level (n : Nat) := if n = 0 then 0 else if n = 1 then 1 else if n < 4 then 2 else 3
def tab (n : Nat) := (level n, root + n*4096)
def tabs := (List.range 1028).map tab
def leaves := ((List.range 0x80000).filter fun n => (pageClass (n*4096)).isSome).map
  (fun n => 0x400000000 + n*4096)

theorem mem_tabs (p : Nat × Nat) : p ∈ tabs ↔ ∃ n < 1028, tab n = p := by
  simp only [tabs,List.mem_map,List.mem_range]

theorem mem_leaves (q : Nat) :
    q ∈ leaves ↔ ∃ n < 0x80000, (pageClass (n*4096)).isSome = true ∧
      0x400000000 + n*4096 = q := by
  simp only [leaves,List.mem_map,List.mem_filter,List.mem_range,and_assoc]

theorem wordAt {c : Cfg} (hc : Low c) {n a : Nat} (hn : n < 1028)
    (lo : (tab n).2 ≤ a) (hi : a < (tab n).2 + 4096) (al : a % 8 = 0) :
    ∃ j, n*512 ≤ j ∧ j < n*512+512 ∧ readDesc (memOf (stateOf bt)) c.ee a = slot j := by
  simp only [tab,root] at lo hi
  let j := (a-root)/8
  have eq : a = root + 8*j := by unfold j root; omega
  refine ⟨j,?_,?_,?_⟩
  · unfold j root; omega
  · unfold j root; omega
  · rw [hc.ee,eq,tableWord j (by unfold j root; omega)]

theorem next {c : Cfg} (hc : Low c) {p : Nat} (hp : p < 1028) :
    (root + p*4096 + 3).testBit 1 = true ∧ c.nextTable (root + p*4096 + 3) = root + p*4096 := by
  simp [Cfg.nextTable,hc.g4,granuleBits,isG64,field,Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq,Nat.testBit_eq_decide_div_mod_eq,root]
  all_goals omega

theorem internal {c : Cfg} (hc : Low c) {n j : Nat}
    (lo : n*512 ≤ j) (hi : j < n*512 + 512) (hl : level n < 3)
    (valid : (slot j).toNat.testBit 0 = true) :
    (slot j).toNat.testBit 1 = true ∧
      (level n + 1, c.nextTable (slot j).toNat) ∈ tabs := by
  have lt : n < 4 := by unfold level at hl; by_cases h : n < 4; exact h; simp [h,show n ≠ 0 by omega,show n ≠ 1 by omega] at hl
  have ptr : ∃ p < 1028, level p = level n + 1 ∧ (slot j).toNat = root + p*4096 + 3 := by
    by_cases h0 : j = 0
    · have : n = 0 := by omega
      subst n j
      exact ⟨1,by decide,rfl,rfl⟩
    by_cases h1 : 512 ≤ j ∧ j < 514
    · have : n = 1 := by omega
      subst n
      refine ⟨j-512+2,by omega,?_,?_⟩
      · simp [level,show j-512+2 ≠ 0 by omega,show j-512+2 ≠ 1 by omega,show j-512+2 < 4 by omega]
      · rw [slot,ite_eq_right h0,ite_eq_left h1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
        unfold root; omega
    by_cases h2 : 1024 ≤ j ∧ j < 2048
    · refine ⟨j-1024+4,by omega,?_,?_⟩
      · simp [level,show n ≠ 0 by omega,show n ≠ 1 by omega,lt,show j-1024+4 ≠ 0 by omega,show j-1024+4 ≠ 1 by omega,show ¬j-1024+4 < 4 by omega]
      · rw [slot,ite_eq_right h0,ite_eq_right h1,ite_eq_left h2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
        unfold root; omega
    rw [slot,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_right (by omega)] at valid
    cases valid
  obtain ⟨p,hp,hlevel,eq⟩ := ptr
  obtain ⟨bit,nt⟩ := next hc hp
  rw [eq,nt]
  exact ⟨bit,(mem_tabs _).mpr ⟨p,hp,by rw [tab,hlevel]⟩⟩

theorem leaf_ok {c : Cfg} (hc : Low c) {k : Nat} (hk : k < 0x80000)
    (valid : (BitVec.ofNat 64 (leaf (k*4096))).toNat.testBit 0 = true) :
    c.leafBase 3 (BitVec.ofNat 64 (leaf (k*4096))).toNat ∈ leaves ∧
      (BitVec.ofNat 64 (leaf (k*4096))).toNat.testBit 52 = false := by
  unfold leaf at *
  cases pc : pageClass (k*4096) with
  | none => rw [pc] at valid; simp [Nat.testBit_eq_decide_div_mod_eq] at valid
  | some pair =>
    obtain ⟨w,x⟩ := pair
    refine ⟨(mem_leaves _).mpr ⟨k,hk,by rw [pc]; rfl,?_⟩,?_⟩ <;>
      cases w <;> cases x <;>
      simp [Cfg.leafBase,hc.g4,granuleBits,isG64,field,Nat.shiftRight_eq_div_pow,
        Nat.shiftLeft_eq,Nat.testBit_eq_decide_div_mod_eq] <;> omega

theorem layout {c : Cfg} (hc : Low c) : TreeLayout c (memOf (stateOf bt)) tabs leaves := by
  refine TreeLayoutData.mk hc.g4 hc.ia ?_ ?_ ?_ ?_ ?_
  · rw [hc.base]
    exact (mem_tabs _).mpr ⟨0,by decide,rfl⟩
  · intro p hp
    obtain ⟨n,hn,rfl⟩ := (mem_tabs _).mp hp
    simp only [tab,root]
    constructor
    · unfold level; split <;> first | decide | split <;> first | decide | split <;> decide
    · omega
  · intro p hp hl a lo hi al
    obtain ⟨n,hn,rfl⟩ := (mem_tabs _).mp hp
    obtain ⟨j,l,u,eq⟩ := wordAt (bt := bt) hc hn lo hi al
    rw [eq]
    exact internal hc l u hl
  · intro p hp hl a lo hi al
    obtain ⟨n,hn,rfl⟩ := (mem_tabs _).mp hp
    obtain ⟨j,l,u,eq⟩ := wordAt (bt := bt) hc hn lo hi al
    change level n = 3 at hl
    have : 4 ≤ n := by
      unfold level at hl
      split at hl <;> first | contradiction | split at hl <;> first | contradiction | split at hl <;> omega
    rw [eq,slot,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega)]
    exact leaf_ok hc (by omega)
  · intro q hq
    obtain ⟨n,_,_,rfl⟩ := (mem_leaves _).mp hq
    omega

end CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
end
