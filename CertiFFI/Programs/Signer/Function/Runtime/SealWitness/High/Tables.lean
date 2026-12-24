/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.High.Config

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
open ArchWitness
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Arch.L3A.Tree
open ProgramWitness
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def level (n : Nat) := if n = 0 then 0 else if n = 1 ∨ n = 1030 then 1 else if n < 5 ∨ n = 1031 then 2 else 3
def tab (n : Nat) := (level n, root + n*4096)
def tabs := (List.range 1032).map tab
def leaves := ((List.range 0x80200).filter fun n => (pageClass (n*4096)).isSome).map
  (fun n => 0x400000000 + n*4096)

theorem mem_leaves (q : Nat) :
    q ∈ leaves ↔ ∃ n < 0x80200, (pageClass (n*4096)).isSome = true ∧
      0x400000000 + n*4096 = q := by
  simp only [leaves,List.mem_map,List.mem_filter,List.mem_range,and_assoc]

theorem mem_tabs (p : Nat × Nat) : p ∈ tabs ↔ ∃ n < 1032, tab n = p := by
  simp only [tabs,List.mem_map,List.mem_range]

theorem wordAt {c : Cfg} (hc : Low c) {n a : Nat} (hn : n < 1032)
    (lo : (tab n).2 ≤ a) (hi : a < (tab n).2 + 4096) (al : a % 8 = 0) :
    ∃ j, n*512 ≤ j ∧ j < n*512+512 ∧ readDesc (memOf stateH) c.ee a = slot j := by
  simp only [tab,root] at lo hi
  let j := (a-root)/8
  have eq : a = root + 8*j := by unfold j root; omega
  refine ⟨j,?_,?_,?_⟩
  · unfold j root; omega
  · unfold j root; omega
  · rw [hc.ee,eq,tableWord j (by unfold j root; omega)]

theorem next {c : Cfg} (hc : Low c) {p : Nat} (hp : p < 1032) :
    (root + p*4096 + 3).testBit 1 = true ∧ c.nextTable (root + p*4096 + 3) = root + p*4096 := by
  simp [Cfg.nextTable,hc.g4,granuleBits,isG64,field,Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq,Nat.testBit_eq_decide_div_mod_eq,root]
  all_goals omega

theorem internal {c : Cfg} (hc : Low c) {n j : Nat}
    (lo : n*512 ≤ j) (hi : j < n*512 + 512) (hl : level n < 3)
    (valid : (slot j).toNat.testBit 0 = true) :
    (slot j).toNat.testBit 1 = true ∧
      (level n + 1, c.nextTable (slot j).toNat) ∈ tabs := by
  have lt : n < 5 ∨ n = 1030 ∨ n = 1031 := by
    unfold level at hl; (repeat' split at hl) <;> omega
  have step (p : Nat) (hp : p < 1032) (lp : level p = level n + 1)
      (e : (slot j).toNat = root + p*4096 + 3) :
      ∃ p < 1032, level p = level n + 1 ∧ (slot j).toNat = root + p*4096 + 3 := ⟨p,hp,lp,e⟩
  have ptr : ∃ p < 1032, level p = level n + 1 ∧ (slot j).toNat = root + p*4096 + 3 := by
    by_cases h0 : j = 451
    · refine step 1 (by decide) ?_ ?_
      · unfold level; (repeat' split) <;> omega
      · unfold slot root; rw [BitVec.toNat_ofNat]; (repeat' split) <;> omega
    by_cases h1 : j = 511
    · refine step 1030 (by decide) ?_ ?_
      · unfold level; (repeat' split) <;> omega
      · unfold slot root; rw [BitVec.toNat_ofNat]; (repeat' split) <;> omega
    by_cases h2 : 616 ≤ j ∧ j < 619
    · refine step (j-616+2) (by omega) ?_ ?_
      · unfold level; (repeat' split) <;> omega
      · unfold slot root; rw [BitVec.toNat_ofNat]; (repeat' split) <;> omega
    by_cases h3 : 1177 ≤ j ∧ j < 2201
    · refine step (j-1177+5) (by omega) ?_ ?_
      · unfold level; (repeat' split) <;> omega
      · unfold slot root; rw [BitVec.toNat_ofNat]; (repeat' split) <;> omega
    by_cases h4 : j = 1030*512 + 511
    · refine step 1031 (by decide) ?_ ?_
      · unfold level; (repeat' split) <;> omega
      · unfold slot root; rw [BitVec.toNat_ofNat]; (repeat' split) <;> omega
    by_cases h5 : j = 1031*512 + 91
    · refine step 1029 (by decide) ?_ ?_
      · unfold level; (repeat' split) <;> omega
      · unfold slot root; rw [BitVec.toNat_ofNat]; (repeat' split) <;> omega
    rw [slotZero h0 h1 h2 h3 (by omega) h4 h5] at valid
    cases valid
  obtain ⟨p,hp,hlevel,eq⟩ := ptr
  obtain ⟨bit,nt⟩ := next hc hp
  rw [eq,nt]
  exact ⟨bit,(mem_tabs _).mpr ⟨p,hp,by rw [tab,hlevel]⟩⟩

theorem leaf_ok {c : Cfg} (hc : Low c) {k : Nat} (hk : k < 0x80200)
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

theorem layout {c : Cfg} (hc : Low c) : TreeLayout c (memOf stateH) tabs leaves := by
  refine TreeLayoutData.mk hc.g4 hc.ia ?_ ?_ ?_ ?_ ?_
  · rw [hc.base]
    exact (mem_tabs _).mpr ⟨0,by decide,rfl⟩
  · intro p hp
    obtain ⟨n,hn,rfl⟩ := (mem_tabs _).mp hp
    simp only [tab,root]
    constructor
    · unfold level; (repeat' split) <;> decide
    · omega
  · intro p hp hl a lo hi al
    obtain ⟨n,hn,rfl⟩ := (mem_tabs _).mp hp
    obtain ⟨j,l,u,eq⟩ := wordAt hc hn lo hi al
    rw [eq]
    exact internal hc l u hl
  · intro p hp hl a lo hi al
    obtain ⟨n,hn,rfl⟩ := (mem_tabs _).mp hp
    obtain ⟨j,l,u,eq⟩ := wordAt hc hn lo hi al
    change level n = 3 at hl
    have : 5 ≤ n ∧ n < 1030 := by
      unfold level at hl; (repeat' split at hl) <;> omega
    rw [eq,slotLeaf (by omega)]
    exact leaf_ok hc (by omega)
  · intro q hq
    obtain ⟨n,_,_,rfl⟩ := (mem_leaves _).mp hq
    omega

end CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
end
