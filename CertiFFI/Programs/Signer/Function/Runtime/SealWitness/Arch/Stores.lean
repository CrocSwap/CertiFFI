/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.First
public import CertiFFI.Card.Rules.Release.Export.KitMemDefs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
variable {bt : ProgramWitness.Boot}
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle OSWitness.Machine
open CertiFFI.Card.Rules.Release.Export ProgramWitness
set_option autoImplicit false
set_option maxRecDepth 20000

theorem readMappedOf {v : VA} (h : mapped v) :
    el0ReadByte? (seeReset (stateOf bt)) v = some (dataOf bt v) := by
  rw [resetState]; exact (readbackOf (bt := bt) v h).1

theorem readMapped {v : VA} (h : mapped v) :
    el0ReadByte? (seeReset state) v = some (virtualByte v) :=
  readMappedOf (bt := .seal) h

theorem writeMapped {v : VA} (h : mapped v) (w : wr v = true) :
    (el0Write? (seeReset (stateOf bt)) v).isSome := by
  rw [resetState]
  obtain ⟨m,hm,_,_,e,_⟩ := (readbackOf (bt := bt) v h).2
  obtain ⟨_,_,pc,_⟩ := mapping hm
  rw [(views (bt := bt) (present hm).1 pc).2.1,e,w]; rfl

theorem readPA {v : VA} {p : Nat} (h : el0ReadPA? (stateOf bt) v = some p) :
    p = physAt v ∧ untag v < 2^31 := by
  have hv : Present v := by
    apply Classical.byContradiction
    intro absent
    obtain ⟨c,hc,_⟩ := half (bt := bt) v
    have bad := fault hc absent rd
    unfold el0ReadPA? at h
    rw [hc] at h
    change (okResult (translate c (memOf (stateOf bt)) rd v)).bind (fun q => some q.1) = some p at h
    unfold okResult at h
    split at h
    · rename_i _ _ _ _ _ he
      unfold okAttrs UserTranslation.okAttrs at bad
      rw [he] at bad; cases bad
    all_goals cases h
  obtain ⟨⟨w,x⟩,pc⟩ := Option.isSome_iff_exists.mp hv.2
  exact ⟨Option.some.inj (h.symm.trans (views (bt := bt) hv.1 pc).1),hv.1⟩

theorem belowTables {v : VA} {p : Nat} (h : el0ReadPA? (stateOf bt) v = some p) : p < root := by
  obtain ⟨rfl,low⟩ := readPA h
  unfold physAt root; omega

theorem wna (v : VA) (n : Nat) : IsaWitness.Release.Export.KitMem.WriteNoAlias (seeReset (stateOf bt)) v n := by
  rw [resetState]
  refine ⟨?_,?_,?_⟩
  · intro x _ j hj p h hx
    refine ⟨j,hj,BitVec.eq_of_toNat_eq ?_⟩
    unfold IsaWitness.Release.Export.KitMem.untag
    rw [BitVec.toNat_and,BitVec.toNat_and,
      show (0x00ffffffffffffff#64).toNat = 2^56-1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.add_left_cancel ((readPA hx).1.symm.trans (readPA h).1)
  · intro j hj p h y c a hc d hd
    have := belowTables h
    have := (reads hc a d hd).1
    omega
  · intro x p _ hx j hj c a hc d hd i hi
    have := belowTables hx
    have := (reads hc a d hd).1
    omega

end CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
end
