/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.High.Inverse
public import CertiFFI.Card.Rules.Release.Export.KitMemDefs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
open ArchWitness
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle OSWitness.Machine
open CertiFFI.Card.Rules.Release.Export ProgramWitness
set_option autoImplicit false
set_option maxRecDepth 20000

theorem readMappedOf {v : VA} (h : mapped v) :
    el0ReadByte? stateH v = some (highByte (BitVec.ofNat 64 Δ(v.toNat))) := by
  exact (readbackOf v h).1

theorem writeMapped {v : VA} (h : mapped v) (w : wr v = true) :
    (el0Write? stateH v).isSome := by
  obtain ⟨m,hm,_,_,e,_⟩ := (readbackOf v h).2
  obtain ⟨_,_,pc,_⟩ := mapping hm
  rw [(views (present hm).1 pc).2.1,e,w]; rfl

theorem readPA {v : VA} {p : Nat} (h : el0ReadPA? stateH v = some p) :
    p = physAt v ∧ Inside(untag v) := by
  have hv : Present v := by
    apply Classical.byContradiction
    intro absent
    obtain ⟨c,hc,_⟩ := half v
    have bad := fault hc absent rd
    unfold el0ReadPA? at h
    rw [hc] at h
    change (okResult (translate c (memOf stateH) rd v)).bind (fun q => some q.1) = some p at h
    unfold okResult at h
    split at h
    · rename_i _ _ _ _ _ he
      unfold okAttrs UserTranslation.okAttrs at bad
      rw [he] at bad; cases bad
    all_goals cases h
  obtain ⟨⟨w,x⟩,pc⟩ := Option.isSome_iff_exists.mp hv.2
  exact ⟨Option.some.inj (h.symm.trans (views hv.1 pc).1),hv.1⟩

theorem belowTables {v : VA} {p : Nat} (h : el0ReadPA? stateH v = some p) : p < root := by
  obtain ⟨rfl,low⟩ := readPA h
  have := placeOf low
  unfold physAt root; omega

theorem wna (v : VA) (n : Nat) : IsaWitness.Release.Export.KitMem.WriteNoAlias stateH v n := by
  refine ⟨?_,?_,?_⟩
  · intro x _ j hj p h hx
    refine ⟨j,hj,BitVec.eq_of_toNat_eq ?_⟩
    unfold IsaWitness.Release.Export.KitMem.untag
    rw [BitVec.toNat_and,BitVec.toNat_and,
      show (0x00ffffffffffffff#64).toNat = 2^56-1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod]
    exact physInj (readPA hx).2 (readPA h).2 ((readPA hx).1.symm.trans (readPA h).1)
  · intro j hj p h y c a hc d hd
    have := belowTables h
    have := (reads hc a d hd).1
    omega
  · intro x p _ hx j hj c a hc d hd i hi
    have := belowTables hx
    have := (reads hc a d hd).1
    omega

end CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
end
