/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ComputeDefs
public import CertiFFI.Card.Rules.Release.Export.SvebRegForm

public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Compute
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false

variable {L : PublicBits} {r t : ArmFull.Regs} {out : Nat → Prop} {u v : BitVec 64}

theorem writeDst_agree (h : L.Agree r t) (setFlags : Bool) (d : BitVec 5)
    (value : ∀ j < 64, out j → u.getLsbD j = v.getLsbD j) :
    (write L (!setFlags) d out).Agree
      (AddSubImm.writeDst setFlags d u r) (AddSubImm.writeDst setFlags d v t) := by
  by_cases hd : d.toNat < 31
  · have ne : d.toNat ≠ 31 := by omega
    simp only [write, AddSubImm.writeDst, dite_eq_left hd, beq_eq_false_iff_ne.mpr ne,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨h.pc, ?_, h.sp, h.n, h.z, h.c, h.v⟩
    intro i j hj pub
    change (r.gpr.set d.toNat u hd)[i.val].getLsbD j = (t.gpr.set d.toNat v hd)[i.val].getLsbD j
    by_cases eq : i.val = d.toNat
    · simp only [eq, ↓reduceIte, Vector.getElem_set] at pub ⊢
      exact value j hj pub
    · simp only [eq, Ne.symm eq, ↓reduceIte, Vector.getElem_set] at pub ⊢
      exact h.gpr i j hj pub
  · have hd' : d.toNat = 31 := by omega
    have ne (i : Fin 31) : i.val ≠ 31 := by omega
    cases setFlags <;>
      simp only [write, AddSubImm.writeDst, ne, ↓reduceIte, hd', beq_self_eq_true,
        Bool.not_true, Bool.not_false, Bool.and_true, Bool.false_eq_true]
    · exact ⟨h.pc, fun i j hj pub => h.gpr i j hj (by simpa only [ne, ↓reduceIte] using pub), value, h.n, h.z, h.c, h.v⟩
    · exact ⟨h.pc, fun i j hj pub => h.gpr i j hj (by simpa only [ne, ↓reduceIte] using pub), h.sp, h.n, h.z, h.c, h.v⟩

theorem writeX_agree (h : L.Agree r t) (d : BitVec 5)
    (value : ∀ j < 64, out j → u.getLsbD j = v.getLsbD j) :
    (write L false d out).Agree
      (AddSubShift.writeX64 d u r) (AddSubShift.writeX64 d v t) := by
  have eq (w : BitVec 64) (s : ArmFull.Regs) :
      AddSubShift.writeX64 d w s = AddSubImm.writeDst true d w s := by
    by_cases hd : d.toNat < 31
    · simp [AddSubShift.writeX64, AddSubImm.writeDst, hd, Nat.ne_of_lt hd,
        Vector.setIfInBounds, Array.setIfInBounds, Vector.set]
    · have eq : d.toNat = 31 := by omega
      unfold AddSubShift.writeX64 AddSubImm.writeDst
      rw [ite_eq_left eq, dite_eq_right hd]
      rfl
  rw [eq, eq]
  exact writeDst_agree h true d value

theorem flags_agree (h : L.Agree r t) {known : Prop} {a b : BitVec 4}
    (same : known → a = b) :
    (flags L known).Agree (AddSubImm.setNZCV a r) (AddSubImm.setNZCV b t) :=
  ⟨h.pc, h.gpr, h.sp, fun hk => by rw [same hk]; rfl, fun hk => by rw [same hk]; rfl,
    fun hk => by rw [same hk]; rfl, fun hk => by rw [same hk]; rfl⟩

theorem source_sp (h : L.Agree r t) (n : BitVec 5) {j : Nat} (hj : j < 64)
    (pub : source L true n j) :
    (AddSubImm.op64 n r).getLsbD j = (AddSubImm.op64 n t).getLsbD j := by
  unfold source at pub
  unfold AddSubImm.op64
  split
  · rename_i hn
    rw [dite_eq_left hn] at pub
    exact h.gpr ⟨n.toNat, hn⟩ j hj pub
  · rename_i hn
    rw [dite_eq_right hn] at pub
    exact h.sp j hj (pub rfl)

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Compute
