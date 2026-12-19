/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Tests
public import CertiFFI.Card.Rules.Release.Export.SvebUserFrameDefs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.LoopBranch
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.Forms.Branch
open CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false
variable {L : PublicBits} {r s t u : ArmFull.Regs}

theorem cond_pc (h : L.Agree r s) (imm : BitVec 19) {cond : BitVec 4} (pub : Flags L cond) :
    (if Conditional.holds cond r.PSTATE then Cond.target imm r else r._PC + 4#64) =
    (if Conditional.holds cond s.PSTATE then Cond.target imm s else s._PC + 4#64) := by
  simp only [condition h pub, Cond.target, h.pc]

theorem compare_pc (h : L.Agree r s) (iszero : Bool) (imm : BitVec 19)
    {sf : BitVec 1} {rt : BitVec 5} (pub : ∀ j < Compare.size sf, PublicAt L rt j) :
    (if IsZero (Compare.operand sf rt.toNat r) == iszero then Compare.target imm r else r._PC + 4#64) =
    (if IsZero (Compare.operand sf rt.toNat s) == iszero then Compare.target imm s else s._PC + 4#64) := by
  simp only [operand h pub, Compare.target, h.pc]

theorem test_pc (h : L.Agree r s) (value b5 : BitVec 1) (b40 rt : BitVec 5) (imm : BitVec 14)
    (pub : PublicAt L rt (BitTest.position b5 b40)) :
    (if BitTest.bitMatches value b5 b40 (Compare.operand b5 rt.toNat r)
      then BitTest.target imm r else r._PC + 4#64) =
    (if BitTest.bitMatches value b5 b40 (Compare.operand b5 rt.toNat s)
      then BitTest.target imm s else s._PC + 4#64) := by
  simp only [test h value b5 b40 rt pub, BitTest.target, h.pc]

theorem b_pc (h : L.Agree r s) (imm : BitVec 26) : B.target imm r = B.target imm s := by
  simp only [B.target, h.pc]

theorem ret_pc (h : L.Agree r s) (pub : ∀ j < 64, L.gpr 30 j) : r.gpr[30] = s.gpr[30] :=
  h.gpr_eq 30 pub

private theorem frame (h : L.Agree r s) (a : UserKept r t) (b : UserKept s u)
    (pc : t._PC = u._PC) {g : Fin 31 → Nat → Prop}
    (hg : ∀ i j, j < 64 → g i j → t.gpr[i].getLsbD j = u.gpr[i].getLsbD j) :
    PublicBits.Agree { L with gpr := g } t u := by
  obtain ⟨at', _, an, az, ac, av, _⟩ := a
  obtain ⟨bt, _, bn, bz, bc, bv, _⟩ := b
  exact ⟨pc, hg, fun j hj p => by rw [at', bt, h.sp j hj p],
    fun p => an.trans ((h.n p).trans bn.symm), fun p => az.trans ((h.z p).trans bz.symm),
    fun p => ac.trans ((h.c p).trans bc.symm), fun p => av.trans ((h.v p).trans bv.symm)⟩

/-- Combine the successor equality with the frame from each single-run branch or RET. -/
theorem keep_agree (h : L.Agree r s) (a : UserKept r t) (b : UserKept s u)
    (pc : t._PC = u._PC) (g : t.gpr = r.gpr) (g' : u.gpr = s.gpr) : L.Agree t u :=
  frame h a b pc (g := L.gpr) (fun i j hj p => by rw [g, g', h.gpr i j hj p])

/-- BL writes the common fallthrough PC, making all of X30 public at callee entry. -/
def linked (L : PublicBits) : PublicBits :=
  { L with gpr := fun i j => i = 30 ∨ L.gpr i j }

theorem bl_agree (h : L.Agree r s) (a : UserKept r t) (b : UserKept s u)
    {imm : BitVec 26} (pc : t._PC = BL.target imm r) (pc' : u._PC = BL.target imm s)
    (g : t.gpr = r.gpr.set 30 (r._PC + 4#64)) (g' : u.gpr = s.gpr.set 30 (s._PC + 4#64)) :
    (linked L).Agree t u := by
  apply frame h a b (g := (linked L).gpr) (by rw [pc, pc', BL.target, BL.target, h.pc])
  intro i j hj p
  rw [g, g', h.pc]
  by_cases hi : i = 30
  · subst i
    simp [show (30 : Fin 31).val = 30 by rfl]
  · have ne : i.val ≠ 30 := fun e => hi (Fin.ext e)
    simpa [Fin.getElem_fin, Vector.getElem_set, ne, Ne.symm ne] using
      h.gpr i j hj (Or.resolve_left p hi)

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.LoopBranch
