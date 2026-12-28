/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.InvCalls

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScInv
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScInvBlocks
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SnapEval
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScMul (Disjoint64 patchLimbs4 patchStack48 ct_sc_mul_ret_contract)
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScSqrN
open CertiFFI.Math.Limbs4
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open SvebM1b
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem addSP (pc sp : W) (g : Regs) (rd : BitVec 5) (imm : BitVec 12) :
    (IsaWitness.Release.Export.KitL1.addSubImmU false ⟨1, rd, 31, imm, 0⟩ (snapRegs pc g sp 0#4)).1 =
      sp + BitVec.setWidth 64 imm := by
  have hop : IsaWitness.Release.Export.KitL1.op64U 31 (snapRegs pc g sp 0#4) = sp := by
    simp only [IsaWitness.Release.Export.KitL1.op64U, snapRegs, show ¬ (31 : BitVec 5).toNat < 31 by decide, ↓reduceDIte]
  unfold IsaWitness.Release.Export.KitL1.addSubImmU
  simp only [hop, AddSubImm.opnd2, AddSubImm.immOf, AddSubImm.cin]
  exact (awc_add64_c sp _).1

theorem add20 (pc sp : W) (g : Regs) (rd : BitVec 5) (imm : BitVec 12) :
    (IsaWitness.Release.Export.KitL1.addSubImmU false ⟨1, rd, 20, imm, 0⟩ (snapRegs pc g sp 0#4)).1 =
      g[20] + BitVec.zeroExtend 64 imm :=
  (addsImmG_val_c pc g sp 0#4 rd 20 imm (by decide)).1

theorem mov32 (g : Regs) (imm : BitVec 16) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0, 0, imm, 2⟩ g =
    Sail.BitVec.zeroExtend (MoveWide.moveResult .MoveWideOp_Z 0 imm 0#32) 64 := by
  have h1 : (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_K) = false := by decide
  have h2 : (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_N) = false := by decide
  simp [IsaWitness.Release.Export.KitL1.moveWideG, MoveWide.moveResult, h1, h2]

def arguments (g : Regs) (a b c : W) := ((g.setIfInBounds 0 a).setIfInBounds 1 b).setIfInBounds 2 c

theorem prepare {E : Env} {s : State} {p start stop : W} {U : Bytes} {g₀ : Regs}
    {ks : List Nat} {x d a : Nat} {b : W} (h20 : g₀[20] = p + 96#64)
    {f : Regs → Bytes → StateSnap}
    (block : ∀ g V, Contract E start stop (atState s g p none V) (atSnap s (f g V)))
    (args : ∀ g V, g[20] = p + 96#64 →
      f g V = ⟨arguments g (slot p d) (slot p a) b, p, none, V⟩) :
    Contract E start stop (Live s p U g₀ x ks) (Ready s p U g₀ x ks d a b) := by
  rintro u hu ⟨g, V, hg, hv, bank, st⟩
  obtain ⟨n, t, run, atT, post⟩ := block g V u hu st
  rw [args g V ((hg 20 (by decide) (by decide) (by decide)).trans h20)] at post
  refine ⟨n, t, run, atT, arguments g (slot p d) (slot p a) b, V, none, ?_, hv, bank, ?_, ?_, ?_, post⟩
  · intro r hr lo hi
    unfold arguments
    rw [gpr_set_ne hr (by omega), gpr_set_ne hr (by omega), gpr_set_ne hr (by omega), hg r hr lo hi]
  · simp [arguments]
  · simp [arguments]
  · simp [arguments]


end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScInv
end
