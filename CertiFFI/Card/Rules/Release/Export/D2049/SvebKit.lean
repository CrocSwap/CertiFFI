/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep
/-!
# IsaWitness.Release.Export.D2049.SvebKit: D2049 joint witnesses (Doug D2189), batch 1

Each `w_<claim>` is the joint non-vacuity witness of one card-interface claim (baseline Priority 1):
its type is the checker's generated `∃ (data binders), H1 ∧ ... ∧ Hn` for that claim, inhabited at
explicit values. Registered in `tools/d2049-witnesses.tsv`.
-/
@[expose] public section
open CertiFFI.Card.Rules.Release.Export.SvebM1b.U
namespace CertiFFI.Card.Rules.Release.Export.D2049.SvebKit
set_option autoImplicit false

theorem w_normAddr_id : ∃ (_ : ArmFull.Regs) (v : BitVec 64), v.toNat < 2 ^ 55 :=
  ⟨default, 0#64, by decide⟩

theorem w_rd64_of : ∃ (n : BitVec 5) (_ : ArmFull.Regs), n.toNat < 31 :=
  ⟨0#5, default, by decide⟩

theorem w_idx_of : ∃ (_ : BitVec 64) (n k : Nat), 4 * n < 2 ^ 64 ∧ k < n :=
  ⟨0#64, 1, 0, by decide, by decide⟩

theorem w_castWidth_toNat : ∃ (n m : Nat) (_ : BitVec n), n = m :=
  ⟨0, 0, 0#0, rfl⟩

theorem w_ubfm_masks_get :
    (IsaWitness.Forms.Impl.Forms.Bitfield.masks CertiFFI.Card.Rules.Release.Export.SvebM1b.U.ux).isSome =
      true := by decide +kernel

theorem w_addSub_hW : ∃ (_ : Bool) (x : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields),
    x.sf = 1#1 :=
  ⟨true, ⟨1#1, 0#2, 8#5, 0#6, 9#5, 13#5⟩, rfl⟩

theorem w_writeX64_gpr : ∃ (d : BitVec 5) (_ : BitVec 64) (_ : ArmFull.Regs), d.toNat ≠ 31 :=
  ⟨0#5, 0#64, default, by decide⟩

theorem w_kit_addSub_prog : ∃ (_ _ : Bool) (x : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields),
    IsaWitness.Forms.Impl.Forms.AddSubShift.bad x = false :=
  ⟨true, true, ⟨1#1, 0#2, 8#5, 0#6, 9#5, 13#5⟩, by decide +kernel⟩

theorem w_kit_logical_prog : ∃ (F : Type) (_ : ArmFull.LogicalOp) (_ _ : Bool)
    (operands : F → IsaWitness.Forms.Impl.Forms.LogicalShift.Operands) (x : F),
    IsaWitness.Forms.Impl.Forms.LogicalShift.bad (operands x) = false :=
  ⟨IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.Fields, .LogicalOp_ORR, false, false,
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.operands, ⟨1#1, 0#2, 9#5, 0#6, 8#5, 12#5⟩,
    by decide +kernel⟩

theorem w_cfgAt_sameHalf : ∃ (_ : IsaWitness.Std.State) (va vb : BitVec 64),
    va.getLsbD 55 = vb.getLsbD 55 :=
  ⟨default, 0#64, 0#64, rfl⟩

end CertiFFI.Card.Rules.Release.Export.D2049.SvebKit
