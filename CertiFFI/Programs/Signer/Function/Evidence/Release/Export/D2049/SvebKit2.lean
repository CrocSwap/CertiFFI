/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit2Defs
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsFrame
public import CertiFFI.Card.Rules.Release.Export.SvebAbiView
public import CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness
public import CertiFFI.Card.Bridge.Release.Export.UserSplitAfter
/-!
# IsaWitness.Release.Export.D2049.SvebKit2: D2049 joint witnesses (Doug D2189), batch 2

As `D2049.SvebKit`: each `w_<claim>` inhabits the checker's generated joint type of one
card-interface claim (baseline Priority 1), registered in `tools/d2049-witnesses.tsv`.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit2
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false

theorem w_backed : ∃ x : Nat, x < 16384 ∨ 131072 ≤ x ∧ x < 135168 := ⟨0, .inl (by decide)⟩

theorem w_lt_131072 : ∃ x : Nat, x < 131072 := ⟨0, by decide⟩

theorem w_lt_384 : ∃ i : Nat, i < 384 := ⟨0, by decide⟩

theorem w_abiView_pc : ∃ s : IsaWitness.Std.State, s.regs.PSTATE.EL = 0#2 := ⟨default, by decide⟩

theorem w_read64_of_bytes : ∃ (N : Nat) (w : BitVec N) (v : IsaWitness.Std.UserView.Abi.View)
    (off : Nat) (p : IsaWitness.Std.UserView.Abi.VA), ∀ i : Nat, i < 8 →
      v.mem (IsaWitness.Std.UserView.Abi.addr p i) = some (BitVec.extractLsb' (off + 8 * i) 8 w) :=
  ⟨64, 0#64, zeroView, 0, 0#64, fun i _ => by simp [zeroView]⟩

theorem w_readLE_of_bytes : ∃ (N : Nat) (w : BitVec N) (v : IsaWitness.Std.UserView.Abi.View)
    (n off : Nat) (p : IsaWitness.Std.UserView.Abi.VA), ∀ i : Nat, i < n →
      v.mem (IsaWitness.Std.UserView.Abi.addr p i) = some (BitVec.extractLsb' (off + 8 * i) 8 w) :=
  ⟨64, 0#64, zeroView, 8, 0, 0#64, fun i _ => by simp [zeroView]⟩

theorem w_perms_step : ∃ (c : IsaWitness.Std.Translate.Cfg) (d d' : BitVec 64),
    IsaWitness.Std.Cycle.DescStep c d d' :=
  ⟨IsaWitness.Release.Instruction.Lanes.Split.cHigh, 0#64, 0#64, by
    refine ⟨?_, fun h => h, fun _ => rfl, .inr rfl⟩
    simp [IsaWitness.Std.Translate.FlagsOnly]⟩

theorem w_pairRegs_gpr : ∃ (Rt Rt2 : BitVec 5)
    (_ : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (r : ArmFull.Regs),
    IsaWitness.Forms.Impl.LdstKit.bigEnd r = false ∧ Rt.toNat ≠ 31 ∧ Rt2.toNat ≠ 31 :=
  ⟨0#5, 1#5, 0, default, by decide, by decide, by decide⟩

theorem w_lsr_wr_gen : ∃ n : Nat, n = 64 ∧ ∃ (wm tm : BitVec n), wm.toNat = 2 ^ 64 - 1 ∧
    tm.toNat = 1 :=
  ⟨64, rfl, BitVec.allOnes 64, 1#64, by decide, by decide⟩

theorem w_logical_wr : ∃ (_ : ArmFull.LogicalOp) (_ : Bool)
    (o : IsaWitness.Forms.Impl.Forms.LogicalShift.Operands),
    o.sf = 1#1 ∧ o.shift = 0#2 ∧ o.imm6 = 0#6 :=
  ⟨.LogicalOp_ORR, false,
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.operands ⟨1#1, 0#2, 9#5, 0#6, 8#5, 12#5⟩,
    by decide, by decide, by decide⟩

theorem w_agree_writeX64 : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts ∧
    ∃ l : IsaWitness.Std.Loc, ∀ i : Fin 31, (IsaWitness.Std.Loc.gpr i).overlaps l = false :=
  ⟨inferInstance, .nzcv, by decide⟩

theorem w_agree_pairRegs : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts ∧
    ∃ l : IsaWitness.Std.Loc, (∀ i : Fin 31, (IsaWitness.Std.Loc.gpr i).overlaps l = false) ∧
      ∀ y : IsaWitness.Std.Loc, y ∈ IsaWitness.Forms.Impl.LdstKit.speFp → y.overlaps l = false :=
  ⟨inferInstance, .nzcv, by decide, by decide⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit2
