/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.ModelIface.Core.Export.ModelFacts
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.VecCheck

open IsaWitness.Release.Export.SvebM1b (run_choose run_setRegs run_test)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions OSWitness.Machine
open IsaWitness.ModelIface.ModelFacts
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

open IsaWitness.Std.SimdReg

theorem writeQ (i : Fin 32) (v : BitVec 128) (s : State) :
    ∃ t z l, (writeV i (fun _ => v)).run s = .ok () t ∧ t.mem = s.mem ∧
      t.regs = updateZ i (updatedZValue s.regs._Z[i] v l z) s.regs ∧
      l = (if (activePlan s.regs).1 then lengthAt s.regs else 128) := by
  letI := ForArch.Kit_VectorEnableModel (self := inferInstance)
  letI := ForArch.Kit_SimdLengthQuery (self := inferInstance)
  letI := ForArch.Model_BtiStep (self := inferInstance)
  unfold writeV testRegs
  rw [run_test]
  split
  all_goals
    rw [Kit.SimdLengthQuery.Facts.lengthSetup_run, Kit.VectorEnableModel.Facts.askEnabled_run]
    unfold storeWith
    generalize hs' : BtiStep.bumpsState (activePlan _).2 _ = a
    obtain ⟨z, u, hu, eu, mu⟩ := run_choose 514 .bool (by intro _ _; exact ⟨_, rfl⟩) a
    subst a
    rw [hu, run_setRegs]
    refine ⟨_, z, _, rfl, ?_, ?_, rfl⟩
    · exact mu.trans ((bumpsMem _ _).trans (bumpsMem _ _))
    · simp only [eu, Model.BtiStep.Facts.bumpsState_regs]

theorem lowQ (old : BitVec 2048) (v : BitVec 128) (z : Bool) :
    (updatedZValue old v 128 z).extractLsb' 0 128 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have mask : (~~~((BitVec.allOnes 128).setWidth 2048))[i]'(by omega) = false := by
    simp only [BitVec.getElem_not, BitVec.getElem_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.not_true]
  cases z <;> simp [updatedZValue, Sail.BitVec.updateSubrange, Sail.BitVec.castWidth,
    Sail.Int.toNatChecked, BitVec.updateSubrange', hi, show i < 2048 by omega] at mask ⊢
  simp [mask]
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
