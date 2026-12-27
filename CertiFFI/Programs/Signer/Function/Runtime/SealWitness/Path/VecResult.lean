/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.ModelIface.Core.Export.ModelFacts
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.VecPair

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

theorem writeValue (i : Fin 32) (v : Regs → BitVec 128) (s : State) :
    ∃ t z l, (writeV i v).run s = .ok () t ∧ t.mem = s.mem ∧
      t.regs = updateZ i (updatedZValue s.regs._Z[i] (v s.regs) l z) s.regs ∧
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


def SimdOn (r : Regs) : Prop := VecConfig r ∧ streaming r = false ∧ vlQ r = 128

theorem runVector (ks : List Nat) (i : Fin 32) {n : Nat} (hn : n = 128)
    (v : Regs → BitVec n) (s : State) (cfg : SimdOn s.regs) :
    ∃ t z, (IsaWitness.Forms.Impl.VectorResult.prog ks i v).run s = .ok () t ∧
      t.mem = s.mem ∧ t.regs = putQ i ((v s.regs).setWidth 128) z s.regs := by
  subst n
  obtain ⟨g, sm, vl⟩ := cfg
  unfold IsaWitness.Forms.Impl.VectorResult.prog IsaWitness.Forms.Impl.SimdAccess.checkAdvSimd
  obtain ⟨a, ha, ea, ma⟩ := vecFpen (IsaWitness.Forms.Impl.SimdAccess.checkStreaming
    (IsaWitness.Forms.Impl.BtiStep.bumps ks (IsaWitness.Forms.Impl.SimdReg.writeV i v))) s g
  obtain ⟨b, hb, eb, mb⟩ := IsaWitness.Release.Export.KitLoad.bumps_run ks a
  obtain ⟨t,z,l,run,m,e,h⟩ := writeValue i v b
  have el : l = 128 := by rw [h, eb, ea]; exact vl
  refine ⟨t,z,?_,m.trans (mb.trans ma),?_⟩
  · refine ha.trans ?_
    unfold IsaWitness.Forms.Impl.SimdAccess.checkStreaming IsaWitness.Forms.Impl.SimdAccess.testRegs
    rw [run_test, ea]
    simp only [show IsaWitness.Forms.Impl.SimdAccess.streaming s.regs = false from sm,
      Bool.false_eq_true, ↓reduceIte]
    rw [hb]
    exact run
  · rw [e, eb, ea, el, BitVec.setWidth_eq]
    rfl
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
