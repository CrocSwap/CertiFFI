/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.ModelIface.Core.Export.ModelFacts
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Straight

open IsaWitness.Release.Export.SvebM1b (run_bump run_test)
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

theorem bumpsMem (ks : List Nat) (s : State) : (BtiStep.bumpsState ks s).mem = s.mem := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

structure VecConfig (r : Regs) : Prop where
  el1 : hostAt r = false → el1FpenDisabled r = false
  el2 : el2TrapUsesFpen r = true → el2TrapFpenDisabled r = false
  tfp : el2TrapUsesFpen r = false → el2TrapTfp r = false
  el3 : (hasEL3 r && el3TrapEnabled r) = false

def Prefix (p q : Prog) (s : State) :=
  ∃ t, p.run s = q.run t ∧ t.regs = s.regs ∧ t.mem = s.mem

theorem vecEl3 (p : Prog) (s : State) (g : VecConfig s.regs) :
    Prefix (checkEL3 p) p s := by
  refine ⟨s, ?_, rfl, rfl⟩
  unfold checkEL3 testRegs
  rw [run_test]
  simp only [g.el3, Bool.false_eq_true, ↓reduceIte]

theorem vecCptr (p : Prog) (s : State) (g : VecConfig s.regs) :
    Prefix (checkCptr p) p s := by
  unfold Prefix checkCptr
  rw [Model.SimdAccess.Facts.askEL2_run]
  let u := BtiStep.bumpsState (el2Sites s.regs) s
  have eu : u.regs = s.regs := Model.BtiStep.Facts.bumpsState_regs _ _
  have mu : u.mem = s.mem := bumpsMem _ _
  have gu : VecConfig u.regs := eu.symm ▸ g
  obtain ⟨t, ht, et, mt⟩ := vecEl3 p u gu
  unfold afterEL2Query
  split
  · unfold testRegs
    rw [run_test]
    cases h : el2TrapUsesFpen u.regs
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [run_test, gu.tfp h]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨t, ht, et.trans eu, mt.trans mu⟩
    · obtain ⟨v, hv, ev, mv⟩ := run_bump 2416 u
      have gv : VecConfig v.regs := ev.symm ▸ gu
      obtain ⟨t', ht', et', mt'⟩ := vecEl3 p v gv
      simp only [↓reduceIte]
      rw [hv, run_test, ev, gu.el2 h]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨t', ht', et'.trans (ev.trans eu), mt'.trans (mv.trans mu)⟩
  · exact ⟨t, ht, et.trans eu, mt.trans mu⟩

theorem vecFpen (p : Prog) (s : State) (g : VecConfig s.regs) :
    Prefix (checkFpen p) p s := by
  unfold Prefix checkFpen
  rw [Model.SimdAccess.Facts.askHost_run]
  let u := BtiStep.bumpsState (hostSites s.regs) s
  have eu : u.regs = s.regs := Model.BtiStep.Facts.bumpsState_regs _ _
  have mu : u.mem = s.mem := bumpsMem _ _
  have gu : VecConfig u.regs := eu.symm ▸ g
  split
  · obtain ⟨t, ht, et, mt⟩ := vecCptr p u gu
    exact ⟨t, ht, et.trans eu, mt.trans mu⟩
  · obtain ⟨v, hv, ev, mv⟩ := run_bump 2417 u
    have gv : VecConfig v.regs := ev.symm ▸ gu
    obtain ⟨t, ht, et, mt⟩ := vecCptr p v gv
    rename_i hn
    have hel := g.el1 (by simpa using hn)
    unfold testRegs
    rw [hv, run_test, ev, eu]
    simp only [hel, Bool.false_eq_true, ↓reduceIte]
    exact ⟨t, ht, et.trans (ev.trans eu), mt.trans (mv.trans mu)⟩
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
