/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.Dit.Step
@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model
namespace CertiFFI.Card.Rules.Release.TwoRun.Dit
set_option autoImplicit false

/-- MSR NZCV,XZR clears all four flags and keeps DIT. -/
theorem clear {s t : State} (r : Retired (.flags 31) s t) :
    t.regs.PSTATE.N = 0#1 ∧ t.regs.PSTATE.Z = 0#1 ∧
    t.regs.PSTATE.C = 0#1 ∧ t.regs.PSTATE.V = 0#1 ∧
    t.regs.PSTATE.DIT = s.regs.PSTATE.DIT := by
  obtain ⟨hd, _, hn, hz, hc, hv⟩ := effect r
  rw [hn, hz, hc, hv, hd, show Forms.AddSubShift.rd64 31 s.regs = 0#64 by rfl]
  exact ⟨by decide, by decide, by decide, by decide, rfl⟩

theorem save16 {s t : State} (r : Retired (.save 16) s t) :
    t.regs.gpr[16] = (0#39 +++ s.regs.PSTATE.DIT +++ 0#24) ∧
      t.regs.PSTATE.DIT = s.regs.PSTATE.DIT := by
  obtain ⟨hg, hd⟩ := effect r
  refine ⟨?_, hd⟩
  rw [hg]
  simp [Forms.AddSubShift.writeX64, Vector.setIfInBounds]

/-- An intervening call must preserve the saved value in X16. -/
theorem restore16 {s t u v : State} (a : Retired (.save 16) s t)
    (k : u.regs.gpr[16] = t.regs.gpr[16]) (r : Retired (.restore 16) u v) :
    v.regs.PSTATE.DIT = s.regs.PSTATE.DIT := by
  have packed : ∀ b : BitVec 1, BitVec.access (0#39 +++ b +++ 0#24) 24 = b := by decide
  have h : Forms.AddSubShift.rd64 16 u.regs = u.regs.gpr[16] := by
    simp [Forms.AddSubShift.rd64]
  have e : v.regs.PSTATE.DIT = BitVec.access (Forms.AddSubShift.rd64 16 u.regs) 24 :=
    (effect r).1
  rw [e, h, k, (save16 a).1, packed]

end CertiFFI.Card.Rules.Release.TwoRun.Dit
