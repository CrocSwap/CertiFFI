/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.Dit.Effect
public import CertiFFI.Card.Rules.Release.TwoRun.Dit.End
@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model
namespace CertiFFI.Card.Rules.Release.TwoRun.Dit
set_option autoImplicit false

theorem bit24_eq (x : BitVec 64) : bit24 x = BitVec.access x 24 :=
  (by decide : ∀ b : BitVec 1, BitVec.setWidth 1 (BitVec.join1 [b]) = b) _

theorem effect {o : Op} {s t : State} (r : Retired o s t) : Effect o s t := by
  cases o with
  | save d =>
    simp only [Effect, r.gpr, r.dit, Op.result, Forms.AddSubShift.writeX64]
    split <;> exact ⟨rfl, rfl⟩
  | restore d =>
    simp only [Effect, r.gpr, r.dit, Op.result, setDit, writes, SysTable.Dit.skip_regs]
    exact ⟨bit24_eq _, rfl⟩
  | setBit b => exact ⟨r.dit, r.gpr⟩
  | flags d =>
    obtain ⟨n, z, c, v⟩ := r.flags
    simp only [Effect, r.gpr, r.dit, n, z, c, v, Op.result, setFlags, writes,
      SysTable.Dit.skip_regs]
    exact ⟨rfl, rfl, SysTable.Dit.topBits (Forms.AddSubShift.rd64 d s.regs)⟩

theorem step (real : Type) [SailReal real] (o : Op) (s : State)
    (h : Ready o s) (e : EndReady s) : Runs real o s := by
  obtain ⟨t, r⟩ := retire o s h e
  exact ⟨execute o s h, t, r, effect r⟩

end CertiFFI.Card.Rules.Release.TwoRun.Dit
