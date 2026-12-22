/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Outcome.Internal.Outcome
public import CertiFFI.Card.Rules.Release.TwoRun.Dit.Decode
@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Decode.MissingSys
open IsaWitness.Forms.System.Missing11
namespace CertiFFI.Card.Rules.Release.TwoRun.Dit
set_option autoImplicit false
set_option maxRecDepth 8192
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

theorem decode (o : Op) (s : State) (h : Ready o s) (pc : Int)
    {real : Type} [SailReal real] :
    (__DecodeA64 (real := real) pc o.word : SailM Unit) s = .ok () (o.result s) := by
  cases o with
  | save t => exact save t s h pc
  | restore t => exact restore t s h pc
  | setBit b => exact setBit b s h pc
  | flags t => exact flags t s h pc

theorem execute (o : Op) (s : State) (h : Ready o s) {real : Type} [SailReal real] :
    (__DecodeExecute (real := real) .__A64 o.word : SailM Unit) s =
      .ok () (o.result s) := by
  have hd := decode (real := real) o s h s.regs._PC.toNat
  rw [Decode.decodeExecute_eq_of_noSee o.word s h.off (by rw [hd]; trivial)]
  exact hd

theorem skip_frame (ks : List Nat) (s : State) :
    (skipState ks s).events = s.events ∧ (skipState ks s).mem = s.mem ∧
      (skipState ks s).tags = s.tags := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons k ks ih => exact ih (bumpState k s)

theorem quiet (o : Op) (s : State) :
    (o.result s).events = s.events ∧ (o.result s).mem = s.mem ∧
      (o.result s).tags = s.tags := by
  cases o with
  | save _ | setBit _ => exact ⟨rfl, rfl, rfl⟩
  | restore _ | flags _ =>
    dsimp only [Op.result, setDit, setFlags, writes]
    let v := start 702 s
    exact skip_frame ([2897] ++ SysTable.pmuMaskSites v.regs ++ [2898, 2899]) v

theorem noEvents (o : Op) (s : State) : Leak.eventDelta s (o.result s) = [] := by
  simp [Leak.eventDelta, (quiet o s).1]

theorem control (o : Op) (s : State) :
    (o.result s).regs._PC = s.regs._PC ∧
    (o.result s).regs.__BranchTaken = s.regs.__BranchTaken := by
  cases o with
  | save t =>
    simp only [Op.result, Forms.AddSubShift.writeX64]
    split <;> exact ⟨rfl, rfl⟩
  | setBit _ => exact ⟨rfl, rfl⟩
  | restore _ | flags _ =>
    simp only [Op.result, setFlags, setDit, writes, SysTable.Dit.skip_regs]
    exact ⟨rfl, rfl⟩

end CertiFFI.Card.Rules.Release.TwoRun.Dit
