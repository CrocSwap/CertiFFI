/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Observed.SveRows
public import IsaWitness.Release.Export.Observed.Sve
public import IsaWitness.Chip.Interface.SveV1.LV2
public import IsaWitness.Release.Export.SveV1.JoinBI
public import IsaWitness.Release.Export.SveV1.L.Cycle
open IsaWitness.Release.Observed.Sve (sailEntry sailImmediate)
open IsaWitness.Std.SveV1 (LoadEffectsBI loadCycleBI loadFactsBI)
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.SveV1 IsaWitness.Std.Leak
open IsaWitness.Std.Exception.SvcDecode
namespace CertiFFI.Card.Rules.Release.Observed.Sve
open IsaWitness.Release.Observed.Sve
set_option autoImplicit false
public section
variable {s t : State} {w : BitVec 32} {real : Type} [SailReal real]

theorem immediate : failed true := by
  intro real inst s t w start run ne
  exact sailEntry (sailImmediate.failed real start run ne) w

theorem observed (zt : Fin 32) (a : Fin 32 → BitVec 2048) : banks zt a a :=
  fun _ => ⟨fun _ => rfl, .inl rfl⟩

theorem arbitrary (zt : Fin 32) (a : Fin 32 → BitVec 2048) (v : BitVec 128) :
    let b := fun j => if j = zt then v.zeroExtend 2048 else a j
    banks zt a b ∧ (b zt).extractLsb' 0 128 = v := by
  dsimp only
  constructor
  · intro j
    by_cases eq : j = zt
    · subst j
      simp only [ite_true]
      refine ⟨fun h => (h rfl).elim,.inr ?_⟩
      rw [BitVec.zeroExtend_eq_setWidth,BitVec.extractLsb'_setWidth_of_le (by decide)]
      ext i hi
      simp [BitVec.getLsbD_of_ge]
    · simp [eq]
  · simp only [ite_true]
    rw [BitVec.zeroExtend_eq_setWidth,BitVec.extractLsb'_setWidth_of_le (by decide)]
    ext i hi
    simp

end
end CertiFFI.Card.Rules.Release.Observed.Sve
