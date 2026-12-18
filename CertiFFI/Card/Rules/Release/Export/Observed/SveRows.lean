/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Observed.Sve
public import IsaWitness.Release.Export.SveV1.JoinV2
public import IsaWitness.Release.Export.SveV1.JoinBI
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Cycle
open CertiFFI.Card.Rules.Std.SveV1
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.SveV1 IsaWitness.Std.Leak
open IsaWitness.Std.Exception.SvcDecode
namespace CertiFFI.Card.Rules.Release.Observed.Sve
open IsaWitness.Release.Observed.Sve
set_option autoImplicit false
public section
variable {s t : State} {w : BitVec 32} {real : Type} [SailReal real]

theorem sailEntry (h : LoadFacts.entryZ s t) (w : BitVec 32) : entryZ s t w := .inl h

theorem sailImmediate : LoadFactsBI dataVATraceV3 := loadFactsBI

theorem immediate : failed true := by
  intro real inst s t w start run ne
  exact sailEntry (sailImmediate.failed real start run ne) w

theorem fromLibc (h : Libc.Transfers) : failed true := by
  intro real inst s t w start run ne
  exact sailEntry (h.load.failed real start run ne) w

theorem fromV2 {tr : VATrace} (h : LoadFactsV2 tr) (imm : Bool) : failed imm := by
  intro real inst s t w start run ne
  exact sailEntry (h.failed real imm start run ne) w

theorem sailBoth (h : TransferSuppliersV2) : LoadFacts.failedV2 := h.failedLoad

theorem both (h : TransferSuppliersV2) (imm : Bool) : failed imm := by
  intro real inst s t w start run ne
  exact sailEntry (sailBoth h real imm start run ne) w

theorem effectBound (h : LoadEffectsBI s t w) : effects dataVATraceV3 s t w := by
  rcases h with ok|⟨trace,ne,z⟩
  · exact .inl ok
  · exact .inr ⟨trace,ne,sailEntry z w⟩

theorem cycleBI (start : TransferStart (loadKey true) s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    effects dataVATraceV3 s t w ∧ (t.regs.PSTATE.EL = EL0 → cycleA64Word s = some w) := by
  have h := loadCycleBI start run
  exact ⟨effectBound h.1,h.2⟩

theorem noData (h : entryZ s t w) (missing : ¬ dataEntry s t w) : LoadFacts.entryZ s t :=
  h.elim id fun b => (missing b.1).elim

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
