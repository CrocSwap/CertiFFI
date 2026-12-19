/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferHistory
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0EntryWitness
public import OSWitness.Standard.V1Cfg
public import OSWitness.Deploy.V1

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std OSWitness.Contract OSWitness.Machine OSWitness.Standard
open OSWitness.Linux OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK)
set_option autoImplicit false

/-- One actual model instruction occupies the suffix case at index one.
Index zero is its start and index two has no predecessor in this suffix.
This is local occupancy only, with no assertion of D.Executes or a seal. -/
theorem prior_input (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (path : List UInt8) (fp : State → List Buffer)
    (features : ArmFull.Feature → Bool) (runs : RealRun → Prop) :
    ∃ (D : DeploymentConstraints (linuxOS vvar vdso fa)) (x : RealRun) (seq : List RunStep)
        (t : State),
      SuffixViewAt (linuxOS vvar vdso fa) Rat D id 0 x (stK true) (kW 0) seq
        [kW 0, kW 0] [kW 0, kW 0] ∧
      sufPrev 0 (stK true) seq 1 = some t ∧ t.regs.PSTATE.EL = 0#2 ∧
      SailCycleV42 Rat (stK true) t ∧
      sufPrev 0 (stK true) seq 0 = some (stK true) ∧
      sufPrev 0 (stK true) seq 2 = none := by
  obtain ⟨t, _, cycle, el, _⟩ := CT0EntryWitness.first_sail_encoding
  have startEl : (stK true).regs.PSTATE.EL = 0#2 := by decide +kernel
  let D := V1.v1Deploy (linuxOS vvar vdso fa) path fp (V1Cfg.gb10Chip features)
    (V1Cfg.gb10Chip_agree features _)
    (fun _ _ _ hR hQ hC hE => V1Cfg.v1Maintains hR hQ hC hE) runs
  let st : RunStep := ⟨0, false, .cycle, stK true, t⟩
  let x : RealRun := ⟨(stK true).mem, fun n => if n = 0 then some (stK true) else none,
    fun n => if n = 0 then [t] else [], (linuxOS vvar vdso fa).Output (kW 0)⟩
  have view : SuffixViewAt (linuxOS vvar vdso fa) Rat D id 0 x (stK true) (kW 0) [st]
      [kW 0, kW 0] [kW 0, kW 0] := by
    refine ⟨⟨[], rfl⟩, rfl, rfl, rfl, ?_, ?_,
      kW 0, t, kW 0, t, rfl, rfl, .done ⟨rfl, rfl⟩, rfl⟩
    · intro i b pos
      change [t][i]? = some b at pos
      cases i with
      | zero =>
        cases Option.some.inj pos
        exact ⟨0, st, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | succ i => simp at pos
    · intro i a b ka kb ha hb hka hkb
      change [t][i]? = some b at hb
      cases i with
      | succ i => simp at hb
      | zero =>
        cases Option.some.inj ha
        cases Option.some.inj hb
        cases Option.some.inj hka
        cases Option.some.inj hkb
        exact ⟨kW 0, stK true, .done ⟨rfl, rfl⟩, .inl ⟨rfl, rfl, rfl,
          0, st, ⟨by decide, fun m _ h lt => by omega⟩, rfl, rfl, rfl, rfl⟩,
          .inl ⟨cycle, startEl, el, rfl⟩⟩
  obtain ⟨a, _, _, _, _, prev, _⟩ := prior_cases (j := 0) (t := t) view rfl el
  have same : stK true = a := Option.some.inj prev
  exact ⟨D, x, [st], t, view, rfl, el, cycle, prev.trans (congrArg some same.symm), rfl⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
