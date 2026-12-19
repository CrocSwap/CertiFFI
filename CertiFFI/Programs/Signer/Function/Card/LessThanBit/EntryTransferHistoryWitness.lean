/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferRaw
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0EntryWitness
public import OSWitness.Standard.V1Cfg
public import OSWitness.Deploy.V1

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std OSWitness.Contract OSWitness.Machine OSWitness.Standard
open OSWitness.Linux OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK)
set_option autoImplicit false

private theorem single_cycle {O : OSContract} (D : DeploymentConstraints O) (tidOf : Nat → O.Tid)
    (k : O.K) {p t : State} (cycle : SailCycleV42 Rat p t) (start : p.regs.PSTATE.EL = 0#2)
    (finish : t.regs.PSTATE.EL = 0#2) :
    MemLink.SeqRunKFromWith O Rat D tidOf (fun _ _ st => SailCycleV42 Rat st.pre st.post)
      0 p k [⟨0, false, .cycle, p, t⟩] [k, k] := by
  let st : RunStep := ⟨0, false, .cycle, p, t⟩
  have only (i : Nat) (u : RunStep) (pos : [st][i]? = some u) : i = 0 ∧ u = st := by
    cases i with
    | zero => exact ⟨rfl, (Option.some.inj pos).symm⟩
    | succ i => simp at pos
  refine ⟨rfl, rfl, ⟨?_, ?_, ?_, ?_⟩, ⟨st, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro i u h
    obtain ⟨rfl, rfl⟩ := only i u h
    exact ⟨rfl, cycle⟩
  · intro u h
    cases Option.some.inj h
    rfl
  · intro i a b _ h
    have := (only _ b h).1
    omega
  · intro i j a b ha hb lt
    have := (only j b hb).1
    omega
  · intro i u h
    rw [(only _ _ h).2]
  · intro i u _ _ _ _ h kind
    rw [(only _ _ h).2] at kind
    cases kind
  · intro i u l h _ hk
    obtain ⟨rfl, rfl⟩ := only i u h
    exact hk
  · intro i u h _
    rw [(only _ _ h).2]
    exact ⟨start, finish⟩

/-- One actual model instruction occupies the suffix case at index one.
Index zero is its start and index two has no predecessor in this suffix.
This is local occupancy only, with no assertion of D.Executes or a seal. -/
theorem prior_input (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (path : List UInt8) (fp : State → List Buffer)
    (features : ArmFull.Feature → Bool) (runs : RealRun → Prop) :
    ∃ (D : DeploymentConstraints (linuxOS vvar vdso fa)) (x : RealRun) (seq : List RunStep)
        (t : State),
      MemLink.SeqRunKFromWith (linuxOS vvar vdso fa) Rat D id
        (fun _ _ st => SailCycleV42 Rat st.pre st.post) 0 (stK true) (kW 0) seq [kW 0, kW 0] ∧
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
  have run := single_cycle D id (kW 0) cycle startEl el
  obtain ⟨_, _, a, _, _, _, _, _, _, _, _, prev, _⟩ :=
    prior_action (i := 0) (t := t) run view rfl el
  have same : stK true = a := Option.some.inj prev
  exact ⟨D, x, [st], t, run, view, rfl, el, cycle, prev.trans (congrArg some same.symm), rfl⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
