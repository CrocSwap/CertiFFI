/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserSveGate
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Terminal
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 500000

theorem accessCases (p : Prog) (s : State) (matched : MatchesChipFull gb10 s.regs) :
    let result := (checkSVE p).run s
    (BodyPath s result ∧ BeforeEntry s result) ∨
      ∃ u, GateFrame s u ∧ result = p.run u := by
  cases framedAccessPath p s (gb10_noSME matched) with
  | normal t same run => exact .inr ⟨t, same, run⟩
  | undef t same run => exact .inl ⟨.undef t same.1 run, .undef t same.1 run⟩
  | vector t same el pos run =>
    exact .inl ⟨.vector t same.1 el pos run, .vector t same.1 el pos run⟩
  | fp t same el pos run =>
    exact .inl ⟨.fp t same.1 el pos run, .fp t same.1 el pos run⟩

theorem bytePath (k : Nat → Prog) (invalid bti : Bool) (s : State)
    (matched : MatchesChipFull gb10 s.regs) :
    let result := (withVL fun vl => gate bti (EodCases.eodW bti
      (if invalid then undefinedBody else checkSVE (k vl)))).run s
    (∃ v, GateFrame s v ∧ BodyPath v result ∧ BeforeEntry v result) ∨
      (invalid = false ∧ ∃ u, GateFrame s u ∧
        result = (k (lengthAt s.regs).toNat).run u) := by
  let v := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
  let p := k (lengthAt s.regs).toNat
  have frame : GateFrame s v := GateFrame.bumps _ _
  have chip : MatchesChipFull gb10 v.regs := frame.1.symm ▸ matched
  have run : (withVL fun vl => gate bti (EodCases.eodW bti
      (if invalid then undefinedBody else checkSVE (k vl)))).run s =
      (gate bti (EodCases.eodW bti (if invalid then undefinedBody else checkSVE p))).run v := by
    cases hs : streaming s.regs <;>
      simp only [withVL, testRegs, IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1.run_test,
        hs, Bool.false_eq_true, ite_false, ite_true,
        IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts.lengthSetup_run,
        IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1.run_peek,
        IsaWitness.Std.BtiStep.bumpsState_regs, v, p]
  dsimp only
  rw [run]
  rcases gateCases (checkSVE p) invalid bti v chip with ⟨ok, eq⟩ | undef | ⟨fault, bad⟩
  · rw [eq]
    rcases accessCases p v chip with stop | ⟨u, same, go⟩
    · exact .inl ⟨v, frame, stop⟩
    · exact .inr ⟨ok, u, frame.trans same, go⟩
  · exact .inl ⟨v, frame, .undef v rfl undef, .undef v rfl undef⟩
  · exact .inl ⟨v, frame, .bti v rfl fault bad, .bti v rfl bad⟩

end CertiFFI.Card.Execution.Std.SveV1
