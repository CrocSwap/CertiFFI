/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveBytePath
public import CertiFFI.Card.Execution.Release.Export.SveControls
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open IsaWitness.ModelIface.ModelFacts.Model
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 18000

theorem byteNormal (k : Nat → Prog) (invalid bti : Bool) (s : State)
    (matched : MatchesChipFull gb10 s.regs) {z : State}
    (ok : (withVL fun vl => gate bti (EodCases.eodW bti
      (if invalid then undefinedBody else checkSVE (k vl)))).run s = .ok () z) :
    invalid = false ∧ ∃ u, GateFrame s u ∧
      (k (lengthAt s.regs).toNat).run u = .ok () z := by
  let v := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
  let p := k (lengthAt s.regs).toNat
  have frame : GateFrame s v := GateFrame.bumps _ _
  have chip : MatchesChipFull gb10 v.regs := frame.1.symm ▸ matched
  have run : (gate bti (EodCases.eodW bti
      (if invalid then undefinedBody else checkSVE p))).run v = .ok () z := by
    cases hs : streaming s.regs <;>
      simpa only [v, p, withVL, testRegs, Run.Facts.Part1.run_test, hs, Bool.false_eq_true,
        ite_false, ite_true,
        IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts.lengthSetup_run,
        Run.Facts.Part1.run_peek, IsaWitness.Std.BtiStep.bumpsState_regs] using ok
  rcases gateCases (checkSVE p) invalid bti v chip with ⟨good, eq⟩ | undef | ⟨_, bad⟩
  · rw [eq] at run
    refine ⟨good, ?_⟩
    cases framedAccessPath p v (gb10_noSME chip) with
    | normal t same ran => exact ⟨t, frame.trans same, ran.symm.trans run⟩
    | undef _ _ ran => rw [ran] at run; cases run
    | vector t _ el _ ran =>
      obtain ⟨_, _, err⟩ := ae_sveTrap_u el t
      rw [ran, err] at run
      cases run
    | fp t _ el _ ran =>
      obtain ⟨_, _, err⟩ := ae_fpTrap_u el t
      rw [ran, SimdAccess.Facts.fpTrap_result, err] at run
      cases run
  · rw [undef] at run
    cases run
  · obtain ⟨_, _, err⟩ := (AlwaysErr.Facts.ae_bte (pcBits v)).err v
    rw [bad, err] at run
    cases run

end CertiFFI.Card.Execution.Std.SveV1
