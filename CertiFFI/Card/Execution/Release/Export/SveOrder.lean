/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FaultVectorKit

open IsaWitness.Release.Export.Faults (CheckedFaults FaultOrder)
open IsaWitness.Release.Export.Faults.FaultOrder (call choice closed done fail write)
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

namespace FaultOrder

theorem sveEnter (kind : Exception) (code : BitVec 25) (target : BitVec 2) :
    FaultOrder (Impl.SveAccess.enterTrap kind code target) := by
  unfold Impl.SveAccess.enterTrap
  exact choice fun _ => choice fun _ => choice fun _ =>
    call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => done

theorem fpTrap (target : BitVec 2) : FaultOrder (Impl.SimdAccess.fpTrap target) := by
  unfold Impl.SimdAccess.fpTrap
  exact call (fun _ h => h) (fun _ => trivial) fun _ => done

theorem route (kind : Exception) (code : BitVec 25) (el : BitVec 2) :
    FaultOrder (Impl.SveAccess.routeTrap kind code el) := by
  unfold Impl.SveAccess.routeTrap
  split
  · apply askEL2 closed
    intro enabled
    split
    · exact closed.test (sveEnter _ _ _) (sveEnter _ _ _)
    · exact sveEnter _ _ _
  · exact sveEnter _ _ _

theorem vectorTrap (stream : Bool) (el : BitVec 2) :
    FaultOrder (Impl.SveAccess.vectorTrap stream el) := by
  cases stream <;> exact route _ _ _

theorem vectorEL3 (stream : Bool) {p : Prog} (h : FaultOrder p) :
    FaultOrder (Impl.SveAccess.checkVectorEL3 stream p) := by
  cases stream
  · exact closed.test (closed.test fail (vectorTrap false EL3)) (checkEL3 closed h fpTrap fail)
  · exact closed.test (vectorTrap true EL3) (closed.test (fpTrap _) h)

theorem vectorEL2 (stream : Bool) {p : Prog} (h : FaultOrder p) :
    FaultOrder (Impl.SveAccess.checkVectorEL2 stream p) := by
  have rest := vectorEL3 stream h
  apply askEL2 closed
  intro enabled
  cases enabled
  · exact rest
  · exact closed.test (vectorTrap stream _)
      (closed.test (closed.test (fpTrap _) rest) (closed.test (fpTrap _) rest))

theorem mode (stream : Bool) {p : Prog} (h : FaultOrder p) :
    FaultOrder (Impl.SveAccess.checkVectorMode stream p) := by
  have rest := vectorEL2 stream h
  apply closed.bump
  apply askHost closed
  intro host
  cases host
  · exact closed.test (vectorTrap stream _) (closed.test (fpTrap _) rest)
  · exact rest

theorem checkSVE {p : Prog} (h : FaultOrder p) : FaultOrder (Impl.SveAccess.checkSVE p) :=
  closed.test (mode true h)
    (closed.test (mode true (route .Exception_SMEAccessTrap 2#25 EL1)) (mode false h))

theorem cntdFinish (imm4 : BitVec 4) (pattern rd : BitVec 5) :
    FaultOrder (SveCount.finish imm4 pattern rd) := by
  have last : FaultOrder (Impl.GprResult.prog [1743] rd (SveCount.countValue imm4 pattern)) := by
    unfold Impl.GprResult.prog
    exact closed.bumps _ write
  unfold SveCount.finish
  exact closed.test (SimdControlFacts.lengthSetup closed true last)
    (SimdControlFacts.lengthSetup closed false last)

end FaultOrder

theorem checkedCntd : CheckedFaults [Sve.Cntd.form] := by
  refine CertiFFI.Card.Execution.Release.Export.Faults.CheckedFaults.of_data Sve.Cntd.data rfl ?_ IsaWitness.Release.Export.Faults.CheckedFaults.nil
  refine ⟨by decide +kernel, CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodCases Sve.Cntd.body _ [] ?_⟩
  intro b x
  exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test
    (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW b (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.checkSVE (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.cntdFinish _ _ _)))
    (CertiFFI.Card.Execution.Release.Export.Faults.FaultOrder.eodW b IsaWitness.Release.Export.Faults.FaultOrder.fail)

end CertiFFI.Card.Execution.Release.Export.Faults
