/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Pattern
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Retired
public import CertiFFI.Card.Rules.Release.Export.SveV1.C.Pattern.Memory
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Cycle
public import CertiFFI.Card.Execution.Release.Export.SveCycleTrace
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Rows
public import IsaWitness.Cycle.Export.SveV1.MBI

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Leak CertiFFI.Card.Execution.Std.Leak Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 20000

variable {real : Type} [SailReal real] {s t : State} {w : BitVec 32}
  (key : {k : DeltaKey // k = .cntb ∨ k = .whilelo ∨ k = .ld1bBi ∨ k = .st1bBi})
  (start : TransferStart key.val s w)
  (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
include start ok

theorem liveDirection {va : Option Nat} {size : Nat} {wr : Bool}
    (seen : (va, size, wr) ∈ dataVATraceV3 (eventDelta s t)) :
    key.val = (if wr then DeltaKey.st1bBi else DeltaKey.ld1bBi) ∧
    t.regs.gpr = s.regs.gpr ∧ (t.regs.PSTATE.EL = EL0 → t.regs._PC = s.regs._PC + 4#64) := by
  obtain ⟨_, byte⟩ := byteRowsBI sveCycleTraceFacts loadFactsBI loadTraceFactsBI
    storeFactsBI storeTraceFactsBI key.property start ok
  obtain ⟨_, dir, eq, which⟩ := byte _ seen
  have same : wr = dir := congrArg (fun row => row.2.2) eq
  subst dir
  have selected : key.val = (if wr then DeltaKey.st1bBi else DeltaKey.ld1bBi) := by
    cases wr <;> exact which
  refine ⟨selected, ?_, fun user => (sveCycleTraceFacts.retire real start ok user).2.1⟩
  obtain ⟨c, acc, H⟩ := start.fetch
  by_cases user : t.regs.PSTATE.EL = EL0
  · have hit := start.hit
    rw [selected] at hit
    cases wr
    · exact (loadPatternCycleBI H start.matched start.aligned start.view hit ok user).2.2.1
    · exact (storeBiRetired H start.matched start.aligned start.view hit ok user).1
  · have word := (dataObserved sveCycleTraceFacts sveCycleFacts start ok
      (List.ne_nil_of_mem seen)).1
    exact (Pattern.exceptionFrame (k := key.val) H start.matched start.hit ok word user).1

end CertiFFI.Card.Execution.Std.SveV1
