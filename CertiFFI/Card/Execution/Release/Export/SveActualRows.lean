/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.SveV1.MBI
public import CertiFFI.Card.Execution.Release.Export.SveCycleTrace
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Cycle
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Cycle

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Exception.SvcDecode Leak
set_option autoImplicit false

variable {s t : State} {w : BitVec 32} {real : Type} [SailReal real] {k : DeltaKey}

theorem actualFullTraceRetiresBI
    (live : k = .cntb ∨ k = .whilelo ∨ k = .ld1bBi ∨ k = .st1bBi)
    (start : TransferStart k s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    let n := (dataVATraceV3 (t.events.extract s.events.size t.events.size).toList).length
    (t.regs.PSTATE.EL ≠ EL0 → n < 16) ∧
    (n = 16 → t.regs.PSTATE.EL = EL0 ∧ cycleA64Word s = some w ∧
      t.regs._PC = s.regs._PC + 4#64 ∧
      ∃ drawn f x u v, ReachExec s f x drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .ok () u ∧
        retireEvent u = .ok () v ∧ userEnd v = .ok () t) :=
  fullTraceRetiresBI sveCycleTraceFacts loadTraceFactsBI storeTraceFactsBI
    live start run

theorem actualLoadCountBI
    (start : TransferStart (loadKey true) s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    (dataVATraceV3 (t.events.extract s.events.size t.events.size).toList).length =
      (planOf s w false true).lanes.length :=
  loadCountBI loadFactsBI
    start run user

theorem actualStoreCountBI
    (start : TransferStart (storeKey true) s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    (dataVATraceV3 (t.events.extract s.events.size t.events.size).toList).length =
      (planOf s w true true).lanes.length :=
  storeCountBI storeFactsBI
    start run user

theorem actualByteRowsBI
    (live : k = .cntb ∨ k = .whilelo ∨ k = .ld1bBi ∨ k = .st1bBi)
    (start : TransferStart k s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    let tr := dataVATraceV3 (t.events.extract s.events.size t.events.size).toList
    tr.length ≤ 16 ∧ ∀ row ∈ tr, ∃ va wr, row = (some va, 1, wr) ∧
      (if wr then k = .st1bBi else k = .ld1bBi) :=
  byteRowsBI sveCycleTraceFacts loadFactsBI loadTraceFactsBI storeFactsBI storeTraceFactsBI
    live start run

end CertiFFI.Card.Execution.Std.SveV1
