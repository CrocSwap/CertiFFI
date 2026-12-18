/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.JoinBI
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Cycle
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Cycle
public import CertiFFI.Card.Execution.Release.Export.SveCycleTrace
public import IsaWitness.Cycle.Export.SveV1.MBI

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1.Libc
open IsaWitness.Std.SveV1.Libc
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView Leak
open IsaWitness.Chip IsaWitness.Chip.GB10 Exception.SvcDecode
open IsaWitness.Forms.Impl.Forms.Sve (bytePrograms)
set_option autoImplicit false

theorem transfers : Transfers :=
  ⟨loadFactsBI, storeFactsBI, loadTraceFactsBI, storeTraceFactsBI⟩

variable {real : Type} [SailReal real] {s t : State} {w : BitVec 32} {k : DeltaKey}
  {c : Translate.Cfg} {acc : AccessDescriptor}

theorem retire (site : Site w k)
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      ∃ drawn f x u v, ReachExec s f x drawn w ∧ WordResult (inventory bytePrograms k) w x ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .ok () u ∧
        retireEvent u = .ok () v ∧ userEnd v = .ok () t :=
  selectedRetire H matched aligned view (selectIff.mp (selectedAt site)).1 run user

theorem trace (site : Site w k)
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    let tr := dataVATraceV3 (t.events.extract s.events.size t.events.size).toList
    tr.length ≤ 16 ∧
    (∀ row ∈ tr, ∃ va wr, row = (some va, 1, wr) ∧
      (if wr then k = .st1bBi else k = .ld1bBi)) ∧
    (t.regs.PSTATE.EL ≠ EL0 → tr.length < 16) ∧
    (tr.length = 16 → t.regs.PSTATE.EL = EL0 ∧ cycleA64Word s = some w ∧
      t.regs._PC = s.regs._PC + 4#64 ∧
      ∃ drawn f x u v, ReachExec s f x drawn w ∧ WordResult (inventory bytePrograms k) w x ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .ok () u ∧
        retireEvent u = .ok () v ∧ userEnd v = .ok () t) := by
  have start : TransferStart k s w :=
    ⟨⟨c, acc, H⟩, matched, aligned, view, host, wb, (selectIff.mp (selectedAt site)).1⟩
  have rows := byteRowsBI sveCycleTraceFacts transfers.load transfers.readFault
    transfers.store transfers.writeFault (liveKey site) start run
  have full := fullTraceRetiresBI sveCycleTraceFacts transfers.readFault transfers.writeFault
    (liveKey site) start run
  refine ⟨rows.1, rows.2, full.1, fun eq => ?_⟩
  have user := (full.2 eq).1
  exact ⟨user, retire site H matched aligned view run user⟩

end CertiFFI.Card.Rules.Std.SveV1.Libc
