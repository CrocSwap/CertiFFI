/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Outcome
public import IsaWitness.ModelIface.Decode.Export.SveV1.P.CntbExec
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Step.Export.S3DataAbort

public section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView IsaWitness.Forms.Impl.Forms.Sve
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open IsaWitness.ModelIface.Decode.FormsStep.SveCntb (executeCount executeCount_eq)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

theorem cntbCheckExit (x : Cntb.Fields) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    RegisterExit ((checkSVE (Cntb.finish x.imm4 x.pattern x.rd)).run s) := by
  haveI := stepSupplier
  exact bodyExit phase (executionFrame cfg encoding matched)
    (checkPath s s rfl _ phase (gb10_noSME matched) (cntbReturns _ _ _))

theorem cntbRawExit (x : Cntb.Fields) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    RegisterExit (executeCount x.imm4 x.pattern x.rd s) := by
  rw [executeCount_eq _ _ _ s cfg (gb10_sve matched)]
  exact cntbCheckExit x s cfg phase encoding matched

theorem cntbExit (x : Cntb.Fields) (b : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    RegisterExit ((IsaWitness.Forms.Impl.Forms.Sve.Cntb.body b x).run s) :=
  bodyExit phase (executionFrame cfg encoding matched) (cntbPath x b s phase matched)

theorem dupExit (x : Dup.Fields) (b : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    RegisterExit ((IsaWitness.Forms.Impl.Forms.Sve.Dup.body b x).run s) :=
  bodyExit phase (executionFrame cfg encoding matched) (dupPath x b s phase matched)

theorem ptrueExit (x : Ptrue.Fields) (b : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    RegisterExit ((IsaWitness.Forms.Impl.Forms.Sve.Ptrue.body b x).run s) :=
  bodyExit phase (executionFrame cfg encoding matched) (ptruePath x b s phase matched)

theorem whileloExit (x : Whilelo.Fields) (b : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    RegisterExit ((IsaWitness.Forms.Impl.Forms.Sve.Whilelo.body b x).run s) :=
  bodyExit phase (executionFrame cfg encoding matched) (whileloPath x b s phase matched)

end CertiFFI.Card.Rules.Std.SveV1
