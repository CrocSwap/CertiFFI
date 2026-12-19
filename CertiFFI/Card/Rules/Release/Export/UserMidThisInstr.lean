/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.CycleStmt
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Export.InstructionData.Shims
import IsaWitness.ModelIface.Step.Export.UserMidThisInstr
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Arch.Export.Pmu

public section
/-! [X] `userMid` leaves `__ThisInstr` = the fetched opcode (sve-byte, card v2 BTI sites:
`EndOfInstructionPost.btypeUpdate` reads it). Closed form of
`Export.UserMidThisInstr.userMid_thisInstr`: `ForArch` and `Off.Pmu.Facts` closed,
`StepFacts` an instance argument (as in `CT.V1`). -/
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.UserMidThisInstr
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView

theorem userMid_thisInstr [IsaWitness.ModelIface.Step.StepFacts]
    (sF : State) (enc : __InstrEnc) (opcode : BitVec 32)
    (hCF : CycleExecReady sF) {sX : State} (h : userMid enc opcode sF = .ok () sX) :
    Register.__ThisInstr.get sX.regs = opcode :=
  IsaWitness.Export.UserMidThisInstr.userMid_thisInstr sF enc opcode hCF h

end CertiFFI.Card.Rules.Release.Export.UserMidThisInstr
