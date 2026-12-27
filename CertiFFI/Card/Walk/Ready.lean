/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Log
public import CertiFFI.Card.Bridge.Sail.AbstractRealRat
public import CertiFFI.Card.Rules.Release.Export.S3RebuildDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImageDefs
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart
public import CertiFFI.Card.Rules.Release.Export.CardProgress
public import CertiFFI.Card.Rules.Release.Export.KitL1Step
public import CertiFFI.Card.Rules.Release.Export.KitL1Arm
public import CertiFFI.Card.Rules.Release.Export.SvebStepHyps
public import CertiFFI.Card.Rules.Release.Export.SvebNextCfg
public import IsaWitness.Release.Export.SvebReachFrame
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
public import CertiFFI.Card.Rules.Release.Export.CanonDraws

@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Arch.Export.QuietPoll
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open OSWitness.Machine
set_option autoImplicit false

/-- Common cycle-start conditions. Incoming BTYPE belongs to each site's
BTI check, since an indirect branch can leave it nonzero. -/
structure Ready (s : State) (pc : BitVec 64) (w : BitVec 32) : Prop where
  atPC : s.regs._PC = pc
  el : s.regs.PSTATE.EL = 0#2
  quiet : QuietPend s.regs
  next : Register.BTypeNext.get (seeReset s).regs = 0#2
  aligned : pc.toNat % 4 = 0
  code : ∃ b0 b1 b2 b3, codeWord b0 b1 b2 b3 = w ∧ CodeAtPC (seeReset s) pc b0 b1 b2 b3
  backed : ∀ i < 4, Step.FetchBacked (seeReset s) (pc + BitVec.ofNat 64 i)
  start : ∃ c acc f, IsaWitness.Release.Export.S3Rebuild.Start Rat fullInventory s c acc w f

/-- The path records each source state and its actual successful EL0 successor.
Each adjacent pair shares the same intermediate state. -/
inductive Steps : State → List State → State → Prop where
  | nil (s) : Steps s [] s
  | cons {s t u tail} (cycle : SailCycleV42 Rat s t) (el : t.regs.PSTATE.EL = 0#2)
      (log : Logged s t) (rest : Steps t tail u) : Steps s (s :: tail) u

theorem Steps.append {s t u xs ys} (h : Steps s xs t) (k : Steps t ys u) :
    Steps s (xs ++ ys) u := by
  induction h with
  | nil => exact k
  | cons c e l _ ih => exact .cons c e l (ih k)

end CertiFFI.Card.Walk
end
