/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Log
public import CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier
public import CertiFFI.Card.Rules.Release.Export.S3RebuildDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImageDefs
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.CloneMov

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Arch.Export.QuietPoll
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open OSWitness.Machine
set_option autoImplicit false
attribute [local instance] D2049.RatCarrier.ratReal D2049.RatCarrier.ratLaws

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
  start : ∃ c acc f, S3Rebuild.Start Rat fullInventory s c acc w f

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

end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
