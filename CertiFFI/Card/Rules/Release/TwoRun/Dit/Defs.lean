/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.Dit
public import IsaWitness.Release.Export.InstructionFacts.MissingSysStep
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CoreFrame
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.DecodeNoErr
public import IsaWitness.ModelIface.Step.Export.SveV1.P.Decode
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
/-! D2507. Exact decode states for EL0 DIT access and MSR NZCV. -/
@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.System.Missing11
namespace CertiFFI.Card.Rules.Release.TwoRun.Dit
open IsaWitness.Release.TwoRun
set_option autoImplicit false

inductive Op where
  | save (rt : BitVec 5)
  | restore (rt : BitVec 5)
  | setBit (b : BitVec 1)
  | flags (rt : BitVec 5)

def Op.word : Op → BitVec 32
  | .save t => Mrs.encode ⟨1, 3, 4, 2, 5, t⟩
  | .restore t => Msr.encode ⟨1, 3, 4, 2, 5, t⟩
  | .setBit b => MsrImmediate.rawEncode ⟨3, b.zeroExtend 4, 2⟩
  | .flags t => Msr.encode ⟨1, 3, 4, 2, 0, t⟩

def Op.form : Op → Form
  | .save _ => Mrs.form
  | .restore _ | .flags _ => Msr.form
  | .setBit _ => MsrImmediate.form

structure Ready (o : Op) (s : State) : Prop where
  user : Debug.UserCtx s
  off : Debug.Off s
  ready : UserReady o.form s
  btype : s.regs.PSTATE.BTYPE = 0#2
  tme : featureAt s.regs .FEAT_TME = false
  dit : featureAt s.regs .FEAT_DIT = true

def start (n : Int) (s : State) : State := { s with regs := Register.SEE.set n s.regs }

def writes (s : State) : State :=
  skipState ([2897] ++ SysTable.pmuMaskSites s.regs ++ [2898, 2899]) s

def setDit (s : State) (b : BitVec 1) : State :=
  { s with regs := { s.regs with PSTATE := { s.regs.PSTATE with DIT := b } } }

def bit24 (x : BitVec 64) : BitVec 1 :=
  BitVec.setWidth 1 (BitVec.join1 [BitVec.access x 24])

def setFlags (s : State) (x : BitVec 64) : State :=
  let bits := Sail.BitVec.extractLsb x 31 28
  { s with regs := { s.regs with PSTATE := { s.regs.PSTATE with
      N := Sail.BitVec.extractLsb bits 3 3
      Z := Sail.BitVec.extractLsb bits 2 2
      C := Sail.BitVec.extractLsb bits 1 1
      V := Sail.BitVec.extractLsb bits 0 0 } } }

def Op.result (o : Op) (s : State) : State :=
  match o with
  | .save t =>
    let v := start 701 s
    { skipState [2895, 2896] v with
      regs := Forms.AddSubShift.writeX64 t (0#39 +++ s.regs.PSTATE.DIT +++ 0#24) v.regs }
  | .restore t =>
    let v := writes (start 702 s)
    setDit v (bit24 (Forms.AddSubShift.rd64 t v.regs))
  | .setBit b => setDit (skipState [4662, 4663] (start 703 s)) b
  | .flags t =>
    let v := writes (start 702 s)
    setFlags v (Forms.AddSubShift.rd64 t v.regs)
end CertiFFI.Card.Rules.Release.TwoRun.Dit
