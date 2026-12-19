/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.BranchProof
import IsaWitness.ModelIface.Step.Export.UserPacEntry
import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Forms.Impl.Forms
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Forms.Impl.Forms.Branch
open IsaWitness.Forms IsaWitness.Release.Instruction.Lanes CertiFFI.Card.Execution.Memory.Lanes
open CertiFFI.Card.Execution.Release.Export.FaultOrderProfile
namespace BranchOrder

theorem link {k : Prog} (h : BranchTail k) : BranchOrder (BL.pushRecord k) :=
  peek fun _ => call (fun _ h => h) fun _ => tail h

theorem direct (imm : BitVec 26) : BranchOrder (BL.program imm) :=
  skip (test (link (BranchTail.directLink imm)) (tail (BranchTail.directLink imm)))

theorem indirect (addr : BitVec 64) : BranchOrder (Indirect.pushThenLink addr) :=
  skip (test (link (BranchTail.indirectLink addr)) (tail (BranchTail.indirectLink addr)))

theorem ret (addr : BitVec 64) (kind : GCSInstruction) :
    BranchOrder (Return.targetCheck addr kind) :=
  skip (test (call (fun _ h => h) fun a =>
      tail (BranchTail.bump (BranchTail.write (BranchTail.ret a))))
    (tail (BranchTail.ret addr)))

theorem auth (kind : PAuth.Kind) (rn rm : BitVec 5) (sp key : Bool) :
    BranchOrder (PAuth.program PAuth.authCall kind rn rm sp key) := by
  unfold PAuth.program PAuth.authenticate
  refine bump (peek fun _ => peek fun _ => call (fun _ h => h) fun a => ?_)
  cases kind
  · exact tail (BranchTail.jump _ _)
  · exact indirect _
  · exact ret _ _

theorem notTaken : BranchOrder Cond.notTaken :=
  test (choice trivial fun _ => call (fun _ h => h) fun _ => tail BranchTail.done)
    (tail BranchTail.done)

theorem conditional (cond : BitVec 4) (imm : BitVec 19) : BranchOrder (Cond.program cond imm) :=
  bump (test (peek fun _ => tail (BranchTail.target _ _ _)) notTaken)

theorem compare (z : Bool) (sf : BitVec 1) (rt : BitVec 5) (imm : BitVec 19) :
    BranchOrder (Compare.program z sf rt imm) :=
  test (peek fun _ => tail (BranchTail.target _ _ _)) notTaken

theorem bitTest (v b : BitVec 1) (n rt : BitVec 5) (imm : BitVec 14) :
    BranchOrder (BitTest.program v b n rt imm) :=
  test (peek fun _ => tail (BranchTail.target _ _ _)) notTaken

theorem bti (b : Bool) (x : BTI.Fields) : BranchOrder (BTI.body b x) :=
  by
    exact quietWrite Syndrome.btypeCompat_disjoint_projection
      (eod b (tail (BranchTail.write BranchTail.done)))

end BranchOrder

def CheckedBranch (fs : List Form) : Prop :=
  ∀ g ∈ fs, ∀ w : FormWitness g, fullInventory g = some w →
    ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, BranchOrder (cs.prog real x)

private theorem branchCons {f : Form} (d : FormData f) {fs : List Form}
    (eq : fullInstance.data f = some d)
    (hOrd : ∀ cs ∈ d.cases, ∀ (real : Type) [SailReal real] x, BranchOrder (cs.prog real x))
    (rest : CheckedBranch fs) : CheckedBranch (f :: fs) := by
  intro g hg w hw
  rcases List.mem_cons.mp hg with rfl | tail
  · unfold fullInventory IsaWitness.Forms.Api.Instance.inventory at hw
    split at hw
    · rename_i d' hd
      cases Option.some.inj (hd.symm.trans eq)
      cases hw
      exact hOrd
    contradiction
  exact rest g tail w hw

open BranchOrder

theorem checkedBranch : CheckedBranch formsBranch := by
  refine
    branchCons B.data rfl ?_ <|
    branchCons BL.data rfl ?_ <|
    branchCons BLR.data rfl ?_ <|
    branchCons BR.data rfl ?_ <|
    branchCons RET.data rfl ?_ <|
    branchCons BCond.data rfl ?_ <|
    branchCons CBNZ.data rfl ?_ <|
    branchCons CBZ.data rfl ?_ <|
    branchCons TBNZ.data rfl ?_ <|
    branchCons TBZ.data rfl ?_ <|
    branchCons BCCond.data rfl ?_ <|
    branchCons GCSB.data rfl ?_ <|
    branchCons BTI.data rfl ?_ <|
    branchCons DRPS.data rfl ?_ <|
    branchCons ERET.data rfl ?_ <|
    branchCons ERETA.data rfl ?_ <|
    branchCons BLRA.data rfl ?_ <|
    branchCons BRA.data rfl ?_ <|
    branchCons RETA.data rfl ?_ <|
    fun _ h => nomatch h
  · refine BranchOrder.cases B.exec B.form.seeIndex [] ?_
    exact fun _ => peek fun _ => tail (BranchTail.target _ _ _)
  · refine BranchOrder.cases BL.exec BL.form.seeIndex [] ?_
    exact fun _ => direct _
  · refine BranchOrder.cases BLR.exec BLR.form.seeIndex [4005] ?_
    exact fun _ => bump (peek indirect)
  · refine BranchOrder.cases BR.exec BR.form.seeIndex [4007] ?_
    exact fun _ => bump (peek fun _ => tail (BranchTail.jump _ _))
  · refine BranchOrder.cases RET.exec RET.form.seeIndex [4009] ?_
    exact fun _ => bump (peek fun _ => ret _ _)
  · refine BranchOrder.cases BCond.exec BCond.form.seeIndex [] ?_
    exact fun _ => conditional _ _
  · refine BranchOrder.cases CBNZ.exec CBNZ.form.seeIndex [] ?_
    exact fun _ => compare _ _ _ _
  · refine BranchOrder.cases CBZ.exec CBZ.form.seeIndex [] ?_
    exact fun _ => compare _ _ _ _
  · refine BranchOrder.cases TBNZ.exec TBNZ.form.seeIndex [] ?_
    exact fun _ => bitTest _ _ _ _ _
  · refine BranchOrder.cases TBZ.exec TBZ.form.seeIndex [] ?_
    exact fun _ => bitTest _ _ _ _ _
  · refine BranchOrder.eodCases BCCond.body BCCond.form.seeIndex [] ?_
    exact fun b _ => test (eod b (conditional _ _)) (eod b fail)
  · refine BranchOrder.eodCases GCSB.body GCSB.form.seeIndex [4017] ?_
    exact fun b _ => test (eod b (tail BranchTail.done)) (eod b stop)
  · refine BranchOrder.eodCases BTI.body BTI.form.seeIndex [4011] ?_
    exact fun b x => bti b x
  · refine BranchOrder.eodCases DRPS.body DRPS.form.seeIndex [] ?_
    exact fun b _ => eod b fail
  · refine BranchOrder.eodCases ERET.body ERET.form.seeIndex [] ?_
    exact fun b _ => eod b fail
  · refine BranchOrder.eodCases ERETA.body ERETA.form.seeIndex [] ?_
    exact fun b _ => eod b fail
  · refine BranchOrder.eodCases (BLRA.body (BLRA.executeProg PAuth.authCall))
      BLRA.form.seeIndex [4006] ?_
    exact fun b _ => test (eod b (auth _ _ _ _ _)) (eod b fail)
  · refine BranchOrder.eodCases (BRA.body (BRA.executeProg PAuth.authCall))
      BRA.form.seeIndex [4008] ?_
    exact fun b _ => test (eod b (auth _ _ _ _ _)) (eod b fail)
  · refine BranchOrder.eodCases (RETA.body (RETA.executeProg PAuth.authCall))
      RETA.form.seeIndex [4010] ?_
    exact fun b _ => test (eod b (auth _ _ _ _ _)) (eod b fail)
end CertiFFI.Card.Execution.Release.Export.Faults
