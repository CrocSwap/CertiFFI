/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.SysWide
public import CertiFFI.Card.Execution.Release.Export.Retry
import IsaWitness.Release.Export.UserReadAlignProjection
import IsaWitness.Cycle.Export.UserCallBacking
import IsaWitness.Cycle.Export.S3
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags

open IsaWitness.Release.Export.Proof.Effects (TakenRegs)
public section
open IsaWitness.Release
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3SysCallsSub
open IsaWitness.ModelIface.Step.S3Zva IsaWitness.Cycle.Proof.S3V2.DcClosed
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry IsaWitness.Release.Instruction.Syndrome

namespace CertiFFI.Card.Execution.Release.Export.SysErrorCalls
set_option autoImplicit false
set_option maxHeartbeats 800000
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

private theorem reachInv : S3V2F.reachExec_execInv fullInventory :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.reachExec_execInv

private theorem kit : DcKit fullInventory := IsaWitness.Export.S3Dc.dcKit reachInv
attribute [local instance] kit

private theorem zeroTranslate {W : Footprint} {x : State} (ram : DataMemoryBacked x)
    (Iw E : State → Prop) : DcZeroTrContract W x Iw E := by
  intro acc va size u hu desc
  obtain ⟨c, scope, _⟩ := dcZero_scope_backed (canon := fullInventory) ram hu va acc desc
  have out := dcTranslateOutcome_cache (canon := fullInventory) hu scope size
  refine ⟨out.1, ?_⟩
  obtain ⟨ad, t, run, _⟩ :=
    IsaWitness.ModelIface.Arch.S3DcTranslate.Facts.translateAddress_cache scope size
  rw [run]
  intro _ _ h
  cases h

theorem zvaStep {W : Footprint} {x : State} {Iw E : State → Prop}
    (ram : DataMemoryBacked x) (mte : featureAt x.regs .FEAT_MTE2 = false)
    (block : ∀ v, ExecInvW W x v → ZeroBlockWellFormed v.regs)
    (trap : Trap024OK W x E)
    (abort : ∀ v, ExecInvW W x v → ∀ t, CycleEpilogueReady t → projRegs t = projRegs v → E t)
    (el a : BitVec 2) (b : BitVec 3) (c : BitVec 4) (e : BitVec 3) (d : BitVec 4)
    (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    Ps W x Iw E (DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el a b c e d t) := by
  intro u hu
  refine IsaWitness.ModelIface.Step.Export.S3Zva.facts.zva_leaf ram mte block ?_
    (fun v target hv route => trap v target 24 hv (.inr rfl) route) (zeroTranslate ram Iw E)
    (zvaStoreFrame_of_gapCtx_backed (canon := fullInventory) ram block) el a b c e d t ht u hu
  intro v va fault before hv shape data regs _ _
  obtain ⟨final, run, ep, eq⟩ :=
    abort_projection_terminal hv.1.1 data before regs va fault before shape rfl rfl
  exact ⟨final, run, abort v hv final ep eq⟩

theorem dcInputs {W : Footprint} {r : State} (gap : GapCtx fullInventory W r) :
    DataMemoryBacked r ∧ featureAt r.regs .FEAT_MTE2 = false ∧
    ∀ v, ExecInvW W r v → ZeroBlockWellFormed v.regs := by
  obtain ⟨_, _, _, _, _, _, _, H, reach⟩ := gap.reach
  have inv := reachInv H reach
  refine ⟨inv.2.1, ?_, fun _ hv => kit.zeroBlock_of_gapCtx gap hv⟩
  unfold featureAt
  rw [inv.2.2.2]
  exact H.memCfg.noMTE2

theorem dcAtCall {W : Footprint} {r u : State}
    (gap : GapCtx fullInventory W r) (hi : ExecInvP W r u) :
    DataMemoryBacked u ∧ featureAt u.regs .FEAT_MTE2 = false ∧
    ∀ v, ExecInvW [] u v → ZeroBlockWellFormed v.regs := by
  obtain ⟨ram, mte, block⟩ := dcInputs gap
  refine ⟨IsaWitness.Export.UserCallBacking.data_backed_at_call ram hi.1,
    (IsaWitness.Export.S3.execInvW_featureAt_eq hi.1 _).trans mte, ?_⟩
  intro v hv
  have eq : v.regs = u.regs := hv.2
  rw [eq]
  exact block u hi.1

theorem zva_errorOK {W : Footprint} {r u : State}
    (gap : GapCtx fullInventory W r) (hi : ExecInvP W r u)
    (el a : BitVec 2) (b : BitVec 3) (c : BitVec 4) (e : BitVec 3) (d : BitVec 4)
    (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r)
      (DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el a b c e d t u) := by
  refine sysStepOfRuns hi (DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el a b c e d t) ?_ ?_
  · obtain ⟨ram, mte, block⟩ := dcInputs gap
    exact fun tr => zvaStep ram mte block tr (fun _ _ _ _ _ => trivial) el a b c e d t ht
  · obtain ⟨ram, mte, block⟩ := dcAtCall gap hi
    exact fun tr => zvaStep ram mte block tr (fun _ hv _ ep eq _ =>
      ⟨ep, eq.trans ((projRegs_congr hv.2).trans (projRegs_of_execInvP hi))⟩) el a b c e d t ht

set_option maxRecDepth 20000 in
theorem userZva_errorOK {W : Footprint} {r u : State}
    (gap : GapCtx fullInventory W r) (hi : ExecInvP W r u) (t : BitVec 5) :
    RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.userSys (.dcZva t)).run u) := by
  have hc := IsaWitness.Std.SysTable.checkSystemAccess_off 1#2 3#3 7#4 4#4 1#3 t 0#1 u
    hi.1.1.1.2.1.1.2.1
  have eq : (Call.userSys (.dcZva t)).run u =
      DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc u.regs.PSTATE.EL 1#2 3#3 7#4 1#3 4#4 t.toNat u := by
    change (AArch64_CheckSystemAccess 1#2 3#3 7#4 4#4 1#3 t 0#1 >>= fun _ =>
      (ArmFull.readReg Register.PSTATE >>= fun ps =>
        DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc ps.EL 1#2 3#3 7#4 1#3 4#4 t.toNat : SailM Unit))
      u = _
    simp only [Bind.bind, EStateM.bind, hc]
    rfl
  rw [eq]
  exact zva_errorOK gap hi u.regs.PSTATE.EL 1#2 3#3 7#4 1#3 4#4 t.toNat
    ⟨Int.natCast_nonneg _, by have := t.isLt; omega⟩

end CertiFFI.Card.Execution.Release.Export.SysErrorCalls
