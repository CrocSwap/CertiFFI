/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TripleRun
public import IsaWitness.Release.Export.TripleRunDefs
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Release.Export.TripleTop
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Lanes.LaneSplitReach
public import IsaWitness.Cycle.Export.UserReadMap
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import OSWitness.Deploy.Execution.ProjOfExec
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection
import IsaWitness.ModelIface.Step.Export.UserSvcObserver
import IsaWitness.ModelIface.Arch.Export.S4
public import CertiFFI.Card.Execution.Release.Export.LaneTripleStartScope
public import IsaWitness.Release.Export.UserSimdStructL5AP5
import IsaWitness.ModelIface.Step.Export.UserZScope
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Proof (l1CycleStart357S_toS3HypFullG)
open IsaWitness.Release.Export.Memory.Triple (Enabled Image body btype complete decoded ready)
@[expose] public noncomputable section
open IsaWitness.Release
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Release.Instruction.Lanes CertiFFI.Card.Execution.Memory.Lanes IsaWitness.Cycle.Proof.User.Structure CertiFFI.Card.Execution.Proof.Structure
open IsaWitness.Std.LdstKit IsaWitness.Std.SimdReg
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace CertiFFI.Card.Execution.Memory.Triple
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.User.Lanes OSWitness.Deploy.Execution.Proof.Lanes IsaWitness.Std.Cycle.Proof.S3V2
open IsaWitness.Forms.Impl.Forms.SimdStructure
open IsaWitness.Std.Exception.SvcDecode
variable {s f x t : State} {c : Cfg} {acc : AccessDescriptor}
    {dr : __InstrEnc × BitVec 32} {w : BitVec 32}

theorem run (real : Type) [SailReal real]
    (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (img : Image s c) (obs : cycleA64Word s = some tripleWord)
    {hi0 hi1 lo0 lo1 : BitVec 64}
    (old0 : (projRegs s).vlow 0 = hi0 +++ lo0) (old1 : (projRegs s).vlow 1 = hi1 +++ lo1) :
    ∃ t, (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧
      t.regs.PSTATE.EL ≠ 0#2 ∧ ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧
      (projRegs t).vlow 0 = hi0 +++ 0#64 ∧ (projRegs t).vlow 1 = hi1 +++ 0#64 := by
  obtain ⟨f,x,dr,hr⟩ := arrival start obs
  have H := l1CycleStart357S_toS3HypFullG start
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  obtain ⟨inv,back,_,feat⟩ := facts.reachExec_execInv H hr
  have m := facts.memPremises_reachExec H hr H.memCfg
  have ctl := IsaWitness.Export.C2.cfgAtControlLocal
  have fetch := IsaWitness.Export.S4.s4_fetchInstr
  have proj := projRegs_of_reachExec ctl fetch H hr
  have cfg := (IsaWitness.Cycle.Proof.User.Translation.reachExec_update ctl fetch H hr).2.1
  obtain ⟨_,noneAt⟩ := img.fetch
  have mem := laneSplitEntryMem ctl fetch H hr noneAt
  obtain ⟨host,el,uses,dis,trap,stream⟩ := laneSplitEntrySimd ctl fetch H hr 0
  have en : Enabled x.regs :=
    ⟨host.trans img.simd.host, el.trans img.simd.el, uses.trans img.simd.uses,
      dis.trans img.simd.disabled, trap.trans img.simd.trap, stream.trans img.simd.stream⟩
  have bt : featureAt x.regs .FEAT_BTI = true := by
    unfold featureAt
    rw [feat]; exact img.bt
  have no : btiFault x = false := by
    unfold btiFault
    rw [btype H hr,img.clear]
    simp only [bne_self_eq_false,Bool.and_false,Bool.false_and]
  have hit := body (hi0 := hi0) (hi1 := hi1) inv back m (img.data.same cfg mem)
    (by rw [proj]; exact img.base) lo0 lo1 (by rw [proj,old0]) (by rw [proj,old1]) en
  obtain ⟨user,halt⟩ := ready H hr
  obtain ⟨u,t,err,sync,post⟩ := decoded real user halt bt no hit
  exact ⟨t,complete real H.ready.cfg.debugOff hr err sync,post⟩

end CertiFFI.Card.Execution.Memory.Triple
