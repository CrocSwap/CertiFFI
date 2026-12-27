/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TripleFamily
public import IsaWitness.Release.Export.TripleFamilyDefs
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Release.Export.LaneTripleClosed
public import CertiFFI.Card.Execution.Release.Export.TripleRun
public import CertiFFI.Card.Execution.Release.Export.StructureTop
public import CertiFFI.Card.Execution.Cycle.Export.SimdStructL5DCycle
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
open IsaWitness.Release.Export.LaneTripleStartScope (tripleStart_cfgScope)
open IsaWitness.Release.Export.Memory.Triple (Image family)
open IsaWitness.Release.Export.Proof.Structure (laneTriple_refutes_entryOffsetFP laneTriple_refutes_laneAgree0)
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

open CertiFFI.Card.Execution.Release.Export.LaneTripleStartScope
open IsaWitness.Std.Kit.Closure.WKeep (W)

theorem indexed (real : Type) [SailReal real] [SailReal.Laws real]
    (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s) (img : Image s c) (a b : BitVec 64)
    (obs : ∀ i, cycleA64Word (family s a b i) = some tripleWord) :
    Function.Injective (fun i => projRegs (family s a b i)) ∧
    ∀ i, let u := family s a b i
      L1CycleStartPremises357S fullInventory fullInventory u c acc ∧ CfgScope u ∧
      ∃ t, (__TopLevel (real := real) () : SailM Unit) u = .ok () t ∧
        t.regs.PSTATE.EL ≠ 0#2 ∧ ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧
        (projRegs t).vlow 0 = a +++ 0#64 ∧ (projRegs t).vlow 1 = b +++ 0#64 ∧
        projRegs t = projRegs (family s a b (0,0)) ∧
        LaneAgree [0,1] (projRegs u) (projRegs t) ∧ EntryHostPC u t ∧
        ((i.1 ≠ 0#64 ∨ i.2 ≠ 0#64) → ¬ EntryOffsetFP u t) ∧
        (i.2 ≠ 0#64 → ¬ LaneAgree [0] (projRegs u) (projRegs t)) := by
  refine ⟨tripleStartLo64_projRegs_inj s a b, ?_⟩
  intro i u
  have st := tripleStart_premises357S start (a +++ i.1) (b +++ i.2)
  have sc := tripleStart_cfgScope cfg (a +++ i.1) (b +++ i.2)
  obtain ⟨t,hc,nz,ec,v0,v1⟩ := run real st (img.start _ _) (obs i)
    (hi0 := a) (hi1 := b) (lo0 := i.1) (lo1 := i.2)
    (tripleStart_vlow0 _ _ _) (tripleStart_vlow1 _ _ _)
  obtain ⟨ag,host⟩ := topLd3Lane st sc hc nz ld3SplitFields (obs i)
  have pair := tripleStart_laneAgree_pair s (a +++ 0#64) (b +++ 0#64) (a +++ i.1) (b +++ i.2)
  have both := pair.trans ag
  refine ⟨st,sc,t,hc,nz,ec,v0,v1,?_,ag,host,laneTriple_refutes_entryOffsetFP ec v0 v1,
    laneTriple_refutes_laneAgree0 v1⟩
  apply LaneAgree.nil_eq
  refine ⟨both.1,fun j _ => ?_⟩
  by_cases h : j = 0
  · subst j
    exact (tripleStart_vlow0 _ _ _).trans v0.symm
  by_cases k : j = 1
  · subst j
    exact (tripleStart_vlow1 _ _ _).trans v1.symm
  exact both.2 j (by change j ∉ ([0,1,0,1] : List (Fin 32)); simp [h,k])

end CertiFFI.Card.Execution.Memory.Triple
