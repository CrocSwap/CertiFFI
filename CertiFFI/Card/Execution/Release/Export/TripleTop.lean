/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Execution.Release.Export.TripleDecode
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Lanes.LaneSplitReach
public import IsaWitness.Cycle.Export.UserReadMap
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import CertiFFI.Card.Execution.Proof.ProjOfExec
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

@[expose] public noncomputable section
open IsaWitness.Release
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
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

open IsaWitness.Cycle.Proof.User.Lanes CertiFFI.Card.Execution.Proof.Lanes IsaWitness.Std.Cycle.Proof.S3V2
open IsaWitness.Forms.Impl.Forms.SimdStructure
open IsaWitness.Std.Exception.SvcDecode
variable {s f x t : State} {c : Cfg} {acc : AccessDescriptor}
    {dr : __InstrEnc × BitVec 32} {w : BitVec 32}

theorem arrival (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (obs : cycleA64Word s = some w) : ∃ f x dr, ReachExec s f x dr w := by
  have H := l1CycleStart357S_toS3HypFullG start
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  obtain ⟨req,p,q,draw,poll⟩ := IsaWitness.ModelIface.Step.Export.UserSvcObserver.pendingFalse obs
  obtain ⟨u,d,v,z,reset,pre,fa⟩ := facts.s3_partPrefix _ _ _ _ H req p q draw poll
  have rf : ReachFetch s z d := ⟨req,p,q,u,v,draw,poll,reset,pre,fa⟩
  obtain ⟨m,fetch⟩ := cycleA64Word_fetch H.ready.aarch64 H.hnoReset rf obs
  obtain ⟨y,mid⟩ := facts.s3_partMid _ _ _ _ H z d w m rf fetch
  exact ⟨m,y,d,z,rf,fetch,mid⟩

theorem complete (real : Type) [SailReal real] {u : State} (off : Debug.Off s)
    (hr : ReachExec s f x dr w)
    (hd : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_ExceptionTaken ())) u) (hend : SyncEnd u t) :
    (__TopLevel (real := real) () : SailM Unit) s = .ok () t := by
  obtain ⟨z,⟨req,s0,s1,s2,s3,draws,poll,reset,pre,fa⟩,fetch,mid⟩ := hr
  have leaves : IsaWitness.Cycle.Proof.S3V2Top.Leaves := inferInstance
  have hb : (userBody (real := real) : SailM Unit) s2 = .ok () t := by
    apply userBody_err real pre _ (execHandler_taken dr u) hend.1
    simp only [bind, EStateM.bind, fa, fetch, mid, hd]
  rw [leaves.topLevel_eq real s off]
  simp only [bind, EStateM.bind, draws, interruptCatch, sailTryCatch, PreSail.sailTryCatch,
    EStateM.tryCatch, poll, Bool.not_false, ↓reduceIte, reset, hb]

theorem btype (H : S3HypFullG fullInventory fullInventory s c acc)
    (reach : ReachExec s f x dr w) : x.regs.PSTATE.BTYPE = s.regs.PSTATE.BTYPE := by
  obtain ⟨z,rf,fetch,mid⟩ := reach
  have F : IsaWitness.ModelIface.Arch.S3Fetch.Facts := inferInstance
  have E : IsaWitness.ModelIface.Step.S3ExecChain.Facts := inferInstance
  obtain ⟨regsF,cf,_,regs4,_⟩ := fetchInstr_ok_facts_v2 IsaWitness.Export.C2.cfgAtControlLocal
    F.singleAlt IsaWitness.Export.S4.s4_fetchInstr H rf fetch
  obtain ⟨y,step,_,_,_,_,_,rest⟩ := E.userMid_step f .__A64 w cf
  have eq := (EStateM.Result.ok.inj (step.symm.trans mid)).2
  subst y
  have stable (l : Loc) (hd : ∀ k ∈ IsaWitness.ModelIface.Step.S3ExecChain.userMidFp,
      LocAlg.overlap l k = false) : l.copy x.regs f.regs = f.regs := by
    have comm := LocAlg.copy_restore_comm hd x.regs f.regs x.regs
    rw [rest, LocAlg.copy_self] at comm
    exact comm.trans rest
  have he := congrArg (fun r : Regs => r.PSTATE.BTYPE) (stable (.pstate .BTYPE) (by decide))
  simp only [Loc.copy,PField.set,PField.get] at he
  have midEq : f.regs.PSTATE.BTYPE = z.regs.PSTATE.BTYPE := by rw [regsF]; rfl
  exact he.trans (midEq.trans (by rw [regs4]; rfl))

theorem ready (H : S3HypFullG fullInventory fullInventory s c acc)
    (reach : ReachExec s f x dr tripleWord) :
    UserReady Ld3Lane.form x ∧ Halted () x = .ok false x := by
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have classEq : classifyForm tripleWord = some Ld3Lane.form := ld3SplitWord_classify
  obtain ⟨d,hd⟩ := classify_of_word fullInventory tripleWord (by rw [classEq]; simp)
    (by intro k hk; cases hk.symm.trans classEq; rfl)
  obtain ⟨r,h,_⟩ := facts.s3_partReadyExec _ _ _ _ H f x dr _ d reach hd
  have same := Option.some.inj ((classify_form hd).symm.trans classEq)
  exact ⟨same ▸ r,h⟩

end CertiFFI.Card.Execution.Memory.Triple
