/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NFrameDefs
public import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NWords
public import CertiFFI.Card.Rules.Release.Export.Advance
public import CertiFFI.Card.Rules.Release.Export.GicPendingMono
public import CertiFFI.Card.Rules.Release.Export.S3RebuildFromFrame
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Execution.Release.Export.TripleRun

open IsaWitness.Release.Export.S3RebuildCfg (rebuildLocs rebuildLocs_end rebuildLocs_reach)
open IsaWitness.Release.Export.SvebM1b (eretTop gpr_of_endAgree hend_of hti_of_s3)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp)
open IsaWitness.Release.Export.S3Rebuild (Start)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp reach_regs)
@[expose] public noncomputable section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardCore
open CertiFFI.Card.Rules.Release.Export.S3Rebuild IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.Forms.Impl

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

open IsaWitness.Release CertiFFI.Card.Rules.Release.Export.CardProgress
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open IsaWitness.Std.Cycle.InstrFrame
open Sail ArmFull ArmFull.Functions

theorem Initial.carry {w : BitVec 32} (i : Initial w)
    {real : Type} [SailReal real] [SailReal.Laws real]
    {s t f : State} {c : Cfg} {acc : AccessDescriptor}
    (B : Start real fullInventory s c acc w f)
    (hb : s.regs.PSTATE.BTYPE = 0#2)
    (nu : NoUpdate (seeReset s) c acc)
    (cy : UserCycle real fullInventory s t) : Carry s t := by
  haveI := IsaWitness.Export.S3Fetch.facts
  have S := IsaWitness.Export.S4.s4_fetchInstr
  have ne : w.extractLsb' 12 20 ≠ eretTop := by cases i <;> decide
  obtain ⟨run,out,noex,_⟩ := cy
  cases out with
  | exc k e => exact (noex k e).elim
  | instr v sf x x' y d cs frm fetch rr mid last _ =>
    rw [B.hfetch] at fetch
    cases fetch
    obtain ⟨f',draw,r⟩ := rr
    obtain ⟨cm,ctx,route⟩ := frm
    have normal := i.runs (real := real) B.H hb r
    rcases route with ⟨cls,rfl⟩ | ⟨d',cs',_,cl,cm',_,fail,-⟩
    · obtain ⟨z,ok,body⟩ := normal d cls cs cm
      have eq : z = y := by
        rw [ok] at mid
        rcases mid with h | ⟨h,-⟩
        · exact (EStateM.Result.ok.inj h).2
        · cases h
      subst z
      have hEnd := hend_of B.H B.hcs B.hWR B.hRS run x' x' y d cs
        ⟨cm,ctx,.inl ⟨cls,rfl⟩⟩ ⟨_,_,r⟩ ok
      have hp := reachExec_agree rebuildLocs_reach S (reachFetchHyp B.H) r
      have he : Agree rebuildLocs y.regs t.regs :=
        agree_of_singletons fun l hl => hEnd l (rebuildLocs_end l hl)
      have hx := reach_regs S B.H r
      have bt : Register.__BranchTaken.get x'.regs = false :=
        (IsaWitness.Std.SveV1.reachedPc (reachFetchHyp B.H) r).2
      refine ⟨agree_comp (agree_comp hp body.ctrl) he, ?_, ?_, ?_, ?_⟩
      · rw [last.pcAdvance,body.branch,bt,body.pc,hx.2.1]
        rfl
      · obtain ⟨_,_,a,ha,hm⟩ := IsaWitness.Cycle.Proof.User.Translation.reachExec_update
          IsaWitness.Export.C2.cfgAtControlLocal S B.H r
        rw [last.memPreserved,body.mem,hm,nu a ha]
        rfl
      · have bn : Agree [.field .BTypeNext] (seeReset s).regs x'.regs :=
          reachExec_agree (by decide) S (reachFetchHyp B.H) r
        have be := congrArg (fun z : Regs => Register.BTypeNext.get z)
          (bn _ (List.mem_singleton.mpr rfl))
        simp [Loc.copy, Register.BTypeNext] at be
        rw [last.btypeUpdate (by rw [body.inst, hti_of_s3 S B.H _ _ _ _ r]; exact ne),
          body.next]
        exact be.symm
      · intro h
        rw [gpr_of_endAgree hEnd]
        apply body.fp
        rw [hx.1]
        exact h
    · obtain ⟨_,ok,_⟩ := normal d' cl cs' cm'
      rw [ok] at fail
      cases fail
end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
