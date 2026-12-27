/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.Nop

open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public noncomputable section
set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.Advance
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.CardCore
open CertiFFI.Card.Rules.Release.Export.S3Rebuild IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.Forms.Impl

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

open IsaWitness.Release CertiFFI.Card.Rules.Release.Export.CardProgress
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

/-- The entry NOP decodes as HINT. The general HINT form can raise SEE,
    so rule out a retry by the successful run at the actual fields. -/
theorem advance {real : Type} [SailReal real] [SailReal.Laws real]
    {s f : State} {c : Cfg} {acc : AccessDescriptor} {w : BitVec 32}
    (B : Start real fullInventory s c acc w f)
    (q : QuietPend (seeReset s).regs)
    (word : fetchWord? (seeReset s) (seeReset s).regs._PC = some w)
    (al : (seeReset s).regs._PC.toNat % 4 = 0)
    (arm : FormRunOkAt real fullInventory (seeReset s) w) :
    ∃ t, UserCycle real fullInventory s t := by
  haveI := IsaWitness.Export.S3Fetch.facts
  have H := B.H
  have hIn : InScope (seeReset s) (seeReset s).regs._PC acc c := by cases H.tr <;> assumption
  have scope : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset s) :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, al,
      H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
  have fetch := fun s4 draw (r : ReachFetch (seeReset s) s4 draw) =>
    IsaWitness.Cycle.Proof.S3V2.PartFetch.fetch_ok_of_reach H r word scope
  have pin : ∀ sf sx draw v, ReachExec (seeReset s) sf sx draw v → v = w := by
    rintro sf sx draw v ⟨s4, r, hf, -⟩
    obtain ⟨_, eq⟩ := fetch _ _ r
    rw [eq] at hf
    cases hf
    rfl
  have usr : Debug.UserCtx (seeReset s) :=
    ⟨H.ready.el0, H.ready.aarch64, H.ready.noAArch32Above, H.ready.securityEncoding,
     H.ready.aa64el0, H.ready.census.pmuCounters⟩
  obtain ⟨_, _, hd, hp, -⟩ := quiet_cycleTakePending usr (noNmi_of_intCfg H.intCfg) q
  obtain ⟨t, run, outcome, detail, -⟩ :=
    s3_body_of_notTaken_proved real fullInventory _ c acc H B.hcs B.hWR B.hRS hd hp
  have noRetry : ¬ NoTargetRetryV2 real fullInventory (seeReset s) t := by
    rintro ⟨sf,sx,draw,v,d,cs,_,_,_,_,reach,cls,mem,ctx,fail,-⟩
    obtain rfl := pin _ _ _ _ reach
    obtain ⟨_,ok,-⟩ := arm sf sx sx draw d cs reach ⟨mem,ctx,.inl ⟨cls,rfl⟩⟩
    rw [ok] at fail
    cases fail
  refine ⟨t, userCycle_of_el0 run (outcome.resolve_right noRetry) ?_⟩
  rcases detail with el | ⟨_,ex⟩ | retry
  · exact el
  · cases ex with
    | fetch _ _ _ _ r fail _ _ =>
      obtain ⟨_,ok⟩ := fetch _ _ r
      rw [ok] at fail
      cases fail
    | taken _ _ _ _ _ _ _ _ _ reach frm fail _ _
    | undefined _ _ _ _ _ _ _ _ _ reach frm fail _ _ _ =>
      obtain rfl := pin _ _ _ _ reach
      obtain ⟨_,ok,-⟩ := arm _ _ _ _ _ _ reach frm
      rw [ok] at fail
      cases fail
  · exact (noRetry retry).elim
end CertiFFI.Card.Rules.Release.Export.Advance
