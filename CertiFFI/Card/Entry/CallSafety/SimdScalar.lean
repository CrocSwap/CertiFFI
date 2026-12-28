/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SimdRecord
import IsaWitness.Release.Export.TwoRunCardJoinKit
import CertiFFI.Card.Entry.NopRetry
import IsaWitness.Release.Export.TwoRunNop

/-! Interleave ordinary recorded branches and integer operations with SIMD
steps. Only the simulated scalar snapshot changes at a scalar boundary. -/
open IsaWitness.Release.Export.SvebM1b (btiShape_run hfw_of_fetch kit_hend_of site_bti)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std OSWitness.Machine
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop}
  {pc nextPC : VA} {s₀ : State} {a z : StateSnap}

/-- The code, access plan and control-preservation witness all describe
the same encoded instruction. This covers both outcomes of a branch. -/
theorem scalar {op : Listing.Op} {align : Nat} (v : IsaWitness.Std.Simd.Bank)
    (placed : plan pc = some (op,align)) (det : CodeDet E.code)
    (code : E.code pc op.encode) (hw : Continues op.encode)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord op.encode = true) (sh : shape op = .noData)
    (hc : IsaWitness.Std.Simd.KeepsControls op.encode)
    (step : Timed 1 E pc nextPC (atSnap s₀ a) (atSnap s₀ z)) :
    Contract plan E scope 1 pc nextPC
      (Simd.atSnap s₀ ⟨a,v⟩) (Simd.atSnap s₀ ⟨z,v⟩) :=
  noData placed det code hw nr sh (Simd.liftScalar v det code hc step)

theorem Contract.conseq {n : Nat} {X Y P Q : State → Prop}
    (pre : ∀ s, P s → X s) (h : Contract plan E scope n pc nextPC X Y)
    (post : ∀ t, Y t → Q t) : Contract plan E scope n pc nextPC P Q := by
  intro s start input
  obtain ⟨t,log,stop,out⟩ := h s start (pre s input)
  exact ⟨t,log,stop,post t out⟩

/-- Recover a capability at the reached pre-state from the prefix, without
adding that capability to the precondition of unrelated instructions. -/
theorem Contract.seqWith {mid : VA} {n m : Nat} {X Y P Q : State → Prop}
    (left : Contract plan E scope n pc mid X Y)
    (right : Contract plan E scope m mid nextPC (fun s => Y s ∧ P s) Q)
    (gate : ∀ s t, X s → Simd.Run E n s t → Y t → P t) :
    Contract plan E scope (n+m) pc nextPC X Q := by
  intro s start input
  obtain ⟨u,first,atU,y⟩ := left s start input
  obtain ⟨t,last,atT,out⟩ := right u atU ⟨y,gate s u input first.run y⟩
  exact ⟨t,first.append last,atT,out⟩

open IsaWitness.Cycle.Proof.S3V2 IsaWitness.Cycle.Proof.User.Entry
open OSWitness.Linux IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms.Impl IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Model S3RebuildCfg SvebM1b
open IsaWitness.Release.Export.FormInventory (fullInventory)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance]
  IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance]
  IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts


/-- The HINT family has other effects. At HINT #0 the reached arm only sets SEE. -/
private theorem nopEnabled {s t : State} {pc : VA}
    (cur : Cursor E.code s pc Listing.Op.nop.encode)
    (en : IsaWitness.Std.Simd.Enabled s) (cyc : UserCycle Rat fullInventory s t) :
    IsaWitness.Std.Simd.Enabled t := by
  obtain ⟨c,acc,_,B⟩ := cur.ready.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have hend := kit_hend_of (w := Listing.Op.nop.encode) H B.hcs B.hWR B.hRS cyc.1
  obtain ⟨_,hout,hnexc,_⟩ := cyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w sFetch sX sExec sMid d cs hform hfetch hexec hmid _ _ =>
    have word : w = Listing.Op.nop.encode := hfw_of_fetch B.hfetch w sFetch hfetch
    subst w
    obtain ⟨sF,drawn,reach⟩ := hexec
    have last := hend sX sExec sMid d cs hform ⟨sF,drawn,reach⟩
    have bt := site_bti IsaWitness.Export.S4.s4_fetchInstr Forms.System.Hint.form.seeIndex
      B.H reach cur.bt
    have ok := fun d hd cs hc => btiShape_run _ _ _ _
      (IsaWitness.Release.Export.Nop.nop_case (real := Rat) d hd cs hc) sX (fun q eq => by
        unfold btiFault at bt ⊢
        rw [eq]
        exact bt)
    obtain ⟨hc,_,route⟩ := hform
    rcases route with ⟨hd,rfl⟩ | ⟨d0,c0,_,hd0,hc0,_,err,_⟩
    · obtain ⟨u,run,regs,_⟩ := ok d hd cs hc
      have same : u = sMid := by
        rcases hmid with h | ⟨h,_⟩ <;> rw [run] at h <;> cases h
        rfl
      subst u
      have enabled := (en.reach B.H reach).see sMid Forms.System.Hint.form.seeIndex regs
      apply enabled.transport
      have disjoint : ∀ l ∈ IsaWitness.Std.Simd.controls, ∀ y ∈ InstrFrame.endFp,
          y.overlaps l = false := by decide +kernel
      exact fun l hl => last run l (disjoint l hl) l (by simp)
    · obtain ⟨_,run,_⟩ := ok d0 hd0 c0 hc0
      rw [run] at err
      cases err

/-- A scalar branch or memory contract already provides the actual one-step run.
Recover that cycle to carry SIMD access across the scalar boundary. -/
theorem scalarSnap {s t : State} {w : BitVec 32} (kernel : LinuxK)
    (det : CodeDet E.code) (code : E.code pc w)
    (guard : (IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true ∧ IsaWitness.Std.Simd.KeepsControls w) ∨
      w = Listing.Op.nop.encode)
    (site : At E pc s) (run : Run E 1 s t) {v : IsaWitness.Std.Simd.Bank}
    (pre : Simd.atSnap s₀ ⟨a,v⟩ s) (post : atSnap s₀ z t) :
    Simd.atSnap s₀ ⟨z,v⟩ t := by
  refine ⟨post, (show IsaWitness.Std.Simd.bank t = IsaWitness.Std.Simd.bank s from funext run.vec).trans pre.2.1, ?_⟩
  obtain ⟨_,w',mem,cur⟩ := site
  have eq := det pc w' w mem code
  subst w'
  obtain ⟨xs,_,_,path,len,_⟩ := run.path 0 kernel
  cases xs with
  | nil => cases len
  | cons p tail =>
    have nil : tail = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj len)
    subst tail
    cases path with
    | cons pos edge rest =>
      cases rest
      subst s
      have r := cur.ready
      obtain ⟨c, acc, f, B⟩ := r.start
      have H := B.H
      rw [← canon_eq_full I₀ rfl] at H
      -- HINT #0 needs the cursor at this visit, since the form also covers other hints.
      rcases guard with ⟨nr,hc⟩ | nop
      case inr =>
        subst w
        have here : Cursor E.code p.pre p.pre.regs._PC Listing.Op.nop.encode := by
          rw [r.atPC]
          exact cur
        obtain ⟨_, _, top, outcome, _⟩ := s3ClassifiedScopedV2_proved
          (canon := IsaWitness.Forms.Export.Inventory.canon I₀ rfl)
          Rat fullInventory (seeReset p.pre) c acc H B.hcs B.hWR B.hRS
        have actual := top.symm.trans edge.2.2.2.2.2.1
        cases actual
        apply nopEnabled cur pre.2.2
        exact IsaWitness.Release.Export.CardCycle.userCycle_of_el0 top (outcome.resolve_right (nopNoRetry here _))
          edge.2.2.2.2.2.2.2
      refine pre.2.2.next cur.ready.start hc ?_
      have hIn : InScope (seeReset p.pre) (seeReset p.pre).regs._PC acc c := by
        cases H.tr <;> assumption
      have al : (seeReset p.pre).regs._PC.toNat % 4 = 0 := by
        change p.pre.regs._PC.toNat % 4 = 0
        rw [r.atPC]
        exact r.aligned
      have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset p.pre) :=
        ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, al,
          H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
      obtain ⟨b0, b1, b2, b3, enc, bytes⟩ := r.code
      have fw : fetchWord? (seeReset p.pre) (seeReset p.pre).regs._PC = some w := by
        change fetchWord? (seeReset p.pre) p.pre.regs._PC = some w
        rw [r.atPC, ← enc]
        exact IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code bytes
      exact IsaWitness.Release.Export.CardJoinKit.userCycle_of_run I₀ rfl H B.hcs B.hWR B.hRS w
        fw sc nr edge.2.2.2.2.2.1 edge.2.2.2.2.2.2.2

end CertiFFI.Card.Entry.CallSafety.SimdRecord
end
