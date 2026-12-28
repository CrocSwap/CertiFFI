/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksVector
public import CertiFFI.Card.Entry.CallSafety.SimdScalar
import IsaWitness.Release.Export.TwoRunCardJoinKit
import OSWitness.Standard.V1CallLinuxDefs
import CertiFFI.Card.Entry.NopRetry
import IsaWitness.Release.Export.TwoRunNop

/-! Every function with `Works` also has `WorksVector`, if one computed check says yes: no instruction of it, or of
what it calls, can switch vector instructions off (`keepsVectors`). Then a caller that uses vector registers needs only one form of its callees. -/
open IsaWitness.Release.Export.SvebM1b (btiShape_run hfw_of_fetch kit_hend_of site_bti)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std OSWitness.Machine OSWitness.Contract OSWitness.Standard.SealStep
open IsaWitness.Cycle.Proof.S3V2 IsaWitness.Cycle.Proof.User.Entry
open OSWitness.Linux IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms.Impl IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Model S3RebuildCfg SvebM1b
open IsaWitness.Release.Export.FormInventory (fullInventory)
set_option autoImplicit false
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
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- Copied from SimdScalar.lean, where it is private. -/
private theorem nopEnabled {E : Env} {s t : State} {pc : VA}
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

/-- One step of a recorded run. The proof is the second half of `scalarSnap`, without a snapshot. -/
theorem enabledStep {E : Env} {main : Nat} {p : RunStep} {k l : LinuxK} {o : OSWitness.Standard.V1ProcessFrame.Source} {w : BitVec 32}
    (edge : cycleEdge main k p o l) (cur : Cursor E.code p.pre p.pre.regs._PC w)
    (guard : (IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true ∧ IsaWitness.Std.Simd.KeepsControls w) ∨ w = Listing.Op.nop.encode) (en : IsaWitness.Std.Simd.Enabled p.pre) :
    IsaWitness.Std.Simd.Enabled p.post := by
  have r := cur.ready
  obtain ⟨c, acc, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  rcases guard with ⟨nr, hc⟩ | nop
  case inr =>
    subst w
    obtain ⟨_, _, top, outcome, _⟩ := s3ClassifiedScopedV2_proved
      (canon := IsaWitness.Forms.Export.Inventory.canon I₀ rfl)
      Rat fullInventory (seeReset p.pre) c acc H B.hcs B.hWR B.hRS
    have actual := top.symm.trans edge.2.2.2.2.2.1
    cases actual
    apply nopEnabled cur en
    exact IsaWitness.Release.Export.CardCycle.userCycle_of_el0 top (outcome.resolve_right (nopNoRetry cur _)) edge.2.2.2.2.2.2.2
  refine en.next cur.ready.start hc ?_
  have hIn : InScope (seeReset p.pre) (seeReset p.pre).regs._PC acc c := by
    cases H.tr <;> assumption
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset p.pre) :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, r.aligned, H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
  obtain ⟨b0, b1, b2, b3, enc, bytes⟩ := r.code
  have fw : fetchWord? (seeReset p.pre) (seeReset p.pre).regs._PC = some w := by
    change fetchWord? (seeReset p.pre) p.pre.regs._PC = some w
    rw [← enc]
    exact IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code bytes
  exact IsaWitness.Release.Export.CardJoinKit.userCycle_of_run I₀ rfl H B.hcs B.hWR B.hRS w fw sc nr edge.2.2.2.2.2.1 edge.2.2.2.2.2.2.2

/-- The kernel computes it for each instruction of a listing. NOP has a proof of its own. -/
def keepsVectors (op : Listing.Op) : Bool :=
  decide (op.encode = Listing.Op.nop.encode) || (IsaWitness.Release.Export.CardNoRetry.NonRaiserWord op.encode && IsaWitness.Std.Simd.checkControls op.encode)

theorem enabledPath {E : Env} {main : Nat} : ∀ {k l : LinuxK} {s t : State} {xs : List RunStep} {ks : List LinuxK}
    {os : List OSWitness.Standard.V1ProcessFrame.Source}, PathOf (cycleEdge main) k s xs ks os l t →
    (∀ p ∈ xs, ∃ op : Listing.Op, keepsVectors op = true ∧ Cursor E.code p.pre p.pre.regs._PC op.encode) →
    IsaWitness.Std.Simd.Enabled s → IsaWitness.Std.Simd.Enabled t := by
  intro k l s t xs ks os path
  induction path with
  | nil => exact fun _ en => en
  | cons pos edge rest ih =>
    intro each en
    obtain ⟨op, ok, cur⟩ := each _ (List.Mem.head _)
    simp only [keepsVectors, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    subst pos
    exact ih (fun q h => each q (List.Mem.tail _ h)) (enabledStep edge cur (ok.symm.imp (fun h => ⟨h.1, IsaWitness.Std.Simd.keeps_of_check h.2⟩) id) en)

theorem enabledRecorded {plan : AccessPlan} {E : Env} {scope : VA → Prop} {n : Nat} {s t : State} (log : Recorded plan E scope n s t)
    (ok : ∀ p op al, plan p = some (op, al) → keepsVectors op = true) (en : IsaWitness.Std.Simd.Enabled s) : IsaWitness.Std.Simd.Enabled t := by
  obtain ⟨kernel⟩ : Nonempty LinuxK := ⟨OSWitness.Standard.v1QuietK 0 0⟩
  obtain ⟨xs, ks, os, path, _, each⟩ := log.visits 0 kernel
  refine enabledPath (E := E) path (fun p h => ?_) en
  obtain ⟨_, _, op, al, placed, row⟩ := each p h
  exact ⟨op, ok _ _ _ placed, row.cursor⟩

end CertiFFI.Card.Entry.CallSafety.SimdRecord

namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std SimdRecord
set_option autoImplicit false

/-- `p` is the address of an instruction of one of the functions. -/
def OneOf (fs : List Code) (p : BitVec 64) : Prop := ∃ f ∈ fs, ∃ i < f.text.count, p = Layout.pc f.pc f.text i
open Classical in
/-- The plan, cut down to the functions. `Works` holds for every plan, so also for this one: then the run visits only their instructions. -/
def onlyIn (fs : List Code) (plan : AccessPlan) : AccessPlan := fun p => if OneOf fs p then plan p else none

theorem onlyIn_some {fs : List Code} {plan : AccessPlan} {p : BitVec 64} {x : Listing.Op × Nat} (h : onlyIn fs plan p = some x) :
    OneOf fs p ∧ plan p = some x := by
  unfold onlyIn at h
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

theorem loaded_each {plan : AccessPlan} {E : Env} : ∀ {fs : List Code}, Loaded plan E fs → ∀ f ∈ fs, Layout.Placed plan E f.pc f.text f.width
  | [], _, _, h => nomatch h
  | [_], l, _, h => by obtain rfl := List.mem_singleton.mp h; exact l
  | _ :: _ :: _, l, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact l.1
    · exact loaded_each l.2 _ h
theorem loaded_all {plan : AccessPlan} {E : Env} : ∀ {fs : List Code}, (∀ f ∈ fs, Layout.Placed plan E f.pc f.text f.width) → Loaded plan E fs
  | [], _ => trivial
  | [_], h => h _ (List.Mem.head _)
  | _ :: _ :: _, h => ⟨h _ (List.Mem.head _), loaded_all fun f m => h f (List.Mem.tail _ m)⟩

theorem loaded_onlyIn {plan : AccessPlan} {E : Env} {fs : List Code} (l : Loaded plan E fs) : Loaded (onlyIn fs plan) E fs := by
  refine loaded_all fun f mem => ?_
  have old := loaded_each l f mem
  refine ⟨old.code, fun i hi => ?_, old.positive, old.valid⟩
  have here : OneOf fs (Layout.pc f.pc f.text i) := ⟨f, mem, i, hi, rfl⟩
  unfold onlyIn
  rw [ite_eq_left here]
  exact old.planAt i hi

/-- The check of a function and of all that it calls. -/
def vectorsKept (fs : List Code) : Bool := fs.all fun f => (List.range f.text.count).all fun i => keepsVectors (f.text.op i)

theorem kept_onlyIn {plan : AccessPlan} {E : Env} {fs : List Code} (l : Loaded plan E fs) (ok : vectorsKept fs = true)
    (p : BitVec 64) (op : Listing.Op) (al : Nat) (h : onlyIn fs plan p = some (op, al)) : keepsVectors op = true := by
  obtain ⟨⟨f, mem, i, hi, rfl⟩, eq⟩ := onlyIn_some h
  have row := (loaded_each l f mem).planAt i hi
  rw [eq] at row
  cases row
  exact List.all_eq_true.mp (List.all_eq_true.mp ok f mem) i (List.mem_range.mpr hi)

theorem recorded_wider {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {fs : List Code} {n : Nat} {s t : State}
    (log : Recorded (onlyIn fs plan) E scope n s t) : Recorded plan E scope n s t := by
  refine ⟨log.run, fun main k => ?_⟩
  obtain ⟨xs, ks, os, path, len, each⟩ := log.visits main k
  refine ⟨xs, ks, os, path, len, fun p h => ?_⟩
  obtain ⟨inside, walk, op, al, placed, row⟩ := each p h
  exact ⟨inside, walk, op, al, (onlyIn_some placed).2, row⟩

theorem Works.vector {f : Code} {reaches : List Code} {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits}
    {meet : List (Nat × Nat × Meet)} {free18 : Bool} {kept : Nat} {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat}
    {steps : Option (State → Ins blocks → Rows arrays → Nat)}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (h : Works f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value)
    (ok : vectorsKept (f :: reaches) = true) :
    WorksVector f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value := by
  intro plan E s loaded good det enter numbers xs given ys supply allow n all lent sep enabled low link
  have run := h (onlyIn (f :: reaches) plan) E s (loaded_onlyIn loaded) good det enter numbers xs given ys supply allow lent sep
  have done : ∀ {m : Nat} {t : State}, Run E m s t → Recorded (onlyIn (f :: reaches) plan) E (InAreas all) m s t →
      SimdRecord.Log plan E (InAreas all) m s t ∧ Simd.Frame (IsaWitness.Std.Simd.bank s) (IsaWitness.Std.Simd.bank t) ∧ IsaWitness.Std.Simd.Enabled t := by
    intro m t go log
    refine ⟨.ofScalar go (recorded_wider log), ?_, enabledRecorded log (kept_onlyIn loaded ok) enabled⟩
    have same : IsaWitness.Std.Simd.bank t = IsaWitness.Std.Simd.bank s := funext go.vec
    rw [same]
    exact .refl _
  cases steps with
  | none =>
    obtain ⟨m, t, go, log, stop, post⟩ := run low link
    obtain ⟨a, b, c⟩ := done go log
    exact ⟨m, t, (fun _ e => nomatch e), a, stop, b, c, post⟩
  | some k =>
    obtain ⟨t, go, log, stop, post⟩ := run low link
    obtain ⟨a, b, c⟩ := done go log
    exact ⟨_, t, (fun _ e => Option.some.inj e), a, stop, b, c, post⟩

end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
