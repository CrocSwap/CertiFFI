/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TimedLeaf
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZeroCert
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode

/-! Obtain decode sites and progress from single-run timed block evidence. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Listing CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep (stackOK WriteNormalOK)
open StoreFrame IsaWitness.Std.Mem.Store
open CT0Route CT0KernelEnv CT0ScIsZero CT0Caller
open IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore

open CertiFFI.Card.Rules.Std.Cycle (RunG)
open CertiFFI.Card.Walk.OpStep

variable {E : Env} {c : Context} {op : Op} {p q : Point} {mid : Mask} {a s : State}
  {entry : BitVec 64} {P Q : State → Prop} {n k : Nat} {t : Listing.Text}

/-- Each application consumes only the prefix up to the current visit. Its length
can include complete calls or earlier iterations of the same loop. -/
theorem siteOfPrefix (det : CodeDet E.code)
    (body : Timed n E entry (c.pc t k) P Q)
    (mem : E.code (c.pc t k) (t.words k)) (enc : (t.op k).encode = t.words k)
    (start : Region.At E entry a) (init : P a)
    (image : ImageAt c.sec (c.pc t) t.count (seeReset a)) (hk : k < t.count)
    (run : RunG (UserCycle Rat fullInventory) n a s)
    (setup : Setup c.r0 (seeReset s)) (view : Q s → (rule p (t.op k)).view c E s) :
    Site c (t.op k) p s := by
  obtain ⟨steps,cur,snap⟩ := CT0TimedLeaf.prefixRun det body mem start init run
  have phys := physicalOfImageAt (s := seeReset s) hk cur.ready.atPC
    (image.transport steps.walk) setup.walk setup.ic setup.gcs setup.enc setup.zero
  rw [← enc] at cur
  exact ⟨E,c.pc t k,cur,phys,view snap⟩

theorem inputOfCycle
    (mono : ∀ i, p.secret i = true → mid i = true)
    (site : ∀ u, p.holds u → Site c op p u)
    (next : ∀ u, p.holds u → ∃ v, UserCycle Rat fullInventory u v ∧ q.holds v)
    (recover : ∀ (i : Fin 31), mid i.val = true → q.secret i.val = false →
      ∀ s u, q.holds s → q.holds u → Low (kernelLab mid c.sec) s u →
        s.regs.gpr[i] = u.regs.gpr[i])
    (base : precheck p.secret op = true) :
    Input c op p q mid := by
  refine ⟨mono,site,?_,?_,recover,by rw [before_eq]; exact base⟩
  · intro u hu
    obtain ⟨v,h,_⟩ := next u hu
    exact ⟨v,h⟩
  intro u v hu cycle
  obtain ⟨w,h,pw⟩ := next u hu
  cases userCycle_det cycle h
  exact pw

/-- Progress and preservation of the next visit follow from a single timed
instruction contract and determinism of the user cycle. -/
theorem inputOfStep
    (mono : ∀ i, p.secret i = true → mid i = true)
    (site : ∀ u, p.holds u → Site c op p u)
    (step : ∀ u, p.holds u → ∃ (E : Env) (pc pc' : BitVec 64) (P Q : State → Prop),
      Region.At E pc u ∧ P u ∧ Timed 1 E pc pc' P Q ∧
      ∀ v, Region.At E pc' v → Q v → q.holds v)
    (recover : ∀ (i : Fin 31), mid i.val = true → q.secret i.val = false →
      ∀ s u, q.holds s → q.holds u → Low (kernelLab mid c.sec) s u →
        s.regs.gpr[i] = u.regs.gpr[i])
    (base : precheck p.secret op = true) :
    Input c op p q mid := by
  have next (u : State) (hu : p.holds u) :
      ∃ v, UserCycle Rat fullInventory u v ∧ q.holds v := by
    obtain ⟨_,_,_,_,_,atPC,pre,body,post⟩ := step u hu
    obtain ⟨v,run,_,av,pv⟩ := body u atPC pre
    cases run with
    | succ h rest =>
      cases rest
      exact ⟨_,h,post _ av pv⟩
  exact inputOfCycle mono site next recover base

/-- The one-run domain contract at a given listing position. -/
structure Visit (c : Context) (t : Listing.Text) (k : Nat) (p q : Point) : Prop where
  visit : ∀ s, p.holds s →
    ∃ (E : Env) (a : State) (n : Nat) (entry : BitVec 64) (P Q : State → Prop),
      CodeDet E.code ∧ Timed n E entry (c.pc t k) P Q ∧ E.code (c.pc t k) (t.words k) ∧
      Region.At E entry a ∧ P a ∧ ImageAt c.sec (c.pc t) t.count (seeReset a) ∧
      RunG (UserCycle Rat fullInventory) n a s ∧ Setup c.r0 (seeReset s) ∧
      (Q s → (rule p (t.op k)).view c E s)
  step : ∀ u, p.holds u → ∃ v, UserCycle Rat fullInventory u v ∧ q.holds v

theorem Visit.pc (h : Visit c t k p q) : CT0Route.At p (c.pc t k) := by
  intro s hs
  obtain ⟨_,_,_,_,_,_,det,body,mem,start,init,_,run,_,_⟩ := h.visit s hs
  obtain ⟨_,cur,_⟩ := CT0TimedLeaf.prefixRun det body mem start init run
  exact cur.ready.atPC

/-- Augment a single visit with the label plan and register recovery. -/
structure Evidence (c : Context) (t : Listing.Text) (k : Nat) (p q : Point) (mid : Mask) :
    Prop extends Visit c t k p q where
  mono : ∀ i, p.secret i = true → mid i = true
  recover : ∀ (i : Fin 31), mid i.val = true → q.secret i.val = false →
    ∀ s u, q.holds s → q.holds u → Low (kernelLab mid c.sec) s u →
      s.regs.gpr[i] = u.regs.gpr[i]

  base : precheck p.secret (t.op k) = true

theorem Evidence.input (e : Evidence c t k p q mid) (hk : k < t.count)
    (encoded : (t.op k).encode = t.words k) : Input c (t.op k) p q mid := by
  refine inputOfCycle e.mono ?_ e.step e.recover e.base
  intro s hs
  obtain ⟨_,_,_,_,_,_,det,body,mem,start,init,image,run,setup,view⟩ := e.visit s hs
  exact siteOfPrefix det body mem encoded start init image hk run setup view

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
end
