/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedLookup
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Retired
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Destination

/-! Project store privacy at a visit from the private part of the initial
write region. Public stores require a separate two-run rule. -/
open IsaWitness.Release.TwoRun.StoreFrame (Destination)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open OSWitness.Contract OSWitness.Machine OSWitness.Standard.SealStep CT0Route
open IsaWitness.Std.Cycle KitMem
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk

variable {E : Env} {P : BitVec 64 → Prop} {p : RunStep} {c : Context}
  {op : Listing.Op} {align : Nat} {a : State}

/-- Placement can use one alignment for a whole block when its memory
operations agree. A non-memory instruction imposes no alignment obligation. -/
theorem atPilotAlign (h : Retired E P p op align)
    (ok : align = pilotAlign op ∨ CertiFFI.Card.Entry.shape op = .noData) :
    Retired E P p op (pilotAlign op) := by
  rcases ok with rfl | none
  · exact h
  refine ⟨h.code,h.cursor,h.plain,h.nr,?_⟩
  rw [none]
  exact True.intro

theorem StorePrivate.ofFootprint (h : Retired E P p op align)
    (w : Walks (seeReset a) (seeReset p.pre))
    (privateByte : ∀ d : CertiFFI.Card.Entry.Access,
      CertiFFI.Card.Entry.shape op = .memory d → d.write = true →
      ∀ i < d.size, let q := d.addr p.pre + BitVec.ofNat 64 i
        P q → TagClosed E.writes q → Destination (fun pa => ¬ c.sec pa) (seeReset a) q 1) :
    StorePrivate c P p.pre op := by
  intro d sh write i hi q covered pa upd hit
  have acc := h.access
  rw [sh] at acc
  have valid : d.Valid E P p align := acc
  have perm := valid.permission
  rw [ite_eq_left write] at perm
  have inside : TagClosed E.writes q := perm.inW _ ⟨i,hi,rfl⟩
  have dest := CT0Destination.carry w (privateByte d sh write i hi covered inside)
  obtain ⟨pa',u,e,sec⟩ := dest 0 (by decide)
  simp only [BitVec.add_zero] at e
  rw [hit] at e
  cases e
  exact Classical.byContradiction sec

theorem StorePrivate.ofWindow (h : Retired E P p op align)
    (w : Walks (seeReset a) (seeReset p.pre))
    (privateByte : ∀ q, P q → TagClosed E.writes q →
      Destination (fun pa => ¬ c.sec pa) (seeReset a) q 1) :
    StorePrivate c P p.pre op :=
  ofFootprint h w (fun _ _ _ _ _ => privateByte _)

open OSWitness.Linux IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Std.Cycle (RunG)

/-- Establish privacy at an indexed visit using the walk carried by the
execution itself. Repeated visits to the same PC can have different states. -/
theorem StorePrivate.ofRecorded {plan : AccessPlan} {n j : Nat} {z : State}
    (kernel : LinuxK) (log : Recorded plan E P n a z) (lt : j < n)
    (pre : RunG (UserCycle Rat fullInventory) j a p.pre)
    (h : Retired E P p op align)
    (privateByte : ∀ q, P q → TagClosed E.writes q →
      Destination (fun pa => ¬ c.sec pa) (seeReset a) q 1) :
    StorePrivate c P p.pre op := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,pos,_,_,walk,_,_⟩ := log.lookupWithWalk 0 kernel lt pre
  rw [pos] at walk
  exact ofWindow h walk privateByte

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
end
