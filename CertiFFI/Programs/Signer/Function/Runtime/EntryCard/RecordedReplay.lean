/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedLookup
public import CertiFFI.Card.Walk.VisitRows
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Dispatch

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Entry
open CertiFFI.Card.Rules.Release.Export
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std
set_option autoImplicit false

/-- Decoder residue for ordinary instructions. The branch decoder has its own
handler kit. System encodings are outside this pilot. -/
def OrdinaryRow (P : VA → Prop) (p : RunStep) (w : BitVec 32) : Prop :=
  w.extractLsb' 12 20 ≠ 0xD69F0#20 ∧ CardNoRetry.NonRaiserWord w = true ∧
    (BranchWord w ∨ SiteProof P p w)

variable {plan : AccessPlan} {E : Env} {P : VA → Prop} {n : Nat} {s t : State}

/-- This projection reuses the exact visit list. No memory premises are added. -/
theorem recordedRows (log : Recorded plan E P n s t) (main : Nat) (k : LinuxK)
    (decode : ∀ (p : RunStep) (op : Listing.Op) (align : Nat), plan p.pre.regs._PC = some (op,align) →
      Retired E P p op align → BranchWord op.encode ∨ SiteProof P p op.encode) :
    ∃ xs ks os, PathOf (cycleEdge main) k s xs ks os k t ∧ xs.length = n ∧
      (∀ p ∈ xs, Within E p) ∧
      ∀ p ∈ xs, ∀ w, Cursor E.code p.pre p.pre.regs._PC w → OrdinaryRow P p w := by
  obtain ⟨xs,ks,os,path,len,each⟩ := log.visits main k
  refine ⟨xs,ks,os,path,len,fun p hp => (each p hp).1,?_⟩
  intro p hp w cur
  obtain ⟨_,_,op,align,pc,r⟩ := each p hp
  rw [cursorWordEq (E := E) cur r.cursor]
  exact ⟨r.plain,r.nr,decode p op align pc r⟩

/-- The first-return condition identifies all visits and their order without
assuming the return count. The card certifies its entry instruction separately. -/
theorem recordedReturningRows (log : Recorded plan E P n s t) (main : Nat) (k : LinuxK)
    (decode : ∀ (p : RunStep) (op : Listing.Op) (align : Nat), plan p.pre.regs._PC = some (op,align) →
      Retired E P p op align → BranchWord op.encode ∨ SiteProof P p op.encode)
    (stop : t.regs._PC = E.ret) :
    ∀ m u, Run E m s u → u.regs._PC = E.ret →
      ∀ xs ks os, PathOf (cycleEdge main) k s xs ks os k u → xs.length = m →
      (∀ p ∈ xs, Within E p) →
      ∀ p ∈ xs.tail, ∀ w, Cursor E.code p.pre p.pre.regs._PC w → OrdinaryRow P p w := by
  obtain ⟨_,_,_,original,_,inside,rows⟩ := recordedRows log main k decode
  intro m u _ done xs ks os path _ each
  rw [sameReturningSteps path original each inside done stop]
  exact fun p hp => rows p (List.mem_of_mem_tail hp)

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
