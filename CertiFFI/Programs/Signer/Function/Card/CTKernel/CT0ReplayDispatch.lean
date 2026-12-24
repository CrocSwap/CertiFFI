/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0RecordedPlacement

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ReplayPlan
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Entry
open IsaWitness.Std OSWitness.Machine
open CT0Recorded CT0Route
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem replayCtFeIsZero : Prefix CtFeIsZero.listing CtFeIsZero.count := by replay_prefix
theorem replayCtFeNorm : Prefix CtFeNorm.listing CtFeNorm.count := by replay_prefix
theorem replayCtFeCmov : Prefix CtFeCmov.listing CtFeCmov.count := by replay_prefix
theorem replayCtGeCmov : Prefix CtGeCmov.listing CtGeCmov.count := by replay_prefix
theorem replayCtTableSelect : Prefix CtTableSelect.listing CtTableSelect.count := by replay_prefix

def Dispatch (plan : AccessPlan) :=
  ∀ {E : Env} {P : VA → Prop} (p : RunStep) (op : Listing.Op) (d : Nat),
    plan p.pre.regs._PC = some (op,d) → Retired E P p op d →
    OrdinaryRow P p op.encode

/-- The generator assigns alignment by word, even for repeated encodings.
Only the direction from mapped PCs to certified words is needed here. -/
theorem dispatchAt {plan : AccessPlan} {ls : List Listing.Text}
    (align : Listing.Text → Nat → Nat)
    (hit : ∀ pc op d, plan pc = some (op,d) →
      ∃ l ∈ ls, ∃ k < l.count, op = l.op k ∧ d = align l k)
    (all : ∀ l ∈ ls, Prefix l l.count (align l)) : Dispatch plan := by
  intro E P p op d atPC recd
  obtain ⟨l,mem,k,hk,rfl,rfl⟩ := hit _ _ _ atPC
  exact all l mem k hk recd

theorem dispatchPlanAt (c : Context) {ls : List Listing.Text}
    {width : Listing.Text → Nat → Nat}
    (all : ∀ l ∈ ls, Prefix l l.count (width l)) : Dispatch (planAt c width ls) := by
  refine dispatchAt width ?_ all
  intro pc op d hit
  obtain ⟨l,mem,k,hk,_,eq⟩ := planAt_hit hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨l,mem,k,hk,rfl,rfl⟩

theorem dispatch (c : Context) {ls : List Listing.Text}
    (all : ∀ l ∈ ls, Prefix l l.count) : Dispatch (planFor c (fun _ => 8) ls) := by
  intro E P p op d atPC recd
  obtain ⟨l,mem,k,hk,_,eq⟩ := planFor_hit atPC
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact all l mem k hk recd

theorem zeroReplay (c : Context) : Dispatch (zeroPlan c) := by
  apply dispatch
  intro l mem
  simp only [zeroListings,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact replayCtFeNorm
  exact replayCtFeIsZero

theorem tableReplay (c : Context) : Dispatch (tablePlan c) := by
  apply dispatch
  intro l mem
  simp only [tableListings,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact replayCtGeCmov
  · exact replayCtFeCmov
  exact replayCtTableSelect

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ReplayPlan
end
