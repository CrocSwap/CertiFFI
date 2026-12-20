/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Dispatch
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.AllocSites
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.FreeSites
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.CalleeRegisters
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.ComparatorRegisters
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.ComparatorMemory

public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.ReplayResidue

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State)
open Callees
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
variable {r : LaunchRecord} {P : VA → Prop} {Config : LinuxK → State → Prop}
    {k : LinuxK} {s entry : State}

private theorem comparatorRows
    (dispatch : ∀ {p w}, RowEvidence P p w →
      (IsaWitness.Std.Translate.el0FetchPA? entry p.pre.regs._PC).isSome → SiteProof P p w ∨ w = words 34 →
      CertiFFI.Card.Interrupt.Form P Config k p) : ComparatorSites P Config k entry := by
  intro i hi p got ref pair bt next start ended clean
  apply dispatch (w := words i) ⟨ref,(fun _ hi => clean _ (ref.byteLow hi)),bt,next,plainComparator hi,nonRaiserComparator hi,Words.invNoLs64,Words.invNoLs64_sub,start,ended⟩ got
  have groups : ∀ j ∈ List.range 35,
      j ∈ [0,1,12,15] ∨ j ∈ [2,3,4,5,6,7,8,9,10,11,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33] ∨
      j = 34 := by decide +kernel
  rcases groups i (List.mem_range.mpr hi) with mem|reg|rfl
  · left
    intro m a rel stop R ok h _
    exact comparatorMemory h mem pair clean
  · left
    intro m a rel stop R ok h _
    exact (comparatorRegisters h.kit h.reads h.bt reg).atInput h.kit a
  · exact .inr rfl

theorem Dispatch.comparator (dispatch : Dispatch P Config k entry) : ComparatorSites P Config k entry := by
  apply comparatorRows
  intro p w row got cases
  apply dispatch row got
  rcases cases with site | rfl
  · exact .inl site
  · exact .inr .comparator

/-- Standalone comparison never reads a system register. -/
theorem comparatorOfResidue
    (plain : ∀ {p w}, RowEvidence P p w → ReplayResidue P p w →
      (IsaWitness.Std.Translate.el0FetchPA? entry p.pre.regs._PC).isSome →
      CertiFFI.Card.Interrupt.Form P Config k p) : ComparatorSites P Config k entry := by
  apply comparatorRows
  intro p w row got cases
  refine plain row ?_ got
  rcases cases with site | rfl
  · exact site.residue
  · exact BranchWord.comparator.residue

private theorem tableCode {a : CertiFFI.Card.Walk.Table} {i : Nat} {p : RunStep} {w : BitVec 32}
    (valid : a.Valid) (hi : i < a.len) (cur : a.At s i p.pre)
    (frame : CertiFFI.Card.Rules.Release.Export.KitMem.OwnWritesView p.pre p.post
      (CertiFFI.Card.Rules.Release.Export.KitMem.TagClosed a.writes))
    (ref : CertiFFI.Card.Interrupt.Reference P p w) :
    CertiFFI.Card.Interrupt.Replay.CleanSpan p p.pre.regs._PC 4 := by
  intro j hj
  apply Eq.symm
  apply frame _ (ref.byteLow hj)
  rw [cur.pc]
  exact valid.clear i hi j hj

theorem Dispatch.alloc (dispatch : Dispatch P Config k entry) {e : Alloc.Ent}
    (x : XA r P e k s)
    (fetch : ∀ i < 27, (IsaWitness.Std.Translate.el0FetchPA? entry (e.pcAt i)).isSome) : TableForms (allocTable e) r.main P Config k s := by
  intro i hi p cur frame edge
  change i < 27 at hi
  apply dispatch (.ofReady (x.reference hi cur edge) cur.cur.ready
    (tableCode x.valid hi cur frame (x.reference hi cur edge)) cur.cur.bt (nonRaiserAlloc hi) (plainAlloc hi))
    (by rw [cur.pc]; exact fetch i hi)
  have groups : ∀ j ∈ List.range 27,
      j ∈ [0,1,10,13,14,15,17,18,19,20,22,23,24,25] ∨ j ∈ [2,4,5,6,7,8,9,11,12,21] ∨
      j ∈ [3,16,26] := by decide +kernel
  rcases groups i (List.mem_range.mpr hi) with mem|reg|control
  · left
    intro m a rel stop R ok h _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact AllocSite.memory0 h x cur
    · exact AllocSite.memory1 h x cur
    · exact AllocSite.memory10 h x cur edge
    · exact AllocSite.memory13 h x cur edge
    · exact AllocSite.memory14 h x cur
    · exact AllocSite.memory15 h x cur edge
    · exact AllocSite.memory17 h x cur edge
    · exact AllocSite.memory18 h x cur edge
    · exact AllocSite.memory19 h x cur
    · exact AllocSite.memory20 h x cur
    · exact AllocSite.memory22 h x cur
    · exact AllocSite.memory23 h x cur
    · exact AllocSite.memory24 h x cur edge
    · exact AllocSite.memory25 h x cur edge
  · left
    intro m a rel stop R ok h _
    exact (allocRegisters h.kit h.reads h.bt reg).atInput h.kit a
  · exact .inr (.alloc control)

theorem Dispatch.free (dispatch : Dispatch P Config k entry) {e : FreeObj.Ent}
    (x : XF r P e k s)
    (fetch : ∀ i < 30, (IsaWitness.Std.Translate.el0FetchPA? entry (e.pcAt i)).isSome) : TableForms (freeTable e) r.main P Config k s := by
  intro i hi p cur frame edge
  change i < 30 at hi
  apply dispatch (.ofReady (x.reference hi cur edge) cur.cur.ready
    (tableCode x.valid hi cur frame (x.reference hi cur edge)) cur.cur.bt (nonRaiserFree hi) (plainFree hi))
    (by rw [cur.pc]; exact fetch i hi)
  have groups : ∀ j ∈ List.range 30,
      j ∈ [0,12,15,16,18,22,23,24,25,27] ∨ j ∈ [1,2,4,6,9,10,11,13,14,20,26] ∨
      j ∈ [3,5,7,8,17,19,21,28,29] := by decide +kernel
  rcases groups i (List.mem_range.mpr hi) with mem|reg|control
  · left
    intro m a rel stop R ok h _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact FreeSite.memory0 h x cur edge
    · exact FreeSite.memory12 h x cur edge
    · exact FreeSite.memory15 h x cur edge
    · exact FreeSite.memory16 h x cur edge
    · exact FreeSite.memory18 h x cur edge
    · exact FreeSite.memory22 h x cur edge
    · exact FreeSite.memory23 h x cur edge
    · exact FreeSite.memory24 h x cur
    · exact FreeSite.memory25 h x cur
    · exact FreeSite.memory27 h x cur
  · left
    intro m a rel stop R ok h _
    exact (freeRegisters h.kit h.reads h.bt reg).atInput h.kit a
  · exact .inr (.free control)

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
