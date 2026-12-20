/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.StackSites
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.BlockSites
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.FrontSites
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.SiteFetch
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.CalleeDispatch
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.CallerRegisters
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.CsincSite

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
set_option autoImplicit false
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open KitMem
variable {r : LaunchRecord} {a : IscRt} {e : IscE Scalar} {s t : State}

open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Programs.Signer.Spec.Secp256k1.Words (scalarModulus)
open CertiFFI.Card.OS.Standard (abiView)
open IsaWitness.Std.UserView.Abi (read64 addr)
variable {k : LinuxK} {xi : XI r e k s} {z u : State}
variable {y f : State}

variable {v : State}

open CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk (cycleEdge)
variable {Config : LinuxK → State → Prop}

private theorem dispatchRow {p : RunStep} {i : Nat}
    (bridge : Dispatch (SignerFootprint r) Config k s)
    (cur : (caller xi).At i p.pre) (edge : cycleEdge r.main k p .user k)
    (code : KeptPC p) (hi : i ∈ callerIndices)
    (rest : i ∈ [0,1,2,6,15,16,17,18,26,28,29,32,33,34,36,48,49,50,51] →
      SiteProof (SignerFootprint r) p (word i)) :
    CertiFFI.Card.Interrupt.Form (SignerFootprint r) Config k p := by
  have bound : ∀ j ∈ callerIndices, j < 57 := by decide +kernel
  apply bridge (.ofReady (callerReference (bound i hi) cur edge) cur.ready
    (fun _ hj => code _ hj ((callerReference (bound i hi) cur edge).byteLow hj)) cur.bt
    (nonRaiserCaller hi) (plainCaller hi)) (by
      rw [cur.ready.atPC,← SeeResetView.el0FetchPA?_seeReset]
      exact (iscBodyImage xi.image (4 * i) (by have := bound i hi; omega)).2.1)
  have groups : ∀ j ∈ callerIndices,
      j ∈ [0,1,2,6,15,16,17,18,26,28,29,32,33,34,36,48,49,50,51] ∨
      j ∈ [3,4,5,7,8,9,10,11,13,19,20,21,22,23,24,27,30,31,37,38,40,46] ∨ j = 47 ∨
      j ∈ [12,14,25,35,39,41,42,52] := by decide +kernel
  rcases groups i hi with mem|reg|rfl|control
  · exact .inl (rest mem)
  · left
    intro m a rel stop R ok h _
    exact (callerRegisters h.kit h.reads h.bt reg).atInput h.kit a
  · left
    intro m a rel stop R ok h idle
    exact csincSite h.kit h.reads h.bt idle a
  · exact .inr (.caller control)

private theorem included {i : Nat} (bounds : i < 43 ∨ 46 ≤ i ∧ i ≤ 52) :
    i ∈ callerIndices := by
  simp only [callerIndices,List.mem_append,List.mem_range,List.mem_range'_1]
  omega

variable (bridge : Dispatch (SignerFootprint r) Config k s) (w : Warm a r e s)
include bridge w

private theorem frontDispatch :
    LocalForms (caller xi) (SignerFootprint r) Config (Front (caller xi) (args e.a r.base s)) 0 15 := by
  intro i lo hi p row code clean edge
  apply dispatchRow bridge row.cur edge code (included (by omega))
  intro access m a₀ rel stop R ok h _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at access
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 6 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact memory0 w h row (clean (by decide))
  · exact memory1 w h row (clean (by decide))
  · exact memory2 w h row (clean (by decide))
  · exact memory6 w h row (clean (by decide))

private theorem saveDispatch :
    LocalForms (caller xi) (SignerFootprint r) Config (Saving (caller xi) (mainArgs r e s)) 13 24 [13,14,15,16] := by
  intro i lo hi p row code clean edge
  apply dispatchRow bridge row.cur edge code (included (by omega))
  intro access m a₀ rel stop R ok h _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at access
  have cases : i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact memory15 w h row
  · exact memory16 w h row
  · exact memory17 w h row
  · exact memory18 w h row

private theorem payloadDispatch (alloc : Allocated xi a u t) :
    LocalForms (caller xi) (SignerFootprint r) Config (Building (caller xi) (blockArgs r t)) 0 10 [0,6,8] := by
  intro i lo hi p row code clean edge
  apply dispatchRow bridge row.cur edge code (included (by omega))
  intro access m a₀ rel stop R ok h _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at access
  have cases : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact memory26 w h alloc row
  · exact memory28 w h alloc row (clean (by decide))
  · exact gotSite w row h.gpr (clean (by decide)) h.kit h.ldst h.bt (h.calls _ _) (h.late _ _)
  · exact memory32 w h alloc row
  · exact memory33 w h row (clean (by decide))
  · exact memory34 w h alloc row

private theorem releaseDispatch (cmp : Compared xi a u t z y) :
    LocalForms (caller xi) (SignerFootprint r) Config (Releasing (caller xi) (releaseArgs r y)) 0 6 := by
  intro i lo hi p row code clean edge
  apply dispatchRow bridge row.cur edge code (included (by omega))
  intro access m a₀ rel stop R ok h _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at access
  have cases : i = 0 := by omega
  rcases cases with rfl
  · exact memory36 w h cmp row (clean (by decide))

private theorem restoreDispatch :
    LocalForms (caller xi) (SignerFootprint r) Config (Leaving (caller xi) (tailArgs r e s v)) 0 8 := by
  intro i lo hi p row code clean edge
  apply dispatchRow bridge row.cur edge code (included (by unfold Tail.idx; split <;> omega))
  intro access m a₀ rel stop R ok h _
  simp only [List.mem_cons,List.not_mem_nil,or_false,Tail.idx] at access
  have cases : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by split at access <;> omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact memory48 w h row (clean (by decide))
  · exact memory49 w h row (clean (by decide))
  · exact memory50 w h row (clean (by decide))
  · exact memory51 w h row (clean (by decide))

theorem dispatchedForms : IscForms xi a Config where
  reject _ := frontDispatch bridge w
  guard _ i lo hi := frontDispatch bridge w i lo (by omega)
  save := saveDispatch bridge w
  alloc x := bridge.alloc x (by
    intro i hi
    rw [Callees.pcAt_lt _ hi,← SeeResetView.el0FetchPA?_seeReset]
    exact (warmImage xi.image (4 * i) (by change 4 * i < 108; omega)).2.1)
  payload alloc := payloadDispatch bridge w alloc
  compare h := h.forms w bridge.comparator
  release h := releaseDispatch bridge w h
  free x := bridge.free x (by
    intro i hi
    rw [← SeeResetView.el0FetchPA?_seeReset]
    rcases Callees.pathWord _ hi with ⟨pc,bound,_⟩ | ⟨pc,bound,_⟩
    · rw [pc]
      exact (objImage xi.image (4 * FreeObj.idx i) (by omega)).2.1
    · rw [pc]
      exact (localFreeImage xi.image (4 * (FreeObj.idx i - 100)) (by omega)).2.1)
  restore _ := restoreDispatch bridge w

include xi in
theorem dispatchedCoverage : Coverage r.main (SignerFootprint r) Config k s e.ret :=
  IscForms.coverage w (dispatchedForms (xi := xi) bridge w)

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
