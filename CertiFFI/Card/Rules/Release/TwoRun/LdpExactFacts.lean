/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.ReadReadyViewTc
public import CertiFFI.Card.Rules.Release.TwoRun.LdpExact
public import CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts

/-! Sufficient machine and translation facts for a paired read through SP or a GPR. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.LdpExact
open IsaWitness.Release.TwoRun IsaWitness.Release.TwoRun.LdpScope
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export KitLdpExact KitTwoRunStep

open CertiFFI.Card.Rules.Std.Cycle IsaWitness.Std.Cycle
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open LdpHcallReady ReadReadyView ReadReadyViewTc
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.modelFacts_Add_PairReads


/-- The machine scope may be obtained at a different aligned address.
All data, bounds and memory-type hypotheses refer to the actual read address. -/
structure FactsAt (pub : Nat → Prop) (anchor va : BitVec 64) (s : State) : Prop where
  scope : LdpScope pub anchor s
  backed : DataMemoryBacked s
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s
  low : va.toNat + 16 ≤ 2 ^ 55
  bytes : ∀ i < 16, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome
  normal : ∀ i < 16, NormalLeaf s (va + BitVec.ofNat 64 i)

/-- Aligned callers use the read address itself for the machine scope. -/
abbrev Facts (pub : Nat → Prop) (va : BitVec 64) := FactsAt pub va va

variable {anchor : BitVec 64} {pub : Nat → Prop} {va : BitVec 64} {s : State}

theorem FactsAt.starting (x : Op) (h : FactsAt pub anchor va s) : FactsAt pub anchor va (start x s) := by
  have r : (start x s).regs = (seen x s).regs := by
    unfold start
    rw [enter_eq,KitTwoRunStep.skipState_regs]
  have m : (start x s).mem = (seen x s).mem := by
    unfold start
    rw [enter_eq,skipState_mem]
  have a : LdpScope pub anchor (seen x s) := ldpScope_see _ h.scope
  have b : DataMemoryBacked (seen x s) := dataMemoryBacked_seeSet _ h.backed
  have v := ViewKeep.viewKeep_seeSet s x.form.seeIndex
  have w := ViewKeep.viewKeep_sameRegs r m
  refine ⟨ldpScope_regs_mem r m a, DataBackedFrame.dataMemoryBacked_sameRegs r m
    (LdpReadFacts.bigEndPre_of_userCtx a.1.abortReady.phase.1.user) b,
    w.sep (v.sep h.sep), h.low, ?_, fun i hi => w.leaf _ (v.leaf _ (h.normal i hi))⟩
  intro i hi
  rw [w.readByte,seen,v.readByte]
  exact h.bytes i hi

theorem scopeTag {D : AccessDescriptor} {r : Regs} {c : Cfg} (tc : Bool)
    (i : InScope s va (IsaWitness.Std.Mem.accGPR0 .MemOp_LOAD false false true D r) c) :
    InScope s va (IsaWitness.Std.Mem.accGPR0 .MemOp_LOAD false false tc D r) c :=
  ⟨i.cfg,i.el0,i.nonsecure,i.kind,i.plain,i.s1on,i.execEL0,i.aarch64,i.aa64el0,i.noA32,
    i.curSS,i.noSPE,i.debugQuiet,i.descMem⟩

theorem FactsAt.aligned (tc : Bool) (h : Facts pub va s) : PairAlignedInScopeAtP va 16 tc s := by
  refine ⟨h.scope.2.2.1,?_⟩
  intro D r ok
  have b := h.scope.2.2.2 D r ok
  constructor
  · intro qty
    obtain ⟨c,i,k⟩ := b.1 qty
    exact ⟨c,scopeTag tc i,k⟩
  · intro qty
    obtain ⟨c,d,i,k,j⟩ := b.2 qty
    refine ⟨c,d,scopeTag tc i,k,?_⟩
    intro alt ha
    obtain ⟨i',k'⟩ := j alt ha
    exact ⟨scopeTag tc i',k'⟩

theorem FactsAt.read (h : FactsAt pub anchor va s) (tc : Bool) (D : AccessDescriptor) :
    ReadReady s va (IsaWitness.Std.Mem.accGPR0 .MemOp_LOAD false false tc D s.regs) 16 true := by
  obtain ⟨_,I⟩ := inScope_of_ldpScope h.scope D
  exact readReady_of_view s va _ 16 true h.backed h.scope.1.memPrem h.sep
    (dataLoadAcc_accGPR0T tc D s.regs)
    (accScope_accGPR0T tc D s.regs h.scope.2.1.1 h.scope.2.1.2)
    (machineScope_of_inScope I h.scope.1.el20 rfl rfl) h.bytes
    (fun _ i hi => unalignedReadOk_of_normal (h.bytes i hi) (h.normal i hi))
    (by decide) (by decide)
    (by intro he; cases tc <;> simp [IsaWitness.Std.Mem.accGPR0, IsaWitness.Std.Mem.accGPR] at he)
    h.low

theorem FactsAt.ready {x : Op} (h : FactsAt pub anchor (addr x s) s)
    (user : UserReady x.form s) (off : Debug.Off s) (bti : btiFault (seen x s) = false)
    (sp : x.rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (seen x s).regs = false) :
    Ready x s := by
  refine ⟨user,off,bti,sp,h.scope.1.memPrem.lse2,?_⟩
  intro D
  have w := (h.starting x).read x.tag D
  have eq : (start x s).regs = (seen x s).regs := by
    unfold start
    rw [enter_eq,KitTwoRunStep.skipState_regs]
  rw [eq] at w
  exact w

end CertiFFI.Card.Rules.Release.TwoRun.LdpExact
end
