/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.LdpExactFacts

/-! Normal-memory paired loads at arbitrary byte offsets. -/
open IsaWitness.Release.Export.ReadReadyView (inScope_of_view readAt_of_view translate_unaligned_eq)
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
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads


/-- Use the original machine scope for aligned pairs. For crossing pairs only
the machine-wide fields of the scope at zero are used. -/
def scopeAddress (va : BitVec 64) := if va.toNat % 8 = 0 then va else 0

abbrev NormalFacts (pub : Nat → Prop) (va : BitVec 64) := FactsAt pub (scopeAddress va) va

def NormalEvents : Prop := PairEvents (fun pub va _ => NormalFacts pub va)

variable {pub : Nat → Prop} {va anchor : BitVec 64} {s t : State}

theorem FactsAt.same (h : FactsAt pub anchor va s) (hr : t.regs = s.regs) (hm : t.mem = s.mem) :
    FactsAt pub anchor va t := by
  have v := ViewKeep.viewKeep_sameRegs hr hm
  refine ⟨ldpScope_regs_mem hr hm h.scope,DataBackedFrame.dataMemoryBacked_sameRegs hr hm
    (LdpReadFacts.bigEndPre_of_userCtx h.scope.1.abortReady.phase.1.user) h.backed,
    v.sep h.sep,h.low,?_,fun i hi => v.leaf _ (h.normal i hi)⟩
  intro i hi
  rw [v.readByte]
  exact h.bytes i hi

theorem FactsAt.updated (h : FactsAt pub anchor va s)
    {addr : BitVec 64} {c : Cfg} {acc : Access} {alt : Alt}
    (hc : cfgAt s addr = some c) (hw : acc.write = false)
    (ha : alt ∈ (translate c (memOf s) acc addr).alts) :
    FactsAt pub anchor va {s with mem := applyUpdate c.ee s.mem alt.update} := by
  have v := ViewKeep.viewKeep_leafUpdate hc ha h.sep
  refine ⟨ldpScope_applyUpdate hc hw ha h.scope,DataBackedFrame.dataMemoryBacked_leafUpdate hc ha
    (LdpReadFacts.bigEndPre_of_userCtx h.scope.1.abortReady.phase.1.user) h.backed,
    v.sep h.sep,h.low,?_,fun i hi => v.leaf _ (h.normal i hi)⟩
  intro i hi
  rw [v.readByte]
  exact h.bytes i hi

/-- Byte translations stay successful whichever alignment attribute the device-page
choice selects. This argument is local to one byte and permits page crossings. -/
theorem FactsAt.byteScope (h : FactsAt pub anchor va s) (tc : Bool) (D : AccessDescriptor)
    (r : Regs) (hr : AccRegsOk r) :
    let ac := IsaWitness.Std.Mem.accGPR0 .MemOp_LOAD false false tc D r
    ∀ i < 16, ∀ flag : Bool, let addr := va + BitVec.ofNat 64 i
      ∃ c, InScope s addr ac c ∧
        ∀ alt ∈ (translate c (memOf s) (accessOf ac flag) addr).alts,
          ∃ pa a g p, alt.outcome = .ok pa a g p ∧
            isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
            ((applyUpdate c.ee s.mem alt.update).get? pa).isSome := by
  intro ac i hi flag addr
  obtain ⟨_,I⟩ := inScope_of_ldpScope h.scope D
  have cfg := Option.isSome_iff_exists.mp (h.backed.cfg va)
  obtain ⟨c,hc⟩ := cfg
  have scope := inScope_of_view h.backed (accScope_accGPR0T tc D r hr.1 hr.2)
    (machineScope_of_inScope I h.scope.1.el20 rfl (hr.1.trans h.scope.2.1.1.symm))
    (dataLoadAcc_accGPR0T tc D r) hc h.low i hi
  obtain ⟨d,pa,u,hd,_,hit,ram,back⟩ := readAt_of_view (al := true) (h.bytes i hi) (by simp)
  have eq := Option.some.inj (scope.cfg.symm.trans hd)
  subst d
  have ok : okResult (translate c (memOf s) (accessOf ac flag) addr) = some (pa,u) := by
    cases flag
    · change okResult (translate c (memOf s) ⟨false,true,false,false⟩ addr) = _
      rw [translate_unaligned_eq c _ addr (h.normal i hi c hd)]
      exact hit
    exact hit
  obtain ⟨_,_,_,single⟩ := IsaWitness.Std.UserView.okResult_singleton _ pa u ok
  refine ⟨c,scope,?_⟩
  intro alt ha
  have bound := h.backed.pageBacked addr c hd (accessOf ac flag) rfl alt ha
  rw [single,List.mem_singleton] at ha
  subst alt
  have b := (bound pa _ _ _ rfl).1
  unfold pageBase at b
  exact ⟨_,_,_,_,rfl,ram,by omega,back⟩

end CertiFFI.Card.Rules.Release.TwoRun.LdpExact
end
