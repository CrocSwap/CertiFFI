/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarLoadFacts
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarStoreFacts
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex
public import CertiFFI.Card.Rules.Release.TwoRun.LdpExactFacts

/-! Sufficient machine and translation facts for scalar stack and post-index accesses. -/
open IsaWitness.Release.Export.ReadReadyView (inScope_of_view readAt_of_view translate_unaligned_eq)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex
open IsaWitness.Release.TwoRun IsaWitness.Release.TwoRun.LdpScope
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export KitStore KitStoreExact KitTwoRunStep
open CertiFFI.Card.Rules.Std.Cycle IsaWitness.Std.Cycle
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open LdpHcallReady ReadReadyView
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads



variable {pub : Nat → Prop} {va : BitVec 64} {s : State} {len : Nat}

theorem start_regs (x : Op) (s : State) :
    (start x s).regs = Register.SEE.set x.form.seeIndex s.regs :=
  (KitScalarExact.regs _ _ _ _).trans (KitTwoRunStep.skipState_regs _ _)

theorem start_mem (x : Op) (s : State) : (start x s).mem = s.mem := by
  unfold start KitScalarExact.start KitScalarExact.front seen
  simp only [skipState_mem]

namespace Read
open ReadReadyViewTc

theorem Mode.move {t : State} (h : Mode va len s) (v : ViewKeep.ViewKeep s t) : Mode va len t := by
  rcases h with a|⟨sz,e,w⟩
  · exact .inl a
  refine .inr ⟨sz,e,?_,fun i hi => v.leaf _ (w.normal i hi)⟩
  intro i hi
  rw [v.readByte]
  exact w.bytes i hi

structure Facts (pub : Nat → Prop) (va : BitVec 64) (len : Nat) (s : State) : Prop where
  scope : LdpScope pub 0 s
  backed : DataMemoryBacked s
  low : va.toNat + len ≤ 2 ^ 55
  byte : (el0ReadByte? s va).isSome
  size : len = 1 ∨ len = 4 ∨ len = 8
  mode : Mode va len s
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s

theorem Facts.starting (x : Op) (h : Facts pub va len s) : Facts pub va len (start x s) := by
  have a := ldpScope_see x.form.seeIndex h.scope
  let viewed := {s with regs := Register.SEE.set x.form.seeIndex s.regs}
  have r : (start x s).regs = viewed.regs := start_regs x s
  have m : (start x s).mem = viewed.mem := start_mem x s
  have w := ViewKeep.viewKeep_sameRegs (s := {s with regs := Register.SEE.set x.form.seeIndex s.regs}) r m
  refine ⟨ldpScope_regs_mem r m a, DataBackedFrame.dataMemoryBacked_sameRegs r m
    (LdpReadFacts.bigEndPre_of_userCtx a.1.abortReady.phase.1.user)
    (dataMemoryBacked_seeSet _ h.backed), h.low, ?_, h.size, (h.mode.move (ViewKeep.viewKeep_seeSet s x.form.seeIndex)).move w,
    w.sep ((ViewKeep.viewKeep_seeSet s x.form.seeIndex).sep h.sep)⟩
  rw [w.readByte,(ViewKeep.viewKeep_seeSet s x.form.seeIndex).readByte]
  exact h.byte

theorem Facts.access (h : Facts pub va len s) (aligned : isAligned va len = true) (tag : Bool) (D : AccessDescriptor) :
    ScalarLoad.Backed s va len
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tag D s.regs) := by
  obtain ⟨c,pa,u,cfg,_,hit,_⟩ := readAt_of_view (al := true) h.byte (by simp)
  obtain ⟨_,I⟩ := inScope_of_ldpScope h.scope D
  have i := inScope_of_view h.backed
    (accScope_accGPR0T tag D s.regs h.scope.2.1.1 h.scope.2.1.2)
    (machineScope_of_inScope I h.scope.1.el20 rfl rfl) (dataLoadAcc_accGPR0T tag D s.regs)
    cfg h.low 0 (by have := h.size; omega)
  have off : va.toNat % 4096 + len ≤ 4096 := by
    have al := aligned
    simp only [isAligned,beq_iff_eq] at al
    rcases h.size with rfl|rfl|rfl <;> omega
  obtain ⟨_,_,_,single⟩ := IsaWitness.Std.UserView.okResult_singleton _ pa u hit
  refine ⟨c,by simp at i; exact i,?_⟩
  intro alt ha
  change alt ∈ (translate c (memOf s) ⟨false,true,false,true⟩ va).alts at ha
  have ha' := ha
  rw [single,List.mem_singleton] at ha
  subst alt
  exact ⟨_,_,_,_,rfl,TwoRunLdpScope.quantity_backed h.backed cfg rfl off _ ha' pa _ _ _ rfl⟩

theorem Facts.ready {x : Op} (h : Facts pub (addr x s) (n x) s)
    (a : Ready x s) : Prepared x s pub := by
  refine ⟨a,h.size.imp_right (fun e => Or.inr e),?_⟩
  intro D
  unfold desc
  rw [← show (start x s).regs = (seen x s).regs from KitScalarExact.regs _ _ _ _]
  have r := h.starting x
  by_cases al : isAligned (addr x s) (n x) = true
  · exact .inl ⟨al,r.access al (tc x) D⟩
  obtain ⟨size,events,v⟩ := r.mode.resolve_left al
  exact .inr ⟨al,size,events,r.scope,r.backed,r.sep,by rw [← size]; exact r.low,v,tc x,D,rfl⟩

/-! Readiness for a four-byte access, including a split across pages. -/

variable {acc : AccessDescriptor} {t : State}

theorem Normal.same (h : Normal pub va acc s) (hr : t.regs = s.regs) (hm : t.mem = s.mem) :
    Normal pub va acc t := by
  have v := ViewKeep.viewKeep_sameRegs hr hm
  refine ⟨ldpScope_regs_mem hr hm h.scope,DataBackedFrame.dataMemoryBacked_sameRegs hr hm
    (LdpReadFacts.bigEndPre_of_userCtx h.scope.1.abortReady.phase.1.user) h.backed,
    v.sep h.sep,h.low,⟨?_,fun i hi => v.leaf _ (h.window.normal i hi)⟩,?_⟩
  · intro i hi
    rw [v.readByte]
    exact h.window.bytes i hi
  rw [hr]
  exact h.access

theorem Normal.updated (h : Normal pub va acc s)
    {addr : BitVec 64} {c : Cfg} {req : IsaWitness.Std.Translate.Access} {alt : Alt}
    (hc : cfgAt s addr = some c) (hw : req.write = false)
    (ha : alt ∈ (translate c (memOf s) req addr).alts) :
    Normal pub va acc {s with mem := applyUpdate c.ee s.mem alt.update} := by
  have v := ViewKeep.viewKeep_leafUpdate hc ha h.sep
  refine ⟨ldpScope_applyUpdate hc hw ha h.scope,DataBackedFrame.dataMemoryBacked_leafUpdate hc ha
    (LdpReadFacts.bigEndPre_of_userCtx h.scope.1.abortReady.phase.1.user) h.backed,
    v.sep h.sep,h.low,⟨?_,fun i hi => v.leaf _ (h.window.normal i hi)⟩,h.access⟩
  intro i hi
  rw [v.readByte]
  exact h.window.bytes i hi

theorem Normal.byteScope (h : Normal pub va acc s) (i : Nat) (hi : i < 4) (flag : Bool) :
    let addr := va + BitVec.ofNat 64 i
    ∃ c, InScope s addr acc c ∧
      ∀ alt ∈ (translate c (memOf s) (accessOf acc flag) addr).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧
          isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
            ((applyUpdate c.ee s.mem alt.update).get? pa).isSome := by
  obtain ⟨tag,D,rfl⟩ := h.access
  intro addr
  let ac := IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tag D s.regs
  obtain ⟨_,I⟩ := inScope_of_ldpScope h.scope D
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (h.backed.cfg va)
  have scope := inScope_of_view h.backed
    (accScope_accGPR0T tag D s.regs h.scope.2.1.1 h.scope.2.1.2)
    (machineScope_of_inScope I h.scope.1.el20 rfl rfl) (dataLoadAcc_accGPR0T tag D s.regs)
    hc h.low i hi
  obtain ⟨d,pa,u,hd,_,hit,ram,back⟩ := readAt_of_view (al := true) (h.window.bytes i hi) (by simp)
  have eq := Option.some.inj (scope.cfg.symm.trans hd)
  subst d
  have ok : okResult (translate c (memOf s) (accessOf ac flag) addr) = some (pa,u) := by
    cases flag
    · change okResult (translate c (memOf s) ⟨false,true,false,false⟩ addr) = _
      rw [translate_unaligned_eq c _ addr (h.window.normal i hi c hd)]
      exact hit
    exact hit
  obtain ⟨_,_,_,single⟩ := IsaWitness.Std.UserView.okResult_singleton _ pa u ok
  refine ⟨c,scope,?_⟩
  intro alt ha
  have bound := h.backed.pageBacked addr c hd (accessOf ac flag) rfl alt ha
  change alt ∈ (translate c (memOf s) (accessOf ac flag) addr).alts at ha
  rw [single,List.mem_singleton] at ha
  subst alt
  have b := (bound pa _ _ _ rfl).1
  unfold pageBase at b
  exact ⟨_,_,_,_,rfl,ram,by omega,back⟩

theorem Normal.quantity (h : Normal pub va acc s) (hq : inQuantity16 va 4) (flag : Bool) :
    ∃ c, InScope s va acc c ∧
      ∀ alt ∈ (translate c (memOf s) (accessOf acc flag) va).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧
          (∀ i < 4, isMMIO (pa + i) = false) ∧ pa + 4 ≤ 2 ^ 56 ∧
          ∀ i < 4, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome := by
  have low := h.low
  have h16 := IsaWitness.ModelIface.Arch.S3Straddle.Facts.inQuantity16_toNat
    (hMF := inferInstance) hq (by omega) (by omega)
  have b := h.byteScope 0 (by decide) flag
  simp only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] at b
  obtain ⟨c,scope,alts⟩ := b
  refine ⟨c,scope,?_⟩
  intro alt ha
  obtain ⟨pa,a,g,p,out,_⟩ := alts alt ha
  have no : (accessOf acc flag).fetch = false := by
    obtain ⟨tag,D,rfl⟩ := h.access
    rfl
  exact ⟨pa,a,g,p,out,TwoRunLdpScope.quantity_backed h.backed scope.cfg no (by omega)
    alt ha pa a g p out⟩

end Read

namespace Write
variable {allow : Nat → Prop}
open ScalarStore (Facts)

theorem starting (x : Op) (h : Facts pub va len s len allow) : Facts pub va len (start x s) len allow := by
  let viewed := {s with regs := Register.SEE.set x.form.seeIndex s.regs}
  have r : (start x s).regs = viewed.regs := start_regs x s
  have m : (start x s).mem = viewed.mem := start_mem x s
  have a : LdpScope pub 0 viewed := ldpScope_see _ h.scope
  have b : DataMemoryBacked viewed := dataMemoryBacked_seeSet _ h.backed
  have v := ViewKeep.viewKeep_seeSet s x.form.seeIndex
  have w := ViewKeep.viewKeep_sameRegs r m
  exact ⟨ldpScope_regs_mem r m a, DataBackedFrame.dataMemoryBacked_sameRegs r m
    (LdpReadFacts.bigEndPre_of_userCtx a.1.abortReady.phase.1.user) b,
    (h.dest.regs v.cfg rfl).regs w.cfg m, h.low,
    fun i hi => w.leaf _ (v.leaf _ (h.normal i hi)), h.size, h.align⟩


theorem ready {x : Op} (h : Facts pub (addr x s) (n x) s (n x) allow)
    (a : Ready x s) : Prepared x s := by
  refine ⟨a,h.align,?_⟩
  intro D
  have w := (starting x h).write (tc x) D
  rw [show (start x s).regs = (seen x s).regs from KitScalarExact.regs _ _ _ _] at w
  exact w

end Write


end CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex
end
