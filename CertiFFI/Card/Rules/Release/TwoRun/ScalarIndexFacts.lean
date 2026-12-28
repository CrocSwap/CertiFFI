/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunScalarIndexFacts
public import CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarLoadFacts
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarStoreFacts
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex
public import CertiFFI.Card.Rules.Release.TwoRun.LdpExactFacts

/-! Sufficient machine and translation facts for scalar stack and post-index accesses. -/
open IsaWitness.Release.TwoRun.LdpHcallReady (dataMemoryBacked_seeSet)
open IsaWitness.Release.TwoRun.ScalarIndex (Op Ready addr n seen start start_mem start_regs tc)
open IsaWitness.Release.Export.ReadReadyView (inScope_of_view readAt_of_view translate_unaligned_eq)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex
open IsaWitness.Release.TwoRun IsaWitness.Release.TwoRun.LdpScope
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export.KitStore IsaWitness.Release.Export.KitStoreExact IsaWitness.Release.Export.KitTwoRunStep
open CertiFFI.Card.Rules.Std.Cycle IsaWitness.Std.Cycle
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open LdpHcallReady IsaWitness.Release.Export.ReadReadyView
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

variable {pub : Nat → Prop} {va : BitVec 64} {s : State} {len : Nat}

namespace Read
open IsaWitness.Release.TwoRun.ScalarIndex.Read (Facts Mode Normal Prepared desc)
open ReadReadyViewTc

theorem Mode.move {t : State} (h : Mode va len s) (v : ViewKeep.ViewKeep s t) : Mode va len t := by
  rcases h with a|⟨sz,e,w⟩
  · exact .inl a
  refine .inr ⟨sz,e,?_,fun i hi => v.leaf _ (w.normal i hi)⟩
  intro i hi
  rw [v.readByte]
  exact w.bytes i hi

theorem Facts.starting (x : Op) (h : Facts pub va len s) : Facts pub va len (start x s) := by
  have a := ldpScope_see x.form.seeIndex h.scope
  let viewed := {s with regs := Register.SEE.set x.form.seeIndex s.regs}
  have r : (start x s).regs = viewed.regs := start_regs x s
  have m : (start x s).mem = viewed.mem := start_mem x s
  have w := ViewKeep.viewKeep_sameRegs (s := {s with regs := Register.SEE.set x.form.seeIndex s.regs}) r m
  refine ⟨ldpScope_regs_mem r m a, IsaWitness.Release.TwoRun.DataBackedFrame.dataMemoryBacked_sameRegs r m
    (IsaWitness.Release.TwoRun.LdpReadFacts.bigEndPre_of_userCtx a.1.abortReady.phase.1.user)
    (dataMemoryBacked_seeSet _ h.backed), h.low, ?_, h.size, CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex.Read.Mode.move (CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex.Read.Mode.move h.mode (ViewKeep.viewKeep_seeSet s x.form.seeIndex)) w,
    w.sep ((ViewKeep.viewKeep_seeSet s x.form.seeIndex).sep h.sep)⟩
  rw [w.readByte,(ViewKeep.viewKeep_seeSet s x.form.seeIndex).readByte]
  exact h.byte

theorem Facts.ready {x : Op} (h : Facts pub (addr x s) (n x) s)
    (a : Ready x s) : Prepared x s pub := by
  refine ⟨a,h.size.imp_right (fun e => Or.inr e),?_⟩
  intro D
  unfold desc
  rw [← show (start x s).regs = (seen x s).regs from IsaWitness.Release.Export.KitScalarExact.regs _ _ _ _]
  have r := Facts.starting x h
  by_cases al : isAligned (addr x s) (n x) = true
  · exact .inl ⟨al,r.access al (tc x) D⟩
  obtain ⟨size,events,v⟩ := r.mode.resolve_left al
  exact .inr ⟨al,size,events,r.scope,r.backed,r.sep,by rw [← size]; exact r.low,v,tc x,D,rfl⟩

/-! Readiness for a four-byte access, including a split across pages. -/

variable {acc : AccessDescriptor} {t : State}

theorem Normal.same (h : Normal pub va acc s) (hr : t.regs = s.regs) (hm : t.mem = s.mem) :
    Normal pub va acc t := by
  have v := ViewKeep.viewKeep_sameRegs hr hm
  refine ⟨ldpScope_regs_mem hr hm h.scope,IsaWitness.Release.TwoRun.DataBackedFrame.dataMemoryBacked_sameRegs hr hm
    (IsaWitness.Release.TwoRun.LdpReadFacts.bigEndPre_of_userCtx h.scope.1.abortReady.phase.1.user) h.backed,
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
  refine ⟨ldpScope_applyUpdate hc hw ha h.scope,IsaWitness.Release.TwoRun.DataBackedFrame.dataMemoryBacked_leafUpdate hc ha
    (IsaWitness.Release.TwoRun.LdpReadFacts.bigEndPre_of_userCtx h.scope.1.abortReady.phase.1.user) h.backed,
    v.sep h.sep,h.low,⟨?_,fun i hi => v.leaf _ (h.window.normal i hi)⟩,h.access⟩
  intro i hi
  rw [v.readByte]
  exact h.window.bytes i hi

end Read

namespace Write
open IsaWitness.Release.TwoRun.ScalarIndex.Write (Prepared)
open IsaWitness.Release.TwoRun.ScalarStore (Facts)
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
  exact ⟨ldpScope_regs_mem r m a, IsaWitness.Release.TwoRun.DataBackedFrame.dataMemoryBacked_sameRegs r m
    (IsaWitness.Release.TwoRun.LdpReadFacts.bigEndPre_of_userCtx a.1.abortReady.phase.1.user) b,
    (h.dest.regs v.cfg rfl).regs w.cfg m, h.low,
    fun i hi => w.leaf _ (v.leaf _ (h.normal i hi)), h.size, h.align⟩

theorem ready {x : Op} (h : Facts pub (addr x s) (n x) s (n x) allow)
    (a : Ready x s) : Prepared x s := by
  refine ⟨a,h.align,?_⟩
  intro D
  have w := CertiFFI.Card.Rules.Release.TwoRun.ScalarStore.Facts.write (starting x h) (tc x) D
  rw [show (start x s).regs = (seen x s).regs from IsaWitness.Release.Export.KitScalarExact.regs _ _ _ _] at w
  exact w

end Write

end CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex
end
