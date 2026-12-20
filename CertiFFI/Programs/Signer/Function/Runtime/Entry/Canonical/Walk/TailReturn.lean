/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.RestorePair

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
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open KitL1 IsaWitness.Std.UserView Tail
variable {C : Context} {q : Tail.Ent} {s t : State} {i : Nat}

theorem restore49 (h : Leaving C q 4 s) (al : q.sp.toNat % 16 = 0)
    (site : ReadSite s (q.sp + 16#64) 8 q.saved[23]) :
    ∃ t, C.Read 1 s t ∧ Leaving C q 5 t := by
  have cur : C.At 49 s := h.cur
  have hw : Continues (word 49) := ⟨hav_49,by decide⟩
  have sp : s.regs.SP_EL0 = q.sp := h.sp
  have addr : KitLdpPost.baseVal x49.Rn s.regs + Forms.LoadStore.LdrImmU.offset x49 =
      q.sp + 16#64 := by
    change s.regs.SP_EL0 + 16#64 = _
    rw [sp]
  obtain ⟨t,_,_,r⟩ := ldr cur.ready x49 (by decide +kernel) (by decide +kernel) (by decide) q.saved[23]
    (ReadSite.guard (sz := Forms.LoadStore.LdrImmU.dsz x49) site cur hw (by decide +kernel)
      (fun _ => by rwa [sp]) (by decide) addr)
  obtain ⟨run,next⟩ := loaded cur (by decide) hw static_50 r
  exact ⟨t,run,next,by rw [r.gpr,h.g];rfl,r.kept.1.1.trans h.sp⟩

theorem return52 (h : Leaving C q 7 s) (link : q.saved[30] = C.ret)
    (low : C.ret.toNat < 2^55) :
    ∃ t, C.Read 1 s t ∧ CardReturned C.ret t ∧ t.regs.gpr = q.gAt 7 ∧
      t.regs.SP_EL0 = q.sp + 64#64 := by
  have cur : C.At 52 s := h.cur
  have lr : s.regs.gpr[30] = C.ret := by
    rw [h.g];simp [Tail.Ent.gAt,Tail.Ent.stepG,link]
  have guard : RetGuard s (word 52) x52 :=
    ⟨by decide +kernel,by decide +kernel,by decide +kernel,hav_52,cur.bt,cur.sep,rfl,by rwa [lr]⟩
  obtain ⟨t,_,el,r⟩ := SealWitness.Path.ret cur.ready guard
  refine ⟨t,Chunk.one cur.ready (C.miss (by decide)) hav_52 r.cycle r.extra r.vec ?_,
    ⟨el,r.pc.trans lr⟩,r.gpr.trans h.g,r.sp.trans h.sp⟩
  intro x _ _
  rw [r.frame,el0ReadByte_seeReset]

structure Restores (q : Tail.Ent) (s : State) : Prop where
  aligned : q.sp.toNat % 16 = 0
  fp : ReadSite s q.sp 16 (SvebM1b.pair16 q.saved[29] q.saved[30])
  last : ReadSite s (q.sp + 16#64) 8 q.saved[23]
  mid : ReadSite s (q.sp + 32#64) 16 (SvebM1b.pair16 q.saved[22] q.saved[21])
  first : ReadSite s (q.sp + 48#64) 16 (SvebM1b.pair16 q.saved[20] q.saved[19])

theorem leave (h : Leaving C q 0 s) (rest : Restores q s)
    (bit : q.g0[20] = 0#64 ∨ q.g0[20] = 1#64)
    (link : q.saved[30] = C.ret) (low : C.ret.toNat < 2^55) :
    ∃ t, C.Read 8 s t ∧ Marked C (Leaving C q) 0 8 s t ∧ CardReturned C.ret t ∧ t.regs.gpr = q.gAt 7 ∧
      t.regs.SP_EL0 = q.sp + 64#64 := by
  obtain ⟨_,a,h1⟩ := skip42 h
  obtain ⟨_,b,h2,z⟩ := cmp46 h1 bit
  obtain ⟨_,c,h3⟩ := cset47 h2 z bit
  have abc := (a.append b).append c
  obtain ⟨_,d,h4⟩ := restore48 h3 rest.aligned (rest.first.afterRead abc)
  have p := abc.append d
  obtain ⟨_,f,h5⟩ := restore49 h4 rest.aligned (rest.last.afterRead p)
  have p := p.append f
  obtain ⟨_,g,h6⟩ := restore50 h5 rest.aligned (rest.mid.afterRead p)
  have p := p.append g
  obtain ⟨_,j,h7⟩ := restore51 h6 rest.aligned (rest.fp.afterRead p)
  obtain ⟨t,k,res⟩ := return52 h7 link low
  exact ⟨t,(p.append j).append k,
    Marked.one (I := Leaving C q) (i := 0) a h |>.push b h1 |>.push c h2 |>.push d h3
      |>.push f h4 |>.push g h5 |>.push j h6 |>.push k h7,res⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
