/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Partial
public import CertiFFI.Card.Interrupt.Abort
public import IsaWitness.ModelIface.Arch.Export.S3Straddle

/-! Retain the pre-abort state. The low half of a crossing store is
compared to the final reference decoder memory, never a fresh value. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Release.Export.TwoRunCallNodes
open IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 20000

def Fault (P : VA → Prop) (s ref : State) (_r last a : State) (e : exception) (t : State) : Prop :=
  e = .Error_ExceptionTaken () ∧ ∃ mid c acc va, AbortedAt mid c acc true va t ∧
    mid.regs = a.regs ∧ WalkFrame a mid ∧ Mirrors P s ref a.mem mid.mem last.mem

variable {P : VA → Prop} {k l : LinuxK} {p : RunStep} {s r a t rn ir ia : State}
  {v : VA} {c d : Cfg} {x y : ArmFull.AccessDescriptor}

theorem Fault.first {ref : State} (abort : AbortedAt a d y true v t) :
    Replay.TailStop (Fault P s ref) r rn a (.Error_ExceptionTaken ()) t := by
  intro last _
  exact ⟨rfl,a,d,y,v,abort,rfl,⟨fun _ => rfl,fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ h => h,fun _ _ _ _ h => h⟩,fun _ _ diff => (diff rfl).elim⟩

theorem DataStart.readFault {low : BitVec (8 * 8)} (h : DataStart P k p l s r a)
    (pa : Cross a v 16 y d)
    (read : ReadPost a (translate d (memOf a) (accessOf y true) v) d.ee 8 low ia)
    (abort : AbortedAt ia d y true (upper8 v) t) :
    Replay.TailStop (Fault P s p.pre) r rn a (.Error_ExceptionTaken ()) t := by
  intro last _
  obtain ⟨walk,frame⟩ := readEffects (h.actWalk.tables h.actTables) pa.scope.cfg
    (by rw [pa.gpr]; rfl) read
  obtain ⟨_,_,_,_,_,_,_,regs,_⟩ := read
  refine ⟨rfl,ia,d,y,_,abort,regs,walk,?_⟩
  rintro q ⟨u,lo,tr⟩ diff
  exact (diff (frame q ⟨u,lo,(h.actWalk.translated_iff u q).mpr tr⟩).symm).elim

theorem DataStart.writeFault {low high actual : BitVec (8 * 8)}
    (h : DataStart P k p l s r a) (sp : SpanAt P v 16 8)
    (pr : Cross r v 16 x c) (pa : Cross a v 16 y d)
    (sr : StoreAcc x) (sa : StoreAcc y)
    (r0 : StorePost r (translate c (memOf r) (accessOf x true) v) c.ee 8 low ir)
    (r1 : StorePost ir (translate c (memOf ir) (accessOf x true) (upper8 v)) c.ee 8 high rn)
    (a0 : StorePost a (translate d (memOf a) (accessOf y true) v) d.ee 8 actual ia)
    (eq : ∀ i < 8, actual.extractLsb' (8 * i) 8 = low.extractLsb' (8 * i) 8)
    (abort : AbortedAt ia d y true (upper8 v) t) :
    Replay.TailStop (Fault P s p.pre) r rn a (.Error_ExceptionTaken ()) t := by
  intro last mem
  obtain ⟨fr,wr⟩ := storeEffects sp.first (h.refWalk.tables h.refTables)
    (.half sp.first pr.scope.cfg pr.gpr) sr (pairOfScalar r0)
  obtain ⟨fa,wa⟩ := storeEffects sp.first (h.actWalk.tables h.actTables)
    (.half sp.first pa.scope.cfg pa.gpr) sa (pairOfScalar a0)
  have same : cfgAt ir (upper8 v) = some c := by
    rw [fr.cfg]
    have lo : v.getLsbD 55 = false := lowOfNat (by have := sp.low; omega)
    have hi : (upper8 v).getLsbD 55 = false := lowOfNat (by have := sp.second.low; omega)
    exact (IsaWitness.ModelIface.Arch.S3Straddle.Facts.cfgAt_sameVARange
      (hMF := SveV1Closed.modelFacts_ForArch) r v (upper8 v) (hi.trans lo.symm)).trans pr.scope.cfg
  obtain ⟨_,wh⟩ := storeEffects sp.second ((h.refWalk.trans fr).tables h.refTables)
    (.half sp.second same pr.gpr) sr (pairOfScalar r1)
  obtain ⟨_,_,_,_,_,_,_,regs,_⟩ := a0
  refine ⟨rfl,ia,d,y,_,abort,regs,fa,?_⟩
  rw [mem]
  exact (wr.back h.refWalk).partialStore h.left sp (wh.back (h.refWalk.trans fr))
    (wa.back h.actWalk) eq

end CertiFFI.Card.Interrupt
end
