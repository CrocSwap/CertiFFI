/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Partial
public import CertiFFI.Card.Interrupt.Abort
public import IsaWitness.ModelIface.Arch.Export.S3Straddle

/-! Retain the pre-abort state. The low half of a crossing store is
compared to the final reference decoder memory, never a fresh value. -/
open IsaWitness.Release.Export.Interrupt (halfBounds pairOfScalar)
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Release.Export.TwoRunCallNodes
open IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 20000

def Fault (P : VA → Prop) (s ref : State) (_r last a : State) (e : exception) (t : State) : Prop :=
  e = .Error_ExceptionTaken () ∧ ∃ mid c acc va flag, AbortedAt mid c acc flag va t ∧
    (flag = true ∨ acc.write = false) ∧ mid.regs = a.regs ∧ WalkFrame a mid ∧ Mirrors P s ref a.mem mid.mem last.mem

variable {P : VA → Prop} {k l : LinuxK} {p : RunStep} {s r a t rn ir ia : State}
  {v : VA} {n : Nat} {c d : Cfg} {x y : ArmFull.AccessDescriptor}

theorem Fault.first {ref : State} (abort : AbortedAt a d y true v t) :
    Replay.TailStop (Fault P s ref) r rn a (.Error_ExceptionTaken ()) t := by
  intro last _
  exact ⟨rfl,a,d,y,v,true,abort,.inl rfl,rfl,⟨fun _ => rfl,fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ h => h,fun _ _ _ _ h => h⟩,fun _ _ diff => (diff rfl).elim⟩

theorem DataStart.readFault {low : BitVec (readHalf n * 8)} (h : DataStart P k p l s r a)
    (pa : Cross a v n y d)
    (read : ReadPost a (translate d (memOf a) (accessOf y true) v) d.ee (readHalf n) low ia)
    (abort : AbortedAt ia d y true (upper v n) t) :
    Replay.TailStop (Fault P s p.pre) r rn a (.Error_ExceptionTaken ()) t := by
  intro last _
  obtain ⟨walk,frame⟩ := readEffects (h.actWalk.tables h.actTables) pa.scope.cfg
    (by rw [pa.gpr]; rfl) read
  obtain ⟨_,_,_,_,_,_,_,regs,_⟩ := read
  refine ⟨rfl,ia,d,y,_,true,abort,.inl rfl,regs,walk,?_⟩
  rintro q ⟨u,lo,tr⟩ diff
  exact (diff (frame q ⟨u,lo,(h.actWalk.translated_iff u q).mpr tr⟩).symm).elim

theorem DataStart.writeFault {low high actual : BitVec (8 * readHalf n)}
    (h : DataStart P k p l s r a) (sp : SpanAt P v n (readHalf n))
    (pr : Cross r v n x c) (pa : Cross a v n y d)
    (sr : StoreAcc x) (sa : StoreAcc y)
    (r0 : StorePost r (translate c (memOf r) (accessOf x true) v) c.ee (readHalf n) low ir)
    (r1 : StorePost ir (translate c (memOf ir) (accessOf x true) (upper v n)) c.ee (readHalf n) high rn)
    (a0 : StorePost a (translate d (memOf a) (accessOf y true) v) d.ee (readHalf n) actual ia)
    (eq : ∀ i < readHalf n, actual.extractLsb' (8 * i) 8 = low.extractLsb' (8 * i) 8)
    (abort : AbortedAt ia d y true (upper v n) t) :
    Replay.TailStop (Fault P s p.pre) r rn a (.Error_ExceptionTaken ()) t := by
  intro last mem
  obtain ⟨fr,wr⟩ := storeEffects (sp.first pr.width) (h.refWalk.tables h.refTables)
    (.half (sp.first pr.width) (halfBounds pr.width).2 pr.scope.cfg pr.gpr) sr (pairOfScalar r0)
  obtain ⟨fa,wa⟩ := storeEffects (sp.first pr.width) (h.actWalk.tables h.actTables)
    (.half (sp.first pr.width) (halfBounds pr.width).2 pa.scope.cfg pa.gpr) sa (pairOfScalar a0)
  have bounds := halfBounds pr.width
  have same : cfgAt ir (upper v n) = some c := by
    rw [fr.cfg]
    have lo : v.getLsbD 55 = false := lowOfNat (by have := sp.low; omega)
    have hi : (upper v n).getLsbD 55 = false := lowOfNat (by have := (sp.second pr.width).low; omega)
    exact (IsaWitness.ModelIface.Arch.S3Straddle.Facts.cfgAt_sameVARange
      (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) r v (upper v n) (hi.trans lo.symm)).trans pr.scope.cfg
  obtain ⟨_,wh⟩ := storeEffects (sp.second pr.width) ((h.refWalk.trans fr).tables h.refTables)
    (.half (sp.second pr.width) (halfBounds pr.width).2 same pr.gpr) sr (pairOfScalar r1)
  obtain ⟨_,_,_,_,_,_,_,regs,_⟩ := a0
  refine ⟨rfl,ia,d,y,_,true,abort,.inl rfl,regs,fa,?_⟩
  rw [mem]
  exact (wr.back h.refWalk).partialStore h.left sp pr.width (wh.back (h.refWalk.trans fr))
    (wa.back h.actWalk) eq

end CertiFFI.Card.Interrupt
end
