/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Half

/-! Supply both halves of a crossing pair. The low result becomes
the input relation for the high half, including any descriptor update. -/
open IsaWitness.Release.Export.Interrupt (halfBounds pairOfScalar)
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Release.Export.TwoRunCallNodes
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 20000

variable {P : VA → Prop} {k l : LinuxK} {p : RunStep} {s r a : State}
  {v : VA} {n : Nat} {c d : Cfg} {x y : ArmFull.AccessDescriptor}

theorem DataStart.loadCrossOk (h : DataStart P k p l s r a) (sp : SpanAt P v n (readHalf n))
    (clean : Replay.CleanSpan p v n)
    (pr : Cross r v n x c) (pa : Cross a v n y d) (lr : DataLoadAcc x) (la : DataLoadAcc y)
    (ramR : CrossRamRead r c x v n) (ramA : CrossRamRead a d y v n) :
    LoadCrossOk (PairMem P p.pre s) x y v n r a := by
  refine ⟨c,d,pr,pa,lr,la,ramR,ramA,?_⟩
  intro lowA highA lowR highR midA fin midR finR a0 a1 r0 r1
  obtain ⟨lo,mid⟩ := h.read (sp.first pr.width) (clean.first pr.width)
    (.half (sp.first pr.width) (halfBounds pr.width).2 pr.scope.cfg pr.gpr) (.half (sp.first pr.width) (halfBounds pr.width).2 pa.scope.cfg pa.gpr) lr la r0 a0
  obtain ⟨hi,last⟩ := mid.read (sp.second pr.width) (clean.second pr.width)
    (.half (sp.second pr.width) (halfBounds pr.width).2 (ramR.2 _ _ r0).1.cfg pr.gpr)
    (.half (sp.second pr.width) (halfBounds pr.width).2 (ramA.2 _ _ a0).1.cfg pa.gpr) lr la r1 a1
  exact ⟨lo,hi,last.mem⟩

theorem DataStart.storeCrossOk (h : DataStart P k p l s r a) (sp : SpanAt P v n (readHalf n))
    (pr : Cross r v n x c) (pa : Cross a v n y d) (sr : StoreAcc x) (sa : StoreAcc y)
    (ramR : CrossRam r c x v n) (ramA : CrossRam a d y v n) :
    StoreCrossOk (PairMem P p.pre s) x y v n r a := by
  refine ⟨c,d,pr,pa,sr,sa,ramR,ramA,?_⟩
  intro lowA highA lowR highR midA fin midR finR a0 a1 r0 r1 low high
  have mid := h.write (sp.first pr.width) (.half (sp.first pr.width) (halfBounds pr.width).2 pr.scope.cfg pr.gpr)
    (.half (sp.first pr.width) (halfBounds pr.width).2 pa.scope.cfg pa.gpr) sr sa (pairOfScalar r0) (pairOfScalar a0)
    (fun i hi => (low i hi).symm)
  have last := mid.write (sp.second pr.width) (.half (sp.second pr.width) (halfBounds pr.width).2 (ramR.2 _ _ r0).1.cfg pr.gpr)
    (.half (sp.second pr.width) (halfBounds pr.width).2 (ramA.2 _ _ a0).1.cfg pa.gpr) sr sa (pairOfScalar r1) (pairOfScalar a1)
    (fun i hi => (high i hi).symm)
  exact last.mem

end CertiFFI.Card.Interrupt
end
