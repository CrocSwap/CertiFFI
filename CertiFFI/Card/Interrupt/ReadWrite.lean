/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Half
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StoreProof

/-! Feed the paired replay nodes from the actual memory relation.
The access descriptors are independent on the two sides. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Release.Export.TwoRunCallNodes
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 20000

variable {P : VA → Prop} {k l : LinuxK} {p : RunStep} {s r a : State}
  {v : VA} {n : Nat} {c d : Cfg} {x y : ArmFull.AccessDescriptor}

theorem SpanAt.scalarAligned (sp : SpanAt P v n n) (size : Replay.ScalarSize n) :
    ArmFull.Functions.IsAligned__1 v n = true :=
  IsaWitness.Std.Mem.Store.isAligned1_of v n (by unfold Replay.ScalarSize at size; omega) sp.aligned

theorem DataStart.loadOk (h : DataStart P k p l s r a) (sp : SpanAt P v n n)
    (size : Replay.ScalarSize n) (clean : Replay.CleanSpan p v n)
    (pr : Profile r v n x c) (pa : Profile a v n y d) (lr : DataLoadAcc x) (la : DataLoadAcc y)
    (ur : (x.acqsc || x.acqpc || x.relsc) = false) (ua : (y.acqsc || y.acqpc || y.relsc) = false)
    (ramR : RamRead r c x v n) (ramA : RamRead a d y v n) :
    LoadOk (PairMem P p.pre s) x y v n r a := by
  refine ⟨c,d,pr,pa,lr,la,ur,ua,ramR,ramA,?_⟩
  intro val fin valR finR act ref
  rw [sp.scalarAligned size] at ref act
  obtain ⟨eq,next⟩ := h.read sp clean (.ofFull pr) (.ofFull pa) lr la ref act
  exact ⟨eq,next.mem⟩

theorem DataStart.storeOk (h : DataStart P k p l s r a) (sp : SpanAt P v n n)
    (size : Replay.ScalarSize n) (value : BitVec (n * 8))
    (pr : Profile r v n x c) (pa : Profile a v n y d) (sr : StoreAcc x) (sa : StoreAcc y)
    (ramR : Ram r c x v n) (ramA : Ram a d y v n) :
    StoreOk (PairMem P p.pre s) x y v n value r a := by
  refine ⟨c,d,pr,pa,sr,sa,ramR,ramA,?_⟩
  intro fin finR act ref
  rw [sp.scalarAligned size] at ref act
  exact (h.write sp (.ofFull pr) (.ofFull pa) sr sa (pairOfScalar ref) (pairOfScalar act)
    (fun _ _ => rfl)).mem

theorem DataStart.loadPairOk (h : DataStart P k p l s r a) (sp : SpanAt P v 16 8)
    (clean : Replay.CleanSpan p v 16)
    (pr : Profile r v 16 x c) (pa : Profile a v 16 y d) (lr : DataLoadAcc x) (la : DataLoadAcc y)
    (ur : (x.acqsc || x.acqpc || x.relsc) = false) (ua : (y.acqsc || y.acqpc || y.relsc) = false)
    (ramR : RamReadP r c x v 16) (ramA : RamReadP a d y v 16) :
    LoadPairOk (PairMem P p.pre s) x y v 16 r a := by
  refine ⟨c,d,pr,pa,.inr rfl,lr,la,ur,ua,ramR,ramA,?_⟩
  intro val fin valR finR act ref
  have al : isAligned v (16 / 2) = true := by simp [isAligned,sp.aligned]
  rw [al] at ref act
  obtain ⟨eq,next⟩ := h.read sp clean (.ofFull pr) (.ofFull pa) lr la ref act
  exact ⟨eq,next.mem⟩

theorem DataStart.storePairOk (h : DataStart P k p l s r a) (sp : SpanAt P v 16 8)
    (value : BitVec (16 * 8))
    (pr : Profile r v 16 x c) (pa : Profile a v 16 y d) (sr : StoreAcc x) (sa : StoreAcc y)
    (ramR : RamP r c x v 16) (ramA : RamP a d y v 16) :
    StorePairOk (PairMem P p.pre s) x y v 16 value r a := by
  refine ⟨c,d,pr,pa,.inr rfl,sr,sa,ramR,ramA,?_⟩
  intro fin finR act ref
  have al : isAligned v (16 / 2) = true := by simp [isAligned,sp.aligned]
  rw [al] at ref act
  exact (h.write sp (.ofFull pr) (.ofFull pa) sr sa ref act (fun _ _ => rfl)).mem

end CertiFFI.Card.Interrupt
end
