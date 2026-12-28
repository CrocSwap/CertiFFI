/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Half
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StoreProof

/-! Feed the paired replay nodes from the actual memory relation.
The access descriptors are independent on the two sides. -/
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

theorem SpanAt.pairAligned (sp : SpanAt P v n (readHalf n)) (w : n = 8 ∨ n = 16) :
    isAligned v (n / 2) = true := by
  have e : n / 2 = readHalf n := by have := halfBounds w; omega
  simp [isAligned,e,sp.aligned]

theorem SpanAt.pairW {al : Nat} (sp : SpanAt P v 8 al) (div : 4 ∣ al) :
    SpanAt P v 8 (readHalf 8) :=
  ⟨sp.low,Nat.mod_eq_zero_of_dvd (Nat.dvd_trans div (Nat.dvd_of_mod_eq_zero sp.aligned)),sp.covers⟩

theorem DataStart.loadPairOk (h : DataStart P k p l s r a) (w : n = 8 ∨ n = 16)
    (sp : SpanAt P v n (readHalf n))
    (clean : Replay.CleanSpan p v n)
    (pr : Profile r v n x c) (pa : Profile a v n y d) (lr : DataLoadAcc x) (la : DataLoadAcc y)
    (ur : (x.acqsc || x.acqpc || x.relsc) = false) (ua : (y.acqsc || y.acqpc || y.relsc) = false)
    (ramR : RamReadP r c x v n) (ramA : RamReadP a d y v n) :
    LoadPairOk (PairMem P p.pre s) x y v n r a := by
  refine ⟨c,d,pr,pa,w,lr,la,ur,ua,ramR,ramA,?_⟩
  intro val fin valR finR act ref
  have al := sp.pairAligned w
  rw [al] at ref act
  obtain ⟨eq,next⟩ := h.read sp clean (.ofFull pr) (.ofFull pa) lr la ref act
  exact ⟨eq,next.mem⟩

theorem DataStart.storePairOk (h : DataStart P k p l s r a) (w : n = 8 ∨ n = 16)
    (sp : SpanAt P v n (readHalf n))
    (value : BitVec (n * 8))
    (pr : Profile r v n x c) (pa : Profile a v n y d) (sr : StoreAcc x) (sa : StoreAcc y)
    (ramR : RamP r c x v n) (ramA : RamP a d y v n) :
    StorePairOk (PairMem P p.pre s) x y v n value r a := by
  refine ⟨c,d,pr,pa,w,sr,sa,ramR,ramA,?_⟩
  intro fin finR act ref
  have al := sp.pairAligned w
  rw [al] at ref act
  exact (h.write sp (.ofFull pr) (.ofFull pa) sr sa ref act (fun _ _ => rfl)).mem

end CertiFFI.Card.Interrupt
end
