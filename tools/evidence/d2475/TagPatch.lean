module
public import TagMap
@[expose] public noncomputable section
open OSWitness.Contract OSWitness.Linux OSWitness.Standard
open CertiFFI.Programs.Signer.Runtime
namespace TagTest

theorem tested (k : LinuxK) :
    vvarWordStep baseVA u uNext ∧ uNext.map = u.map ∧
    ViewKept recQ.os (SignerFootprint recQ) k u k uNext ∧
    ¬ ViewKept recQ.os (OldFootprint recQ) k u k uNext := by
  refine ⟨⟨0, by decide, by decide, ?_, ?_⟩, mapEq, fixedKept k, oldFails k k⟩
  · intro x hx
    obtain ⟨i, hi, he⟩ := confined x hx
    exact ⟨i, by omega, by rw [Nat.zero_add]; exact he⟩
  · unfold wordRule
    rw [ite_eq_left (by decide)]
    dsimp only
    rw [ite_eq_left (by decide)]
    exact Or.inl seqInc
