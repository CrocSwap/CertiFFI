/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScCmovSetup
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCT0
public import CertiFFI.Card.Rules.Release.TwoRun.StoreFrame

/-! Physical secrecy of writable bytes under the signer exit label. -/
open IsaWitness.Release.TwoRun.StoreFrame (Destination Private)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Destination
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Walk CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
open EntryCT0
set_option autoImplicit false
set_option maxRecDepth 40000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk

theorem initial {a : CtSignArgs} {s : State} {va : BitVec 64} {n : Nat}
    (secret : ∀ i < n, ctSignExitSecretVA a (va + BitVec.ofNat 64 i))
    (write : ∀ i < n, (el0Write? s (va + BitVec.ofNat 64 i)).isSome) :
    Destination (fun p => ¬ ctSignExitSec a s p) s va n := by
  intro i hi
  obtain ⟨⟨p, u⟩, e⟩ := Option.isSome_iff_exists.mp (write i hi)
  refine ⟨p, u, e, fun h => h ?_⟩
  unfold el0Write? at e
  cases cfg : cfgAt s (va + BitVec.ofNat 64 i) with
  | none => simp [cfg] at e
  | some c =>
    rw [cfg] at e
    obtain ⟨r, eq⟩ := FlatCore.okResult_write_read c (memOf s) (va + BitVec.ofNat 64 i) true p u e
    exact ⟨_, secret i hi, c, cfg, p, r, eq, rfl⟩

theorem carry {pub : Nat → Prop} {s t : State} {va : BitVec 64} {n : Nat}
    (w : Walks s t) (d : Destination pub s va n) : Destination pub t va n := by
  induction w with
  | refl => exact d
  | @snoc b f front hop ih =>
    intro i hi
    obtain ⟨p, u, e, privateByte⟩ := ih i hi
    have wr : (el0Write? b (va + BitVec.ofNat 64 i)).isSome := by rw [e]; rfl
    obtain ⟨⟨p', u'⟩, e'⟩ := Option.isSome_iff_exists.mp (hop.writable wr)
    refine ⟨p', u', e', ?_⟩
    unfold el0Write? at e e'
    rw [hop.2] at e'
    cases cfg : cfgAt b (va + BitVec.ofNat 64 i) with
    | none => simp [cfg] at e
    | some c =>
      rw [cfg] at e e'
      have eq := CertiFFI.Card.Rules.Release.TwoRun.okResult_pa_eq_of_taken2
        (acc := ⟨false,false,true,true⟩) (pa1 := p) (pa3 := p') (u1 := u) (u3 := u')
        (IsaWitness.Release.Export.S3RebuildMem.takenInv_refl b) hop.1 cfg cfg e e'
      exact eq.symm ▸ privateByte

open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Std.Cycle (RunG)
open IsaWitness.Std.Cycle
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScCmovBlocks
open CT0ScCmov
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScCmov

/-- The two stores cover the two halves of the 32-byte destination supplied in X0. -/
theorem cmov {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} (code : CodeAt E base)
    {k : Nat} (hs : store k) {a s : State} {sec : Nat → Prop}
    (start : Start E base retPC a)
    (al : a.regs.gpr[0].toNat % 8 = 0) (al1 : a.regs.gpr[1].toNat % 8 = 0)
    (run : RunG (UserCycle Rat fullInventory) k a s)
    (d : Destination (fun p => ¬ sec p) (seeReset a) a.regs.gpr[0] 32) :
    Destination (fun p => ¬ sec p) (seeReset s) (pairVa (storeFields k) s) 16 ∧
    Private (fun p => ¬ sec p) (seeReset s) (pairVa (storeFields k) s) 16 := by
  have hk : k < count := by rcases hs with rfl | rfl <;> decide
  obtain ⟨reg, _, _, st⟩ := prefixFacts good det code hk start al al1 run
  obtain ⟨wr, _, _, va⟩ := st hs
  suffices dest : Destination (fun p => ¬ sec p) (seeReset s) (pairVa (storeFields k) s) 16 from
    ⟨dest, dest.privatePlan wr.normal⟩
  apply carry reg.walk
  rw [va]
  intro i hi
  split
  · rw [BitVec.add_zero]
    exact d i (by omega)
  · rw [BitVec.add_assoc, show 16#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 (16 + i) by
      rw [BitVec.ofNat_add]]
    exact d (16 + i) (by omega)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Destination
end
