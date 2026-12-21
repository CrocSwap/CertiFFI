/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ReadLeaf

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Reg
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun IsaWitness.Forms IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.KitTwoRunStep
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6 (EndCore)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
open CT0KernelEnv CT0ScIsZero
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] SveV1Closed.missingSysValid SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen

open KitL1
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

theorem rev64 [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    {f g : Nat → Bool} (x : Forms.Reversal.Rev.Fields)
    (shape : (Forms.Reversal.Rev.operands x).shape = some .X64)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Forms.Reversal.Rev.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Forms.Reversal.Rev.form Forms.Reversal.Rev.data rfl
  refine paired_of_shape (sites := [4735,4736]) hv (by intro h; cases h) (by decide) rfl x
    (btiCases_shape _ _ _ x _ _ _ (by
      simp only [Forms.Reversal.Byte.execSpec, Forms.Reversal.Byte.execProg, shape]
      rfl) Rat) mono (disjointWrite _ secret) ?_
  intro r0 s t h eq
  exact end_of_load_regs (loadInv_write x.Rd _ s h) eq

variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
  {f g : Nat → Bool}

theorem subsImm (x : Impl.Forms.AddSubImm.Fields)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Impl.Forms.AddSubImm.Subs.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.AddSubImm.Subs.form Impl.Forms.AddSubImm.Subs.data rfl
  refine paired_of_shape (sites := [3921,3922,3923]) hv (by intro h; cases h) (by decide) rfl x
    (btiCases_shape _ _ _ x _ _ _ (addSubImm_prog true true x) Rat)
    mono (withFlags (disjointWrite _ secret)) ?_
  intro r0 s t h eq
  refine endFlags h x.Rd (Impl.Forms.AddSubImm.result true true x s.regs).1
    (Impl.Forms.AddSubImm.result true true x s.regs).2 ?_
  rw [eq]
  unfold Impl.Forms.AddSubImm.writeResult Impl.Forms.AddSubImm.writeDst Impl.Forms.AddSubShift.writeX64
  by_cases hr : x.Rd.toNat < 31
  · have vec : ∀ (v : Vector (BitVec 64) 31) (a : BitVec 64),
        v.setIfInBounds x.Rd.toNat a = v.set x.Rd.toNat a hr := by
      intro v a
      ext i hi : 1
      simp [Vector.getElem_setIfInBounds, Vector.getElem_set]
    simp only [hr, Nat.ne_of_lt hr, vec, ↓reduceDIte, ↓reduceIte]
  · have he : x.Rd.toNat = 31 := by omega
    simp only [he, ↓reduceDIte, ↓reduceIte, Nat.lt_irrefl]

open CertiFFI.Card.Walk.Listing

def checkMore (g : Nat → Bool) (op : Op) : Bool :=
  match op with
  | .subsImm x => g x.Rd.toNat
  | .rev x => x.sf == 1 && x.opcLow == 1 && g x.Rd.toNat
  | _ => check g op

theorem checkedMore (mono : ∀ i, f i = true → g i = true)
    (op : Op) (h : checkMore g op = true) : Paired op.encode f g := by
  unfold checkMore at h
  split at h
  · exact subsImm _ mono h
  · rename_i x
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact rev64 x (by simp [Forms.Reversal.Rev.operands,h.1.1,h.1.2]) mono h.2
  · exact checked mono _ h

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Reg
end
