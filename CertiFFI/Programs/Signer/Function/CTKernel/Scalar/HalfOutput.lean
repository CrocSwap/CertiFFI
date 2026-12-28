/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Common

open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.KitMem (InFoot)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Math.Limbs4
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open KitMem KitL1 S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
set_option autoImplicit false
/-- The two normal STP stores require 8-byte alignment, including attempt SP+200. -/
def HalfOutput (E : Env) (s : State) (ptr : BitVec 64) : Prop :=
  StoreAccess s ptr 16 ∧
  StoreAccess s (ptr + 16#64) 16 ∧
  (∀ j < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (ptr + BitVec.ofNat 64 j)) ∧
  (∀ j < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) ((ptr + 16#64) + BitVec.ofNat 64 j)) ∧
  IsaWitness.Std.Mem.Store.isAligned ptr 8 = true ∧
  IsaWitness.Std.Mem.Store.isAligned (ptr + 16#64) 8 = true ∧
  (∀ q, InFoot ptr 16 q → TagClosed E.writes q) ∧
  (∀ q, InFoot (ptr + 16#64) 16 q → TagClosed E.writes q)

theorem halfOutput_carry {E : Env} {s t : State} {ptr : BitVec 64} {n : Nat}
    (hw : HalfOutput E s ptr) (run : Run E n s t) :
    HalfOutput E t ptr :=
  ⟨hw.1.carry run.walk, hw.2.1.carry run.walk,
   fun j hj => run.walk.normal (hw.2.2.1 j hj),
   fun j hj => run.walk.normal (hw.2.2.2.1 j hj),
   hw.2.2.2.2⟩

theorem WritableLimbs4.half {E : Env} {s : State} {ptr : BitVec 64}
    (w : WritableLimbs4 E s ptr) : HalfOutput E s ptr := by
  refine ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.1,?_,?_,w.2.2.2.2.2.2⟩
  · have h := w.2.2.2.2.1
    simp only [Mem.Store.isAligned,beq_iff_eq] at h ⊢
    omega
  · have h := w.2.2.2.2.2.1
    simp only [Mem.Store.isAligned,beq_iff_eq] at h ⊢
    omega

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar
end
