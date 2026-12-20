/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.ReturnFree
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.TailReturn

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

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open KitMem
variable {r : LaunchRecord} {a : IscRt} {e : IscE Scalar} {s t : State}

open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Programs.Signer.Spec.Secp256k1.Words (scalarModulus)
open CertiFFI.Card.OS.Standard (abiView)
open IsaWitness.Std.UserView.Abi (read64 addr)
variable {k : LinuxK} {xi : XI r e k s} {z u : State}
variable {y f : State}

theorem Geometry.below (g : Geometry a e) :
    (e.sp0 - 64#64).toNat + 64 ≤ 2^55 := by
  have := g.sp
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

theorem allocApart (w : Warm a r e s) (sp : u.regs.SP_EL0 = e.sp0 - 64#64)
    (j : Nat) (hj : j < 64) :
    ¬ TagClosed (allocArgs r a u).foot (e.sp0 - 64#64 + BitVec.ofNat 64 j) := by
  have g := geometry w w.low.1
  apply tagMiss (fun _ hit => reserveLow w _ (allocStores sp hit)) (lowAdd g.below j hj)
  rintro ⟨x,hx,v⟩
  have lo := g.sp
  have st := g.st
  have sb := g.sb
  have pg := g.spg
  have tl := g.tls
  have bl := g.block
  have pl := g.page
  simp only [Alloc.Ent.stores,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    refine missSpan ?_ g.below ?_ j hj v
    all_goals simp only [Apart,Alloc.Ent.fp,allocArgs,sp,BitVec.toNat_sub,
      BitVec.toNat_add,BitVec.toNat_ofNat] at st sb pg ⊢ <;> omega

theorem freeApart (w : Warm a r e s) (obj : f.regs.gpr[0] = a.blk)
    (j : Nat) (hj : j < 64) :
    ¬ TagClosed (freeArgs r a f).foot (e.sp0 - 64#64 + BitVec.ofNat 64 j) := by
  have g := geometry w w.low.1
  apply tagMiss (fun _ hit => reserveLow w _ (freeStores obj hit)) (lowAdd g.below j hj)
  rintro ⟨x,hx,v⟩
  have lo := g.sp
  have sb := g.sb
  have pg := g.spg
  have bl := g.block
  have pl := g.page
  simp only [FreeObj.Ent.stores,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  all_goals
    refine missSpan ?_ g.below ?_ j hj v
    all_goals simp only [Apart,FreeObj.Ent.a,freeArgs,obj,BitVec.toNat_sub,
      BitVec.toNat_add,BitVec.toNat_ofNat] at sb pg ⊢ <;> omega

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
