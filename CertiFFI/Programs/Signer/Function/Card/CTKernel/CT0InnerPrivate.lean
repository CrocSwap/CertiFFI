/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryImage
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Destination
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedPair

/-! Intersect the pilot scope with the signer write region. Only the
inner stack can be written, even when the write permission is tag closed. -/
open IsaWitness.Release.TwoRun.StoreFrame (Destination)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open CertiFFI.Card.Walk CertiFFI.Card.Rules.Release.Export KitMem
open CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open EntryCT0
set_option autoImplicit false
set_option maxRecDepth 40000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk

theorem innerWrite (q : VA)
    (scope : ctInnerStack (args.sp0 - 32#64) q ∨ ctRodataScope layout q)
    (wr : TagClosed (imageEnv layout args image).writes q) :
    inRange (args.sp0 - 4128#64) 4096 q := by
  rcases scope with stack|ro
  · have eq : args.sp0 - 32#64 - 4096#64 = args.sp0 - 4128#64 := by decide +kernel
    unfold ctInnerStack at stack
    rwa [eq] at stack
  obtain ⟨v,hv,tag⟩ := wr
  have dis := (system 0).disjoint
  have low := dis.low_half q (.inr (.inl ro))
  have w : ctWriteScope args v := hv
  have small : v.toNat < 2^48 := by
    apply dis.low_half
    rcases w with st|out
    · exact .inr (.inr (.inl st))
    exact .inr (.inr (.inr (.inr out)))
  obtain rfl := (tagEq_iff_of_lt (x := q) (y := v) (by omega) (by omega)).mp tag
  rcases w with st|out
  · exact False.elim (dis.stack_rodata _ st ro)
  exact False.elim (dis.out_rodata _ out ro)

theorem innerPrivate (i : Fin 2) {a : State}
    (front : Walks (seeReset (state i)) (seeReset a)) (q : VA)
    (scope : ctInnerStack (args.sp0 - 32#64) q ∨ ctRodataScope layout q)
    (wr : TagClosed (imageEnv layout args image).writes q) :
    Destination (fun pa => ¬ ctSignSec args (state i) pa) (seeReset a) q 1 := by
  have stack := innerWrite q scope wr
  have sec : ctSignSecretVA args q := .inr (.inr stack)
  have writable : ctWriteScope args q := by
    obtain ⟨j,hj,rfl⟩ := stack
    exact .inl ⟨j,by omega,rfl⟩
  apply CT0Destination.carry front
  rw [reset]
  intro j hj
  obtain rfl : j = 0 := by omega
  rw [BitVec.add_zero]
  have m := writePA i writable
  unfold Leak.el0WritePA? at m
  cases e : el0Write? (state i) q with
  | none => simp [e] at m
  | some pair =>
    obtain ⟨p,u⟩ := pair
    refine ⟨p,u,rfl,fun h => h ?_⟩
    unfold el0Write? at e
    cases cfg : cfgAt (state i) q with
    | none => simp [cfg] at e
    | some c =>
      rw [cfg] at e
      obtain ⟨r,eq⟩ := Leak.FlatCore.okResult_write_read c (memOf (state i)) q true p u e
      exact ⟨_,sec,c,cfg,p,r,eq,rfl⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
