/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Reach
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.IscProgress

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

open OSWitness.Standard.SealStep
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardReturned)
variable {k l : LinuxK} {main : Nat} {xs : List RunStep}

theorem finalEdge {ks os} (path : PathOf (user main) k s xs ks os l t) :
    s = t ∨ ∃ st ∈ xs, st.pre.regs.PSTATE.EL = 0#2 ∧ st.post = t := by
  induction path with
  | nil => exact .inl rfl
  | cons pre one _ ih =>
    right
    rcases ih with eq|⟨u,h,el,eq⟩
    · exact ⟨_,List.mem_cons_self,one.2.2.2.2.2.2.1,eq⟩
    · exact ⟨u,List.mem_cons_of_mem _ h,el,eq⟩

theorem allocGrant {n : Nat} {ret : VA} {W : List RunStep → VA → Prop}
    {link : VA} (seg : Segment main k ret W n s t xs)
    (ne : s.regs._PC ≠ link) (lr : link = r.base + isCanonicalOff + 104#64)
    (back : CardReturned link t) (blk : t.regs.gpr[0] = a.blk)
    (each : ∀ st ∈ xs, ¬ CardReturned link st.pre ∧ (allocArgs r a s).Region st.pre.regs._PC) :
    gotBlock r a xs := by
  obtain ⟨_,_,path⟩ := seg.path
  obtain eq|⟨st,hst,el,h⟩ := finalEdge path
  · exact (ne (eq ▸ back.2)).elim
  obtain ⟨miss,j,hj,pos⟩ := each st hst
  refine ⟨st,hst,el,?_,?_,?_,?_⟩
  · have cap : 4 * Alloc.warmLen ≤ Facts.allocSmallCoreSize := by decide
    simp only [OSWitness.Machine.userRegs,IsaWitness.Std.UserView.projRegs,el,beq_self_eq_true,ite_true]
    exact ⟨4*j,by omega,pos⟩
  · simp only [OSWitness.Machine.userRegs,IsaWitness.Std.UserView.projRegs,el,beq_self_eq_true,ite_true]
    exact fun eq => miss ⟨el,eq.trans lr.symm⟩
  · rw [h]
    simpa only [OSWitness.Machine.userRegs,IsaWitness.Std.UserView.projRegs,back.1,beq_self_eq_true,ite_true]
      using back.2.trans lr
  · rw [h]; exact blk

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
