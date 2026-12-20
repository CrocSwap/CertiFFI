/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Resident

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

theorem fromWarm {b : VA} {n : Nat} (w : Warm a r e s)
    (incl : ∀ q, InFootX b n q → reserve a e q)
    (al : b.toNat % n = 0) (lo : b.toNat + n ≤ 2^55) :
    Writable s b n := by
  refine ⟨aliasOfBytes ?_,?_,?_,lo⟩
  · intro i hi
    exact (incl _ ⟨i,hi,rfl⟩).apply (P := fun q => WriteNoAlias (seeReset s) q 1) w.alias
  · intro i hi
    exact (incl _ ⟨i,hi,rfl⟩).apply (P := fun q => (el0Write? (seeReset s) q).isSome) w.writable
  · simpa only [Mem.Store.isAligned,beq_iff_eq] using al

theorem stackSpace {m : Main.Ent} {k : LinuxK} (xi : XI r e k s) (w : Warm a r e s)
    (sp : m.sp = e.sp0) : StackSpace m s := by
  have al := xi.entry.1.spAlign
  rw [xi.entry.2] at al
  have lo := (geometry w w.low.1).sp
  constructor
  · rwa [sp]
  all_goals
    apply fromWarm w
    · intro q h
      apply stackHit w sp q
      exact ⟨(_,_),by simp [Main.Ent.stores],h⟩
    all_goals simp only [sp,BitVec.toNat_sub,BitVec.toNat_ofNat]; omega

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
