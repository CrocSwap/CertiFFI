/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Kept
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Select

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

open Seal.ProgramWitness

/-- A slice of the executable segment, preserving backed descriptor reads. -/
theorem cutText {off : VA} {start n : Nat} {f : Nat → BitVec 8}
    (image : ImageAt r s) (eq : off = BitVec.ofNat 64 (Facts.load1Vaddr + start))
    (bound : start + n ≤ Facts.load1Filesz) (data : Extract SignerImage.seg1 start n f) :
    Step.CodeImg (seeReset s) (r.base + off) n f := by
  intro i hi
  have h := image.text (start + i) (by omega)
  have addr : Seal.addr r Facts.load1Vaddr + BitVec.ofNat 64 (start + i) =
      r.base + off + BitVec.ofNat 64 i := by
    change r.base + BitVec.ofNat 64 Facts.load1Vaddr + _ = _
    simp only [eq,BitVec.ofNat_add,BitVec.add_assoc]
  rw [addr] at h
  exact ⟨h.1.trans (congrArg some (data i hi)),h.2⟩

theorem codeKeep {p : VA} {n : Nat} {f : Nat → BitVec 8}
    (walk : KeepsWalk s t)
    (fr : ∀ i < n, userMem t (p + BitVec.ofNat 64 i) = userMem s (p + BitVec.ofNat 64 i))
    (code : Step.CodeImg (seeReset s) p n f) : Step.CodeImg (seeReset t) p n f := by
  intro i hi
  obtain ⟨byte,fetch,back⟩ := code i hi
  refine ⟨?_,walk (fun u => (el0FetchPA? u _).isSome) (fun h hop => hop.fetchable h) fetch,
    walk (fun u => Step.FetchBacked u _) ?_ back⟩
  · rw [el0ReadByte_seeReset] at byte ⊢
    exact (fr i hi).trans byte
  · intro u v h hop c cfg
    have old := (hop.2 _).symm.trans cfg
    exact hop.fetchReads old (h c old)

theorem extractEq {s : String} {off n : Nat} {f g : Nat → BitVec 8}
    (h : Extract s off n f) (eq : ∀ i : Fin n, f i = g i) : Extract s off n g :=
  fun i hi => (h i hi).trans (eq ⟨i,hi⟩)

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
