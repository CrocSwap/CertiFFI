/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.IscForms
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.ComparatorSites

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
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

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

variable {v : State}

open CertiFFI.Card.Interrupt

theorem warmSpan (w : Warm a r e s) {b : VA} {n : Nat}
    (mem : (b,n) ∈ a.stores e.sp0 ++ a.words r e.pa) :
    SpanAt (SignerFootprint r) b n 8 :=
  ⟨w.bound (b,n) (List.mem_append_left _ mem), w.aligned (b,n) mem, w.covered (b,n) mem⟩

theorem Compared.forms {Config : LinuxK → State → Prop} (h : Compared xi a u t z y)
    (w : Warm a r e s) (sites : ComparatorSites (SignerFootprint r) Config k s) :
    ComparatorForms r.main (SignerFootprint r) Config k z := by
  have left := warmSpan w (b := a.blk) (n := 40) (by simp [IscRt.stores])
  have right := warmSpan w (List.mem_append_right _ objectMem)
  have fetch : ∀ j < 140, (el0FetchPA? s (r.base + ltbOff + BitVec.ofNat 64 j)).isSome := by
    intro j hj
    rw [← SeeResetView.el0FetchPA?_seeReset]
    exact (ltbImage xi.image j hj).2.1
  apply sites.forms (img := ltbImg) (lb := r.base) fetch (comparePre h.alloc w h.entry h.stores) h.entry.cur.ready.atPC
    h.entry.cur.ready.quiet left.aligned right.aligned
  rintro v (text | ⟨i,hi,hit⟩)
  · exact textCovered xi (off := ltbOff) (n := 140) (by decide) (by decide) text
  · rcases hit with rfl|rfl
    · rw [BitVec.add_assoc,show (8 : VA) = BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add]
      exact left.covers _ (by omega)
    · rw [BitVec.add_assoc,show (8 : VA) = BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add]
      exact right.covers _ (by omega)

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
