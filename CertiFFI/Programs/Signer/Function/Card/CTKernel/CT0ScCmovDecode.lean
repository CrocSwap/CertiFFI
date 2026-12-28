/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScCmovRun

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Walk.Listing
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open IsaWitness.Forms.Impl
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace CT0ScCmov
open CtScCmov
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun IsaWitness.Forms.TwoRun
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6 (EndCore)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open CT0LdpCard CT0HundCard CT0KernelEnv CT0ScIsZero
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config


abbrev fields := CT0ReadLeaf.fields listing
abbrev extra := CT0ReadLeaf.extra listing 21 load

theorem decodeNonStore [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (sec : Nat → Prop) (r0 : Regs) (k : Nat) (hk : k < count) (ns : ¬ store k) :
    SPairM eraseValue
      (kernelDLab mask sec (words k) r0 (extra r0 sec k))
      (kernelDLab mask sec (words k) r0 (extra r0 sec k))
      (kernelELab mask sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (words k) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (words k)) ∧
    ∀ s, (kernelDLab mask sec (words k) r0 (extra r0 sec k)).sinv s →
      ∃ t, (__DecodeExecute (real := Rat) .__A64 (words k) : SailM Unit) s = .ok () t := by
  change k < 22 at hk
  by_cases last : k = 21
  · subst k
    have he : extra r0 sec 21 = extraAt r0 sec 7 := by
      funext s
      simp [extra, CT0ReadLeaf.extra, extraAt, extraFor, load]
    rw [he]
    refine ⟨ret_pair_between mask ?_ ?_ sec r0, ok_all (fun _ => true) sec r0 7 (by decide)⟩
    · exact kernelPub_mono (by intro i hi; simp [mask] at hi; simp [callerGpr, hi.1.1, hi.2])
    · apply kernelPub_mono
      intro i hi
      simp [mask, scIsZeroSecGpr] at *
      omega
  by_cases h : load k
  · have enc : LdpEnc (words k) (fields k) := by
      rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
    constructor
    · refine CT0ReadLeaf.loadPair (fields k) enc (fun _ h => h) ?_ ?_ sec r0 _
        (fun _ a => ⟨a.1, a.2.2.1 h⟩) ?_
      · intro hn
        rcases h with rfl|rfl|rfl|rfl <;> decide +revert +kernel
      · rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
      · intro s hs
        have u := hs.1.user
        obtain ⟨_, see, impl, census⟩ := hs.2.2.2.1
        exact ⟨u.el0, u.aarch64, u.aa64el0, see ▸ (by decide), (fun k hk => nomatch hk),
          u.noAArch32Above, impl, u.securityEncoding, census⟩
    · intro s hs
      have u := hs.1.user
      obtain ⟨prof, see, impl, census⟩ := hs.2.2.2.1
      refine ldpDecodeExecute_ok _ (fields k) enc (hs.2.2.2.2.1 h) ?_ prof.1 hs.1.off
      exact ⟨u.el0, u.aarch64, u.aa64el0, see ▸ (by decide), (fun k hk => nomatch hk),
        u.noAArch32Above, impl, u.securityEncoding, census⟩
  exact register k (by omega) h ns sec r0 _ (fun _ a => ⟨a.1, a.2.1⟩)

end CT0ScCmov
end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
