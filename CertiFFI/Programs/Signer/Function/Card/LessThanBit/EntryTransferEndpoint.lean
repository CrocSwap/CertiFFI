/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EnvJoin

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

/-- The T fields alone depend only on registers, and not on the pending interrupt. This does not transport any
translation, descriptor, backing, residency or view fact across the segment. -/
theorem of_regs {a b : State} (pend : IsaWitness.Release.Export.SvebEnvRebuild.SamePend a.regs b.regs)
    (run : IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset a))
    (next : Register.BTypeNext.get (seeReset a).regs = 0#2)
    (enc : a.regs.«__ThisInstrEnc» ≠ .__T16) :
    IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset b) ∧
      Register.BTypeNext.get (seeReset b).regs = 0#2 ∧ b.regs.«__ThisInstrEnc» ≠ .__T16 := by
  obtain ⟨_, reset⟩ := pend.seeReset
  obtain ⟨_, eq⟩ := pend
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, by rw [eq]; exact enc⟩
  all_goals rw [reset]
  exact run.el0
  exact run.aarch64
  exact run.seeClean
  exact run.noTx
  exact run.hnoReset
  exact run.hnoIllegal
  exact next

/-- For B3 use the endpoint of the actual environment chain from B2. -/
theorem at_pre {O : OSContract} {D : DeploymentConstraints O} {tid : O.Tid}
    {ka kb : O.K} {a b : State} {base pa pb : BitVec 64}
    (prior : CardEntryS base pa pb a) (chain : EnvChain O D tid ka a kb b) :
    IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset b) ∧
      Register.BTypeNext.get (seeReset b).regs = 0#2 ∧ b.regs.«__ThisInstrEnc» ≠ .__T16 :=
  of_regs (envChain_regs chain) prior.run prior.btypeNext prior.a64

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
