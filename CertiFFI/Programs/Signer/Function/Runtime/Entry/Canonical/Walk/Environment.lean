/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Advance
public import OSWitness.Standard.V1CallLinuxA

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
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

open OSWitness.Standard
variable {s t : State} {r : LaunchRecord} {P : VA → Prop} {k : LinuxK}

/-- The two user-memory fields read by the environment. -/
def RseqFrame (r : LaunchRecord) (s t : State) : Prop :=
  ∀ i < 12, userMem t (r.rseqArea + 8 + BitVec.ofNat 64 i) =
    userMem s (r.rseqArea + 8 + BitVec.ofNat 64 i)

theorem frameRseq {W : VA → Prop} (fr : KitMem.OwnWritesView s t (KitMem.TagClosed W))
    (low : r.rseqArea.toNat + 20 ≤ 2^55)
    (out : ∀ i < 12, ¬ KitMem.TagClosed W (r.rseqArea + 8 + BitVec.ofNat 64 i)) :
    RseqFrame r s t := by
  intro i hi
  refine fr _ (lowBit ?_) (out i hi)
  rw [BitVec.add_assoc,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,
    show (8 : VA).toNat = 8 by rfl]
  omega

theorem envAtCall {p : VA} {w : BitVec 32} (env : Environment r P k s)
    (ready : Ready t p w) (fr : RseqFrame r s t) :
    Environment r P k t := by
  refine ⟨ready.el,ready.quiet,env.threads,env.signals,env.filter,env.installed,env.mode,
    ⟨env.quiet.handled,env.quiet.single,?_,env.quiet.low,env.quiet.lazy⟩,
    env.isolated,env.registered,?_,env.tagged⟩
  · intro a ha
    obtain ⟨len,sig,reg,_,_⟩ := env.registered
    have eq := Option.some.inj (ha.symm.trans reg)
    subst a
    obtain ⟨zero,out⟩ := env.quiet.rseq _ reg
    refine ⟨(readLE_congr ?_).trans zero,out⟩
    intro i hi
    change (userMem t (r.rseqArea + 8 + BitVec.ofNat 64 i) <|> k.stored _) =
      (userMem s (r.rseqArea + 8 + BitVec.ofNat 64 i) <|> k.stored _)
    rw [fr i (by omega)]
  · refine (readLE_congr ?_).trans env.flags
    intro i hi
    have eq : r.rseqArea + 16 + BitVec.ofNat 64 i =
        r.rseqArea + 8 + BitVec.ofNat 64 (8 + i) := by
      rw [BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_assoc r.rseqArea 8]
      rfl
    rw [eq]
    exact fr _ (by omega)

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
