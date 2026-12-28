/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustV
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep
public import OSWitness.Standard.V1ResumeEl0

/-!
# Read/descriptor separation at the next cycle start (D2376 V3b-4)

A completed user cycle transports separation across both descriptor updates. An
environment chain or a Linux resume may change the mappings. In those cases the
existing EL0 endpoint guarantee supplies separation afresh, including after a
crossing LDP sets the first page's access flag and faults on the second page.
None of these steps needs the next word or its data to be resident.
-/

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open Sail ArmFull IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
open IsaWitness.Release CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open OSWitness.Linux (linuxOS LinuxK)
set_option autoImplicit false

/-- The fetch and execute/end hops each permit AF and DBM-controlled leaf changes.
Compose their configuration equalities at the intermediate state. -/
theorem rdd_of_cycle_taken [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t sF : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32}
    (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (hc : UserCycle real inv s t) (hsep : ReadDescDisjoint (seeReset s)) :
    ReadDescDisjoint (seeReset t) := by
  obtain ⟨_, fetch, cfgFetch, exec, cfgEnd⟩ :=
    IsaWitness.Release.Export.SvebCycleTaken.cycle_taken B hav hc
  exact CertiFFI.Card.Rules.Release.Export.SvebViewKeep.readDesc_of_taken exec
    (fun va => (cfgEnd va).trans (cfgFetch va).symm)
    (CertiFFI.Card.Rules.Release.Export.SvebViewKeep.readDesc_of_taken fetch cfgFetch hsep)

/-- An environment chain preserves EL0 via its register frame. -/
theorem rdd_of_envChain {O : OSContract} {D : DeploymentConstraints O} {tid : O.Tid}
    {k kp : O.K} {s p : State} {base pa pb : BitVec 64}
    (hc : EnvChain O D tid k s kp p) (hel : s.regs.PSTATE.EL = 0#2)
    (hS : p.regs.PSTATE.EL = 0#2 → CardEntryS base pa pb p) :
    ReadDescDisjoint (seeReset p) := by
  refine (hS ?_).rdd
  clear hS
  induction hc with
  | done hr => rw [← hr.1]; exact hel
  | env hr _ hq _ _ ih => apply ih; rw [hq, ← hr.1]; exact hel
  | arrive hr ha _ ih =>
    obtain ⟨_, rfl⟩ := ha
    exact ih (by rw [hr.1] at hel; exact hel)

/-- Linux resumes at EL0, where the card's system guarantee applies. -/
theorem rdd_of_resume {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {p t s' : State} {k k' : LinuxK} {tid tid' : Nat} {base pa pb : BitVec 64}
    (hev : (linuxOS vvar vdso fa).Event p t k tid (.resume s' tid' k'))
    (hS : s'.regs.PSTATE.EL = 0#2 → CardEntryS base pa pb s') :
    ReadDescDisjoint (seeReset s') :=
  (hS (V1ResumeEl0.linuxOS_resume_el0 hev)).rdd

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
end
