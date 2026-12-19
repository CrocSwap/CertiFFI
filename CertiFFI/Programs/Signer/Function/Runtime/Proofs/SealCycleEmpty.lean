/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleExecution
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Launch
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardImageSigner
public import CertiFFI.Programs.Signer.Function.Card.T3N.Kernel

public section
namespace CertiFFI.Programs.Signer.Runtime.SealCycle
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
open CertiFFI.Programs.Signer.Function.Card.T3N
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch
open CertiFFI.Card.OS.MemLink T3
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy OSWitness.Deploy.MemLink
open OSWitness.Linux (LinuxK)
open IsaWitness.Std.MemModel (ChipMemConfig)
set_option autoImplicit false
noncomputable section

/-- Empty ownership and synchronization sets ground the declared
empty initial footprint independently of file backing. -/
theorem groundEmpty (r : LaunchRecord) (F : ArmFull.Feature → Bool) (x : RealRun)
    (s : IsaWitness.Std.State) (st : VA → Option (BitVec 8)) :
    LaunchGround r.os (signerD r [] (fun _ => []) F (· = x)) r.tidOf r.main x
      { V1LaunchK.launchKFor s (r.tidOf r.main) with stored := st } := by
  intro s _
  refine ⟨?_,?_,?_⟩
  · intro va
    change (none = some (r.tidOf r.main) ∧ ¬ False) ↔ InBuffers [] va
    exact ⟨fun h => absurd h.1 (by simp),fun ⟨_,hb,_⟩ => absurd hb List.not_mem_nil⟩
  · intro t va _ ht
    change none = some t ∧ ¬ False at ht
    cases ht.1
  · intro va
    change False ↔ InBuffers [] va
    exact ⟨False.elim,fun ⟨_,hb,_⟩ => absurd hb List.not_mem_nil⟩

/-- Singleton synthetic execution. A bare launch with empty footprint,
no transitions and empty output satisfies the link for every projection. -/
theorem emptyLinkAt (r : LaunchRecord) (F : ArmFull.Feature → Bool) (P : CycleProj)
    (s : IsaWitness.Std.State)
    (init : r.os.launch.init s (V1LaunchK.launchKFor s (r.tidOf r.main)) (r.tidOf r.main)) :
    let x := runN r.main s [] ([],[])
    let D := signerD r [] (fun _ => []) F (· = x)
    D.Executes x ∧ ExecSingleThread r.os D r.main ∧ TrustLink r.os Rat D r.tidOf P r.main := by
  intro x D
  have start : x.start r.main = some s := ite_eq_left rfl
  let k := V1LaunchK.launchKFor s (r.tidOf r.main)
  refine ⟨rfl, ?_, ?_⟩
  · intro y h
    change y = x at h
    subst y
    exact runN_single _
  intro y h _
  change y = x at h
  subst y
  refine ⟨k,[],[k],k,⟨s,start,init⟩,?_,?_,?_,rfl,rfl⟩
  · exact groundEmpty r F x s (fun _ => none)
  · simp [SeqRunKWith,SCRunWith,StartsAt]
    exact ⟨rfl,rfl⟩
  · change [] = (if r.main = r.main then [] else ([] : List IsaWitness.Std.State)).map userSide
    rw [ite_eq_left rfl]; rfl

theorem emptyLink (r : LaunchRecord) (F : ArmFull.Feature → Bool) (P : CycleProj) :
    let x := runN r.main launch [] ([],[])
    let D := signerD r [] (fun _ => []) F (· = x)
    D.Executes x ∧ ExecSingleThread r.os D r.main ∧ TrustLink r.os Rat D r.tidOf P r.main :=
  emptyLinkAt r F P launch (init_k0 _ _ _ (fun _ => none) _)

end
end CertiFFI.Programs.Signer.Runtime.SealCycle
end
