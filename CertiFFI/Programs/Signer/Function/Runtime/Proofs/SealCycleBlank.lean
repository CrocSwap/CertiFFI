/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleZero
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleFrame
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealCycleExcessControl
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Launch
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardImageSigner
public import CertiFFI.Programs.Signer.Function.Card.T3N.Kernel

open OSWitness.Deploy.MemLink (sealPos)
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

/-- A guarded launch suffices for the unpinned empty history. -/
theorem emptyComponentAt (r : LaunchRecord) (F : ArmFull.Feature → Bool)
    (img : IsaWitness.Std.UserView.Abi.Image) (C : ChipMemConfig)
    (s₀ : IsaWitness.Std.State)
    (init : r.os.launch.init s₀ (V1LaunchK.launchKFor s₀ (r.tidOf r.main)) (r.tidOf r.main))
    (safe : FrameSafe r.base Facts.sealOff (userSide s₀)) :
    let x := runN r.main s₀ [] ([],[])
    let D := signerD r [] (fun _ => []) F (· = x)
    let I := signerImage r img
    let P := ExcessSample.blank
    sealPos P (I.sealRet r.base) x = none ∧ TrustLink r.os Rat D r.tidOf P r.main ∧
    ∀ SealK AL, RunTrust Rat D r.tidOf r.main I r.base C P SealK AL := by
  intro x D I P
  obtain ⟨hx,single,link⟩ := emptyLinkAt r F P s₀ init
  have miss : sealPos P (I.sealRet r.base) x = none := by
    apply sealPos_eq_none_iff.mpr
    intro i c h
    cases h
  obtain ⟨⟨isa,range⟩,c2⟩ := CertiFFI.Card.FetchOnly.lift (real := Rat) (O := r.os)
    (single := True) (D := D) (P := P) C (fun _ _ _ _ h => by cases h)
  refine ⟨miss, link, fun SealK AL =>
    ⟨⟨c2,isa,range,single,?_⟩,?_,preNone single c2 isa range link _⟩⟩
  · intro y hy _ i s hs
    change y = x at hy
    subst y
    have states : x.states r.main = [] := ite_eq_left rfl
    rw [states] at hs
    cases i with
    | succ i => cases hs
    | zero =>
      cases Option.some.inj ((runN_initial (ys := []) r.main).symm.trans hs)
      exact safe.excludes
  · intro y hy n c hit
    change y = x at hy
    change sealPos P (I.sealRet r.base) y = some n at hit
    rw [hy,miss] at hit
    contradiction

/-- Empty projection on exactly the same execution and base as the
excess control. The guard checks launch. No hit or pin is claimed. -/
theorem emptyComponent (r : LaunchRecord) (F : ArmFull.Feature → Bool)
    (img : IsaWitness.Std.UserView.Abi.Image) (C : ChipMemConfig) :
    let x := runN r.main launch [] ([],[])
    let D := signerD r [] (fun _ => []) F (· = x)
    let I := signerImage r img
    let P := ExcessSample.blank
    sealPos P (I.sealRet r.base) x = none ∧ TrustLink r.os Rat D r.tidOf P r.main ∧
    ∀ SealK AL, RunTrust Rat D r.tidOf r.main I r.base C P SealK AL := by
  refine emptyComponentAt r F img C launch (init_k0 _ _ _ (fun _ => none) _) ?_
  apply FrameSafe.unreadable
  · rw [bare_launch.1]
    exact bare_launch.2.1
  · rw [bare_launch.1]
    exact bare_launch.2.2

/-- Vary only the projection. Both have a whole-run link. The miss
inhabits component trust, while the extra observation prevents even the
unpinned component, hence every launched variant. -/
theorem projectionContrast (seed : LaunchRecord) (F : ArmFull.Feature → Bool)
    (img : IsaWitness.Std.UserView.Abi.Image) (C : ChipMemConfig) :
    ∃ (base : VA) (P : CycleProj),
      let r := {seed with base := base}
      let x := runN r.main launch [] ([],[])
      let D := signerD r [] (fun _ => []) F (· = x)
      let I := signerImage r img
      D.Executes x ∧ RunConditions Rat D r.main I base C P ∧
      TrustLink r.os Rat D r.tidOf P r.main ∧
      TrustLink r.os Rat D r.tidOf ExcessSample.blank r.main ∧
      sealPos P (I.sealRet base) x = some 0 ∧
      sealPos ExcessSample.blank (I.sealRet base) x = none ∧
      ∀ SealK AL, RunTrust Rat D r.tidOf r.main I base C ExcessSample.blank SealK AL ∧
        ¬ RunTrust Rat D r.tidOf r.main I base C P SealK AL ∧
        ∀ pc pin, ¬ RunTrustL Rat D r.tidOf r.main I base C P SealK AL pc pin := by
  obtain ⟨base,P,hx,_,_,_,_,link,_,cond,_,hit,bad⟩ := excessControl seed F img C
  obtain ⟨miss,empty,good⟩ := emptyComponent {seed with base := base} F img C
  exact ⟨base,P,hx,cond,link,empty,hit,miss,fun K A =>
    ⟨good K A,bad K A,fun _ _ h => bad K A h.toRunTrust⟩⟩

end
end CertiFFI.Programs.Signer.Runtime.SealCycle
end
