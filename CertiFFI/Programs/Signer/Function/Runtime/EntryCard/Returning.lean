/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.Transfer
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Progress
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.Launch

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.V1ProcessFrame (Source)
open OSWitness.Standard.SealStep (PathOf)
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std (State)
set_option autoImplicit false


/-- A pure path uses the same actions, states and source labels in the
candidate relation, independently of any OS restoration hypothesis. -/
theorem admitted {r : LaunchRecord} (D : DeploymentConstraints r.os)
    (P : VA → Prop) (Config : LinuxK → State → Prop) {k l s t xs ks os}
    (ref : PathOf (user r.main) k s xs ks os l t) :
    PathOf (candidate r D P Config) k s xs ks os l t := by
  induction ref with
  | nil => exact .nil _ _
  | cons eq step _ ih => exact .cons eq (.inl step) ih

/-- Candidate paths include a returning path for every XL, even before
the interrupt supplier is proved. No arbitrary choice of atomic steps
can erase all returns. -/
theorem ltbAdmitted {r : LaunchRecord} {e k s} (x : XL r e k s)
    (D : DeploymentConstraints r.os) (Config : LinuxK → State → Prop) :
    ∃ xs ks os z, PathOf (candidate r D (SignerFootprint r) Config) k s xs ks os k z ∧
      xs.length ≤ 35 ∧ CardReturned e.ret z ∧ (∀ p ∈ xs, ¬ CardReturned e.ret p.pre) := by
  obtain ⟨xs,ks,os,z,ref,len,last,early,_⟩ := lessThanBit r e k s x
  exact ⟨xs,ks,os,z,admitted (r := r) D _ _ ref,len,last,early⟩

/-- D2712 comparator application. ISA coverage and configuration are
explicit obligations. A returning interrupted execution may have many
more actions than the uninterrupted one. -/
theorem ltbReturning {r : LaunchRecord} {D : DeploymentConstraints r.os}
    {Config : LinuxK → State → Prop} {e k s} (x : XL r e k s)
    (valid : Config k s)
    (cover : Coverage r.main (SignerFootprint r) Config k s e.ret)
    {xs ks os l t} (actual : PathOf (atConfig r D (SignerFootprint r) Config) k s xs ks os l t)
    (done : CardReturned e.ret t) (first : ∀ st ∈ xs, ¬ CardReturned e.ret st.pre) :
    t.regs.gpr[0] = (e.a.lessThanBit e.b).toBitVec ∧
    CertiFFI.Card.CardFrame r.os.space (SignerFootprint r) (fun _ => False) 0
      k (userSide s) l (userSide t) ∧
    ∀ (i : Nat) st o, xs[i]? = some st → os[i]? = some o → ∀ v, ¬ delta st o v := by
  let post := fun (m : LinuxK) (u : State) =>
    u.regs.gpr[0] = (e.a.lessThanBit e.b).toBitVec ∧
    CertiFFI.Card.CardFrame r.os.space (SignerFootprint r) (fun _ => False) 0
      k (userSide s) m (userSide u)
  have transport : ∀ z l t, CardReturned e.ret z → CardReturned e.ret t →
      Same (SignerFootprint r) k z l t → post k z → post l t := by
    intro z m u _ _ same h
    have eq : z.regs.gpr[0] = u.regs.gpr[0] :=
      congrArg (fun a => a.gpr 0) same.regs
    exact ⟨eq.symm.trans h.1,same.frame (r := r) (fun _ h => h) h.2⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,all⟩ :=
    transfer (r := r) (D := D) (post := post) (lessThanBit r e k s x)
      valid cover (stable_constant _) transport
  obtain ⟨_,_,_,_,result,writes⟩ := all _ _ _ _ _ actual done first
  refine ⟨result.1,result.2,?_⟩
  intro i st o hst ho v changed
  obtain ⟨_,impossible,_⟩ := writes i st o hst ho v changed
  exact impossible

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
