/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealCyclePositive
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

open IsaWitness.Std (State)
open IsaWitness.Std.MemModel.Bridge
open OSWitness.Standard.V1LaunchK

open CertiFFI.Programs.Signer.Function.Deploy

open CertiFFI.Abi (imageStored)

private theorem fixedPost {P : CycleProj} {x : RealRun} {seq : List RunStep}
    {i : Nat} {u v : RunStep} (a : Recorded P x seq i u) (b : Recorded P x seq i v) :
    u.post = v.post := by
  obtain ⟨c,h,_,p⟩ := a
  obtain ⟨d,g,_,q⟩ := b
  cases Option.some.inj (h.symm.trans g)
  exact p.trans q.symm

private theorem sameInit (x : RealRun) : x.init = ({x with output := ([1],[1])} : RealRun).init :=
  rfl

/-- Retain the projected states. Changing the output alone changes the
execution, so the first observation no longer belongs to it. Altering the
first post PC fails replay. Substituting a final kernel can change output
even with no change to the thread states. -/
example (seed : LaunchRecord) (F : ArmFull.Feature → Bool)
    (img : CertiFFI.Card.Rules.Std.UserView.Abi.Image) (C : ChipMemConfig) (bits : Nat) :
    let r := {seed with base := entry - BitVec.ofNat 64 Facts.entryOff,
                        fa := CertiFFI.Deploy.Seccomp.seccompFa}
    ∃ (x y : RealRun) (P : CycleProj) (seq : List RunStep) (u : RunStep) (k k' : LinuxK),
      let changed := {u with post := {u.post with regs :=
        {u.post.regs with _PC := u.post.regs._PC + 4#64}}}
      seq[0]? = some u ∧ u.kind = .cycle ∧
      x.states = y.states ∧ x.start = y.start ∧ x.init = y.init ∧
      Recorded P x seq 0 u ∧ ¬ Recorded P y seq 0 u ∧ ¬ Recorded P x seq 0 changed ∧
      r.os.Output k = x.output ∧ r.os.Output k' = y.output ∧ r.os.Output k' ≠ x.output ∧
      ¬ SeqRunKWith r.os Rat (signerD r [] (fun _ => []) F (· = x)) r.tidOf
        (Recorded P x) r.main x k seq [k,k,k,k'] := by
  intro r
  obtain ⟨a,b,c,cs,_,_,_,_,_,run,_,count,_⟩ := threePinned seed F img C bits
  let x := runN r.main launch [a,b,c] ([],[])
  let y := {x with output := ([1],[1])}
  let k := k0 (imageStored hexByteAt r.base SignerImage.segments) (r.tidOf r.main)
  let k' := {k with written := fun _ => [1]}
  have diff : r.os.Output k' ≠ x.output := by
    change (([1],[1]) : List (BitVec 8) × List (BitVec 8)) ≠ ([],[])
    decide
  have ne : y ≠ x := fun h => diff (congrArg RealRun.output h)
  match cs with
  | [] => exact False.elim ((by decide : 0 ≠ 3) count)
  | [_] => exact False.elim ((by decide : 1 ≠ 3) count)
  | [_,_] => exact False.elim ((by decide : 2 ≠ 3) count)
  | d::e::f::ds =>
    let P := insertN ⟨fun _ _ => none⟩ x (d::e::f::ds)
    let seq := (d::e::f::ds).map (fun z => RunStep.mk r.main false .cycle z.start z.post)
    let first := RunStep.mk r.main false .cycle d.start d.post
    have recd : Recorded P x seq 0 first := recorded run rfl rfl
    refine ⟨x,y,P,seq,first,k,k',rfl,rfl,rfl,rfl,sameInit x,recd,?_,?_,rfl,rfl,diff,?_⟩
    · rintro ⟨v,hv,_⟩
      have blank (i) : P.obs y i = none := insertN_ne _ ne i
      rw [blank] at hv
      cases hv
    · intro bad
      have eq := congrArg (·.regs._PC) (fixedPost recd bad)
      change d.post.regs._PC = d.post.regs._PC + 4#64 at eq
      have h := congrArg (· - d.post.regs._PC) eq
      rw [BitVec.sub_self,BitVec.add_comm,BitVec.add_sub_cancel] at h
      exact (by decide : 0#64 ≠ 4#64) h
    · intro bad
      have eq := bad.2.2.2.2.2.2.1 2 (RunStep.mk r.main false .cycle f.start f.post) k rfl rfl rfl
      exact diff (congrArg r.os.Output (Option.some.inj eq))
end
end CertiFFI.Programs.Signer.Runtime.SealCycle
