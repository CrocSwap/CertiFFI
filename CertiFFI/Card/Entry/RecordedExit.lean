/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedLift

/-! Recover the architectural postcondition of the last cycle in a child trace. -/
open IsaWitness.Release.Export.Walk.CalleeFrame (retX30Fields)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std
set_option autoImplicit false

variable {E : Env} {s t u : State}

private theorem oneCycle (k : LinuxK) (x : Run E 1 s t) (y : Run E 1 s u) : t = u := by
  obtain ⟨xs,_,_,p,hx,_⟩ := x.path 0 k
  obtain ⟨ys,_,_,q,hy,_⟩ := y.path 0 k
  cases xs with
  | nil => cases hx
  | cons a tail =>
    have nil : tail = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj hx)
    subst tail
    cases ys with
    | nil => cases hy
    | cons b rest =>
      have nil : rest = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj hy)
      subst rest
      cases p with
      | cons pa ca ta =>
        cases q with
        | cons pb cb tb =>
          have pre := pa.trans pb.symm
          have left := ca.2.2.2.2.2.1
          have right := cb.2.2.2.2.2.1
          rw [pre] at left
          unfold SailCycleV42 at left right
          cases ta
          cases tb
          injection left.symm.trans right

theorem returnedPost {pc lr : BitVec 64} (k : LinuxK) (good : E.Safe) (det : CodeDet E.code)
    (site : RetSite E pc lr) (atRet : At E pc s) (link : s.regs.gpr[30] = lr)
    (last : Run E 1 s t) : RetPost s t retX30Fields := by
  obtain ⟨u,run,_,post,_⟩ := step_ret_at good det site atRet link
  exact oneCycle k run last ▸ post

end CertiFFI.Card.Entry
end
