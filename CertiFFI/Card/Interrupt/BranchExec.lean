/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.BranchSpe

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms
set_option autoImplicit false

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}



variable {r ar : Regs} {mem am : Memory}


open IsaWitness.Forms.Impl.Forms.Branch
variable {rr aa : Regs} (kit : Kit Rel Stop R replayWrites @okCall)
    (calls : BranchCalls Rel rr aa) (ref : BranchRegs rr r) (act : BranchRegs aa ar)
include kit


omit kit in
theorem BranchRegs.feature {f : Feature} (h : BranchRegs rr r) :
    featureAt r f = featureAt rr f := by
  induction h with
  | see => rfl
  | link _ _ ih | clear _ ih | kind _ _ ih => exact ih

omit kit in
theorem BranchRegs.gcs (h : BranchRegs rr r) (off : featureAt rr .FEAT_GCS = false) :
    gcsPushAt r = false := by
  simp only [gcsPushAt,gcsSelected,h.feature,off,Bool.false_and]

variable (brbe : featureAt rr .FEAT_BRBE = false)
include calls ref act brbe
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem ReadyAt.profile {tg addr : BitVec 64} {bt : BranchType} {c : Bool} :
    ReadyAt Rel Stop R am ar mem r (profileTarget tg addr bt c) := by
  have post : Direct (writeTarget addr) := .set (by decide +kernel) (fun _ _ _ => rfl) (fun _ _ _ => rfl) .done
  apply ReadyAt.off kit (c := fun x => featureAt x .FEAT_BRBE && recordsBranch bt)
  · simp only [ref.feature,brbe,Bool.false_and]
  apply ReadyAt.test kit
  · exact ReadyAt.spe kit calls ref act post
  · exact ReadyAt.direct kit post

theorem ReadyAt.taken {tg : BitVec 64} {bt : BranchType} {c : Bool} :
    ReadyAt Rel Stop R am ar mem r (branchProg tg bt c) := by
  apply ReadyAt.set kit (by decide +kernel)
  apply ReadyAt.skip kit
  apply ReadyAt.peek kit
  intro addr
  exact ReadyAt.profile kit calls (.kind _ ref) (.kind _ act) brbe

theorem ReadyAt.jump (imm : BitVec 26) :
    ReadyAt Rel Stop R am ar mem r (B.program imm) := by
  apply ReadyAt.peek kit
  exact fun _ => ReadyAt.taken kit calls ref act brbe

theorem ReadyAt.compare (x : CBZ.Fields) :
    ReadyAt Rel Stop R am ar mem r (CBZ.exec.prog x) := by
  apply ReadyAt.test kit
  · apply ReadyAt.peek kit
    exact fun _ => ReadyAt.taken kit calls ref act brbe
  · exact ReadyAt.notTaken kit calls ref act

theorem ReadyAt.compareNonzero (x : CBNZ.Fields) :
    ReadyAt Rel Stop R am ar mem r (CBNZ.exec.prog x) := by
  apply ReadyAt.test kit
  · apply ReadyAt.peek kit
    exact fun _ => ReadyAt.taken kit calls ref act brbe
  · exact ReadyAt.notTaken kit calls ref act

theorem ReadyAt.bitTest (value b5 : BitVec 1) (b40 rt : BitVec 5) (imm : BitVec 14) :
    ReadyAt Rel Stop R am ar mem r (BitTest.program value b5 b40 rt imm) := by
  apply ReadyAt.test kit
  · apply ReadyAt.peek kit
    exact fun _ => ReadyAt.taken kit calls ref act brbe
  · exact ReadyAt.notTaken kit calls ref act

theorem ReadyAt.cond (x : BCond.Fields) :
    ReadyAt Rel Stop R am ar mem r (BCond.exec.prog x) := by
  unfold BCond.exec
  change ReadyAt _ _ _ _ _ _ _ (Cond.program _ _)
  unfold Cond.program
  apply ReadyAt.bumpsOf kit (ks := [669])
  apply ReadyAt.test kit
  · apply ReadyAt.peek kit
    exact fun _ => ReadyAt.taken kit calls ref act brbe
  · exact ReadyAt.notTaken kit calls ref act

variable (gcs : featureAt rr .FEAT_GCS = false)
include gcs

theorem ReadyAt.link (imm : BitVec 26) :
    ReadyAt Rel Stop R am ar mem r (BL.program imm) := by
  apply ReadyAt.skip kit
  apply ReadyAt.off kit (ref.gcs gcs)
  apply ReadyAt.peek kit
  intro addr
  apply ReadyAt.set kit (by decide +kernel)
  apply ReadyAt.peek kit
  exact fun _ => ReadyAt.taken kit calls (.link addr ref) (.link addr act) brbe

theorem ReadyAt.ret (x : RET.Fields) :
    ReadyAt Rel Stop R am ar mem r (RET.exec.prog x) := by
  change ReadyAt _ _ _ _ _ _ _ (Return.program x.Rn)
  unfold Return.program
  apply ReadyAt.bumpsOf kit (ks := [4004])
  apply ReadyAt.peek kit
  intro target
  apply ReadyAt.skip kit
  apply ReadyAt.off kit (ref.gcs gcs)
  apply ReadyAt.set kit (by decide +kernel)
  exact ReadyAt.taken kit calls (.clear ref) (.clear act) brbe

end CertiFFI.Card.Interrupt.Replay
end
