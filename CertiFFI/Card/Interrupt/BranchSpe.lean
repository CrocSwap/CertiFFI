/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.BranchCalls
public import IsaWitness.ModelIface.Core.Export.CardProg
public import CertiFFI.Card.Interrupt.BranchPrefix
public import CertiFFI.Card.Interrupt.Direct
public import CertiFFI.Card.Interrupt.IdleSample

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

theorem ReadyAt.direct {p : Prog} (h : Direct p) : ReadyAt Rel Stop R am ar mem r p := by
  refine ⟨?_,fun _ s t _ _ err => (noThrow h.tail s t err).elim⟩
  intro rd fr _ s a t g _ rel step
  exact run kit (h.fits (I := fun _ => True)) rd fr h.writes s a t trivial rel step

include calls ref act

theorem ReadyAt.spe {tg : BitVec 64} {bt : BranchType} {c tk : Bool} {p : Prog}
    (post : Direct p) : ReadyAt Rel Stop R am ar mem r
      (.call (fun _ => .profile (.speBranch tg bt c tk)) fun _ => p) := by
  constructor
  · intro rd fr _ s a t g inp rel step
    cases rd with | call _ rd =>
    cases fr with | call fr =>
    obtain ⟨u,eq⟩ := calls.spe s (g.symm ▸ ref) tg bt c tk
    obtain ⟨b,eqA,rel1⟩ := calls.spePair s a (g.symm ▸ ref) (inp.regs.symm ▸ act)
      rel tg tg bt c tk u eq
    simp only [IsaWitness.ModelIface.Core.Export.CardProg.run_call,eq] at step
    have h := run kit (post.fits (I := fun _ => True)) (rd ()) (fr ()) post.writes
      u b t trivial rel1 step
    obtain ⟨a',ok,rel'⟩ | ⟨_,_,_,_,_,_,err,_⟩ := h
    · exact .inl ⟨a',by simp only [IsaWitness.ModelIface.Core.Export.CardProg.run_call,eqA,ok],rel'⟩
    · obtain ⟨_,done,_⟩ := pureRegisterTail post.tail b
      rw [done] at err
      cases err
  · intro _ s t g _ err
    obtain ⟨u,eq⟩ := calls.spe s (g.symm ▸ ref) tg bt c tk
    simp only [IsaWitness.ModelIface.Core.Export.CardProg.run_call,eq] at err
    exact (noThrow post.tail u t err).elim

/-- The untaken edge records a fresh target. The two values need not agree. -/
theorem ReadyAt.notTaken : ReadyAt Rel Stop R am ar mem r Cond.notTaken := by
  apply ReadyAt.test kit
  case h => exact ReadyAt.direct kit .done
  let k := fun v : BitVec 64 =>
    Prog.call (fun _ => Call.profile (.speBranch v .BranchType_DIR true false)) fun _ => Prog.done
  change ReadyAt _ _ _ _ _ _ _ (.choose 6 (.bits 64) k)
  constructor
  · intro _ _ _ s a t g inp rel step
    have dr : (Undef.bits 64).Pure := fun _ _ => ⟨_,rfl⟩
    have eq (z : State) : (Prog.choose 6 (.bits 64) k).run z =
        (PreSail.occLabel 6 >>= fun l => (Undef.bits 64).run l >>= fun v => (k v).run) z := rfl
    rw [eq] at step
    obtain ⟨l,u,occ,step⟩ := bindOk step
    obtain ⟨l',b,occA,rel1⟩ := kit.occ _ _ _ _ _ rel occ
    obtain ⟨v,dv⟩ := dr l u
    obtain ⟨w,dw⟩ := dr l' b
    rw [bindEq dv] at step
    have gu : BranchRegs rr u.regs := by rw [occRegs occ,g]; exact ref
    have gb : BranchRegs aa b.regs := by rw [occRegs occA,inp.regs]; exact act
    obtain ⟨z,hz⟩ := calls.spe u gu v .BranchType_DIR true false
    obtain ⟨a',ha,rel'⟩ := calls.spePair u b gu gb rel1 v w _ _ _ z hz
    simp only [k,IsaWitness.ModelIface.Core.Export.CardProg.run_call,hz,IsaWitness.ModelIface.Core.Export.CardProg.run_done] at step
    cases step
    refine .inl ⟨a',?_,rel'⟩
    rw [eq,bindEq occA,bindEq dw]
    simp only [k,IsaWitness.ModelIface.Core.Export.CardProg.run_call,ha,IsaWitness.ModelIface.Core.Export.CardProg.run_done]
  · intro _ s t g _ err
    have dr : (Undef.bits 64).Pure := fun _ _ => ⟨_,rfl⟩
    obtain ⟨v,dv⟩ := dr (nextLabel 6 s) (bumpState 6 s)
    have gu : BranchRegs rr (bumpState 6 s).regs := g.symm ▸ ref
    obtain ⟨u,eq⟩ := calls.spe _ gu v .BranchType_DIR true false
    simp only [IsaWitness.Std.Prog.run_choose,dv,k,IsaWitness.ModelIface.Core.Export.CardProg.run_call,eq,
      IsaWitness.ModelIface.Core.Export.CardProg.run_done] at err
    cases err

end CertiFFI.Card.Interrupt.Replay
end
