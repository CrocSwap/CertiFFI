/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutEdge
public import CertiFFI.Card.Entry.CallSafety.Return

/-! Close one reached return in a placed listing. The step count and
result projection belong to the path that reached this instruction. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Finish
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std OSWitness.Machine
set_option autoImplicit false

/-- Check RET X30 at the actual cursor. The final segment may start at
`src` inside a loop while its snapshot and saved link refer to entry `s`.
Append the return to both the run and the record without a fetch at E.ret. -/
theorem atRet {plan : AccessPlan} {E : Env} {scope : VA → Prop}
    {base : VA} {text : Listing.Text} {width : Nat → Nat}
    {i k steps : Nat} {s src u : State} {out : StateSnap} {Q : State → Prop}
    (loaded : Layout.Placed plan E base text width) (good : E.Safe) (det : CodeDet E.code)
    (ok : Layout.retOK text i = true)
    (run : Run E k src u) (cursor : At E (Layout.pc base text i) u)
    (snap : atSnap s out u) (log : Recorded plan E scope k src u)
    (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret)
    (saved : out.g[30] = s.regs.gpr[30])
    (post : ∀ dst, atSnap s out dst → Q dst) (cost : k + 1 = steps) :
    ∃ dst, Run E steps src dst ∧ Recorded plan E scope steps src dst ∧
      dst.regs._PC = E.ret ∧ Q dst := by
  subst steps
  have row := Layout.checkedRet loaded ok
  obtain ⟨_,placed⟩ := row.placed
  have dest := saved.trans lr
  obtain ⟨dst,ret,stop,result,trace⟩ := Recorded.stepReturn (P := scope) (v := out)
    good det row.code (by rwa [dest]) dest cursor snap placed
  exact ⟨dst,run.append ret,log.append trace,stop,post dst result⟩

end CertiFFI.Card.Entry.CallSafety.Finish
end
