/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Finish
public import CertiFFI.Card.Entry.CallSafety.SimdRecord

/-! A mixed path ends at the actual return sentinel. Only the low halves
of V8 through V15 are required to match their values at function entry. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std OSWitness.Machine
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop}

theorem Log.ofScalar {n : Nat} {s t : State} (run : Run E n s t)
    (trace : Recorded plan E scope n s t) : Log plan E scope n s t :=
  ⟨.ofScalar run, trace.visits⟩

/-- Keep the ABI frame separate from the value postcondition, even if
the result has already been projected to a scalar before RET. -/
theorem atRet {base : VA} {text : Listing.Text} {width : Nat → Nat}
    {i k steps : Nat} {s src u : State} {out : Simd.Snap} {Q : State → Prop}
    (loaded : Layout.Placed plan E base text width) (good : E.Safe) (det : CodeDet E.code)
    (ok : Layout.retOK text i = true)
    (cursor : At E (Layout.pc base text i) u)
    (snap : Simd.atSnap s out u) (log : Log plan E scope k src u)
    (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret)
    (saved : out.core.g[30] = s.regs.gpr[30]) (frame : Simd.Frame (IsaWitness.Std.Simd.bank s) out.v)
    (post : ∀ dst, atSnap s out.core dst → Q dst) (cost : k + 1 = steps) :
    ∃ dst, Log plan E scope steps src dst ∧ dst.regs._PC = E.ret ∧
      Simd.Frame (IsaWitness.Std.Simd.bank s) (IsaWitness.Std.Simd.bank dst) ∧ Q dst := by
  subst steps
  have row := Layout.checkedRet loaded ok
  obtain ⟨_,placed⟩ := row.placed
  have dest := saved.trans lr
  obtain ⟨dst,ret,stop,result,trace⟩ := Recorded.stepReturn (P := scope) (v := out.core)
    good det row.code (by rwa [dest]) dest cursor snap.1 placed
  have bank : IsaWitness.Std.Simd.bank dst = out.v :=
    (show IsaWitness.Std.Simd.bank dst = IsaWitness.Std.Simd.bank u from funext ret.vec).trans snap.2.1
  refine ⟨dst, log.append (.ofScalar ret trace), stop, ?_, post dst result⟩
  rwa [bank]

end CertiFFI.Card.Entry.CallSafety.SimdRecord
end
