/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksVector
public import CertiFFI.Card.Entry.CallSafety.SimdScalar
import OSWitness.Standard.V1CallLinuxDefs

/-! The return of a function that used vector registers. Beside what `SimdRecord.atRet` gives, the state
after the return still has vector instructions enabled, so that a caller can use them. -/
open IsaWitness.Release.Export.Walk.CalleeFrame (retX30Fields)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std OSWitness.Machine OSWitness.Linux
set_option autoImplicit false
set_option maxRecDepth 16000

theorem retKeepsControls : IsaWitness.Std.Simd.KeepsControls (Listing.Op.ret retX30Fields).encode := IsaWitness.Std.Simd.keeps_of_check (by decide +kernel)
theorem retNoRaise : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (Listing.Op.ret retX30Fields).encode = true := by decide +kernel

theorem finish {plan : AccessPlan} {E : Env} {scope : VA → Prop} {base : VA} {text : Listing.Text} {width : Nat → Nat}
    {i k : Nat} {s src u : State} {out : Simd.Snap} {Q : State → Prop}
    (loaded : Layout.Placed plan E base text width) (good : E.Safe) (det : CodeDet E.code) (ok : Layout.retOK text i = true)
    (cursor : At E (Layout.pc base text i) u) (snap : Simd.atSnap s out u) (log : Log plan E scope k src u)
    (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret) (saved : out.core.g[30] = s.regs.gpr[30])
    (frame : Simd.Frame (IsaWitness.Std.Simd.bank s) out.v) (post : ∀ dst, atSnap s out.core dst → Q dst) :
    ∃ dst, Log plan E scope (k + 1) src dst ∧ dst.regs._PC = E.ret ∧
      Simd.Frame (IsaWitness.Std.Simd.bank s) (IsaWitness.Std.Simd.bank dst) ∧ IsaWitness.Std.Simd.Enabled dst ∧ Q dst := by
  obtain ⟨kernel⟩ : Nonempty LinuxK := ⟨OSWitness.Standard.v1QuietK 0 0⟩
  have row := Layout.checkedRet loaded ok
  obtain ⟨_, placed⟩ := row.placed
  have dest := saved.trans lr
  obtain ⟨dst, ret, stop, result, trace⟩ := Recorded.stepReturn (P := scope) (v := out.core)
    good det row.code (by rwa [dest]) dest cursor snap.1 placed
  have all : Simd.atSnap s ⟨out.core, out.v⟩ dst :=
    scalarSnap kernel det row.code (Or.inl ⟨retNoRaise, retKeepsControls⟩) cursor ret snap result
  exact ⟨dst, log.append (.ofScalar ret trace), stop, by rw [all.2.1]; exact frame, all.2.2, post dst result⟩

end CertiFFI.Card.Entry.CallSafety.SimdRecord
end
