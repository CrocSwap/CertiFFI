/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.HmacContract
public import CertiFFI.Card.Walk.SnapshotCall

/-! HMAC through its actual RET, and at a relocated call site. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
open CertiFFI.Card Walk.OpStep
open Gen.CtHmacSha256Blocks
open IsaWitness.Forms.Impl.Forms
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192

variable {E : Env} {base : BitVec 64} {c : Call} {w : BitVec 32}

theorem invoke {pc : BitVec 64} {imm : BitVec 26} {t : StateSnap}
    (im : Image E base) (hr : Requirements E base c)
    (ret : E.code (pcAt base 207) (Gen.CtHmacSha256.words 207))
    (site : Link E pc (pcAt base 0) imm)
    (resume : E.code (pc + 4#64) w) (low : (pc + 4#64).toNat < 2 ^ 55)
    (entry : c.init = linked pc t) :
    Contract E pc (pc + 4#64) (atSnap c.s₀ t) (holds c.s₀ (Post c)) := by
  have lr : c.init.g[30] = pc + 4#64 := by rw [entry]; simp [linked]
  apply Walk.OpStep.call im.good im.det site (im.code.1 0 (by decide +kernel)) (im.low 0 (by decide))
  rw [← entry, ← lr]
  exact returns im hr ret (lr.symm ▸ resume) (by rw [lr]; exact low)

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
end
