/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitContract
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.NextContract

/-! Use either RFC6979 contract at a relocated direct call in the signing kernel. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA
open CertiFFI.Card Walk.OpStep
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192

namespace Init
open Gen.CtRfc6979InitBlocks

theorem invoke {E : Env} {base pc : BitVec 64} {c : Call} {w : BitVec 32}
    {imm : BitVec 26} {t : StateSnap}
    (im : Image E base) (hr : Requirements E base c)
    (ret : E.code (pcAt base 86) (Gen.CtRfc6979Init.words 86))
    (site : Link E pc (pcAt base 0) imm)
    (resume : E.code (pc + 4#64) w) (low : (pc + 4#64).toNat < 2 ^ 55)
    (entry : c.init = linked pc t) :
    Contract E pc (pc + 4#64) (atSnap c.s₀ t) (holds c.s₀ (Post c)) := by
  have lr : c.init.g[30] = pc + 4#64 := by rw [entry]; simp [linked]
  apply Walk.OpStep.call im.good im.det site (im.code.1 0 (by decide +kernel)) (im.low 0 (by decide))
  rw [← entry,← lr]
  exact returns im hr ret (lr.symm ▸ resume) (by rw [lr]; exact low)

end Init

namespace Next
open Gen.CtRfc6979NextBlocks

theorem invoke {E : Env} {base pc : BitVec 64} {c : Call} {w : BitVec 32}
    {imm : BitVec 26} {t : StateSnap}
    (im : Image E base) (hr : Requirements E base c)
    (ret : E.code (pcAt base 44) (Gen.CtRfc6979Next.words 44))
    (site : Link E pc (pcAt base 0) imm)
    (resume : E.code (pc + 4#64) w) (low : (pc + 4#64).toNat < 2 ^ 55)
    (entry : c.init = linked pc t) :
    Contract E pc (pc + 4#64) (atSnap c.s₀ t) (holds c.s₀ (Post c)) := by
  have lr : c.init.g[30] = pc + 4#64 := by rw [entry]; simp [linked]
  apply Walk.OpStep.call im.good im.det site (im.code.1 0 (by decide +kernel)) (im.low 0 (by decide))
  rw [← entry,← lr]
  exact returns im hr ret (lr.symm ▸ resume) (by rw [lr]; exact low)

end Next

end CertiFFI.Programs.Signer.Function.CTKernel.SHA
end
