/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Region
public import CertiFFI.Card.Walk.SnapshotCall

/-! Compression through its actual RET, and at a relocated call site. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Compression
open CertiFFI.Card Walk.OpStep
open Gen.CtSha256CompressBlocks
open IsaWitness.Forms.Impl.Forms
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192

variable {E : Env} {base : BitVec 64} {c : Call} {w : BitVec 32}

theorem returns (im : Image E base) (hr : Requirements E base c)
    (resume : E.code c.init.g[30] w) (low : c.init.g[30].toNat < 2 ^ 55) :
    Contract E (pcAt base 0) c.init.g[30] (atSnap c.s₀ c.init) (holds c.s₀ (Post c)) := by
  refine Contract.seq (contract im hr) (returnThroughLR im.good im.det ?_ resume low ?_ ?_)
  · have ret := im.code (Gen.CtSha256Compress.count - 1) (by decide)
    rw [show Gen.CtSha256Compress.words (Gen.CtSha256Compress.count - 1) =
      Branch.RET.encode ⟨30#5⟩ by decide +kernel] at ret
    exact ret
  · exact fun _ h => h.regs 30 (by decide)
  · exact fun _ h => ⟨h.state, h.sp, h.regs, h.outside⟩

theorem invoke {pc : BitVec 64} {imm : BitVec 26} {t : StateSnap}
    (im : Image E base) (hr : Requirements E base c)
    (site : Link E pc (pcAt base 0) imm)
    (resume : E.code (pc + 4#64) w) (low : (pc + 4#64).toNat < 2 ^ 55)
    (entry : c.init = linked pc t) :
    Contract E pc (pc + 4#64) (atSnap c.s₀ t) (holds c.s₀ (Post c)) := by
  have lr : c.init.g[30] = pc + 4#64 := by rw [entry]; simp [linked]
  apply Walk.OpStep.call im.good im.det site (im.code 0 (by decide)) (im.low 0 (by decide))
  rw [← entry, ← lr]
  exact returns im hr (lr.symm ▸ resume) (by rw [lr]; exact low)

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Compression
end
