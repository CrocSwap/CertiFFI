/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.StoppedPlacement
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.CmovLink

/-! Transport caller permissions to a functional image that hides a single PC.
Nested calls must supply their own return lookup in the restricted image. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Entry
open CertiFFI.Programs.Signer.Function.CTKernel
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
set_option autoImplicit false

variable {E : Env} {stop lr p q : BitVec 64} {s : State} {n : Nat}

theorem writeOKStop : WriteOK (stopAt E stop) s p n ↔ WriteOK E s p n := by
  constructor <;> intro h <;> exact ⟨h.access,h.inW⟩

theorem writeNormalStop : WriteNormalOK (stopAt E stop) s p n ↔ WriteNormalOK E s p n := by
  constructor <;> intro h <;> exact ⟨⟨h.access,h.inW⟩,h.normal⟩

theorem resumeStop (h : ∃ w, E.code lr w) (ne : lr ≠ stop) :
    ∃ w, (stopAt E stop).code lr w := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w,hw,ne⟩

theorem resumeLive (h : ∃ w, (stopAt E stop).code lr w) : ∃ w, E.code lr w := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w,hw.1⟩

theorem cmovAccessStop (ret : ∃ w, (stopAt E stop).code (EC.gprAt s 30) w)
    (h : EC.CmovAccess E p q s) : EC.CmovAccess (stopAt E stop) p q s :=
  ⟨h.rd,h.src,write8Stop.mpr h.wr,h.aliasOK,ret⟩

open IsaWitness.Forms.Impl.Forms

/-- Preserve the actual resume lookup when converting a placed BL to a block call. -/
def blockSite {w tw : BitVec 32} {imm : BitVec 26}
    (h : CalleeFrame.BlSite E p q w imm) (target : E.code q tw)
    (resume : ∃ word, E.code (p + 4#64) word) : EC.BlSite E p q :=
  ⟨w,imm,tw,h.mem,target,resume,h.cont,h.nr,h.cf,h.enc,by
    intro s pc
    simp only [Branch.BL.target,pc]
    exact h.tgt⟩

/-- The same call, with its target written in another way. -/
def atTarget {p q q' : VA} (same : q = q') (site : EC.BlSite E p q) : EC.BlSite E p q' :=
  same ▸ site

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
end
