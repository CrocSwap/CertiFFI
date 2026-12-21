/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.CalleeFrame
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0KernelEnv

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Linked
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0KernelEnv
set_option autoImplicit false

/-- The code image, rather than a relocatable listing, determines the actual BL instruction. -/
structure LinkedCall (E : Env) (pc target : BitVec 64) where
  word : BitVec 32
  imm : BitVec 26
  site : BlSite E pc target word imm

namespace LinkedCall
variable {E : Env} {pc target : BitVec 64} (c : LinkedCall E pc target)

theorem word_eq (det : CodeDet E.code) {w : BitVec 32} (mem : E.code pc w) :
    c.word = w := det _ _ _ c.site.mem mem

def before {E : Env} {pc : BitVec 64} (P : State → Prop) (s : State) := At E pc s ∧ P s

def after (c : LinkedCall E pc target) (P : State → Prop) (t : State) :=
  At E target t ∧ ∃ s, before (E := E) (pc := pc) P s ∧ BlPost s t c.imm

theorem progress (c : LinkedCall E pc target) (good : E.Safe) (det : CodeDet E.code)
    {s : State} (hs : At E pc s) : ∃ t, UserCycle Rat fullInventory s t := by
  obtain ⟨t, _, _, bp, _⟩ := step_bl_at good det c.site hs
  exact ⟨t, bp.cycle⟩

theorem advance (good : E.Safe) (det : CodeDet E.code) {P : State → Prop} {s t : State}
    (hs : before (E := E) (pc := pc) P s) (cyc : UserCycle Rat fullInventory s t) :
    c.after P t := by
  obtain ⟨v, _, hv, bp, _⟩ := step_bl_at good det c.site hs.1
  cases userCycle_det cyc bp.cycle
  exact ⟨hv, s, hs, bp⟩

theorem link {P : State → Prop} {t : State} (h : c.after P t) :
    t.regs.gpr[30] = pc + 4#64 := by
  obtain ⟨_, s, hs, bp⟩ := h
  rw [bp.gpr, hs.1.1]
  simp

end LinkedCall
end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Linked
end
