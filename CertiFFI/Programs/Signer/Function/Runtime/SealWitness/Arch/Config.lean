/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Slots
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.UserTree
import CertiFFI.Card.Rules.Release.Export.CT0Frame
import CertiFFI.Card.Rules.Release.Export.SveV1Closed

open IsaWitness.Release.Export.SveV1Closed (modelFacts_ForArch)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
variable {bt : ProgramWitness.Boot}
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
attribute [local instance] modelFacts_ForArch

structure Low (c : Cfg) : Prop where
  g4 : c.tgx = .TGx_4KB
  ia : c.iaBits = 48
  base : c.tableBase0 = root
  ee : c.ee = false
  oa : 36 ≤ c.oaBits ∧ c.oaBits < 56
  epd : c.epd = false
  e0pd : c.e0pd = false
  tbi : c.tbi = true
  mair : field c.mair.toNat 7 0 = 255

private def valid (c : Cfg) : Bool :=
  (match c.tgx with | .TGx_4KB => true | _ => false) &&
  c.iaBits == 48 && c.tableBase0 == root && !c.ee && decide (36 ≤ c.oaBits) &&
  decide (c.oaBits < 56) && !c.epd && !c.e0pd && c.tbi && field c.mair.toNat 7 0 == 255

private theorem low0 : (cfgAt (initial bt ∅) 0#64).any valid = true := by cases bt <;> decide +kernel
private theorem high0 :
    (cfgAt (initial bt ∅) 0xffff000000000000#64).any (·.e0pd) = true := by cases bt <;> decide +kernel

theorem half (va : BitVec 64) :
    ∃ c, cfgAt (stateOf bt) va = some c ∧
      ((upperHalf va = false ∧ Low c) ∨ (upperHalf va = true ∧ c.e0pd = true)) := by
  have hr : (stateOf bt).regs = (initial bt ∅).regs := by
    have h : ∀ m, (initial bt m).regs = (initial bt ∅).regs := fun _ => rfl
    exact h (memoryOf bt)
  rw [IsaWitness.Release.TwoRun.cfgAt_sameRegs hr]
  cases u : upperHalf va with
  | false =>
    rw [cfgAt_sameVARange _ va 0#64 u]
    have h := low0 (bt := bt)
    cases hc : cfgAt (initial bt ∅) 0#64 <;> rw [hc] at h
    · cases h
    rename_i c
    have ok : valid c = true := h
    simp only [valid,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',decide_eq_true_eq,and_assoc] at ok
    obtain ⟨g,i,b,e,l,t,p,q,a,r⟩ := ok
    refine ⟨c,rfl,.inl ⟨rfl,?_,i,b,e,⟨l,t⟩,p,q,a,r⟩⟩
    revert g; cases c.tgx <;> intro g <;> first | rfl | cases g
  | true =>
    rw [cfgAt_sameVARange _ va 0xffff000000000000#64 u]
    have h := high0 (bt := bt)
    cases hc : cfgAt (initial bt ∅) 0xffff000000000000#64 <;> rw [hc] at h
    · cases h
    exact ⟨_,rfl,.inr ⟨rfl,h⟩⟩

end CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
end
