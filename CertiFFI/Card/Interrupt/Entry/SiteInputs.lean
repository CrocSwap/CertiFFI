/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Allowed
public import CertiFFI.Card.Interrupt.Entry.ReadInventory

open IsaWitness.Release.Export.KitLdpPost (baseVal)
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.LdstKit (spBad)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000

structure SiteInputs (P : VA → Prop) (p : RunStep) (m a₀ : State)
    (Rel : State → State → Prop) (Stop : State → State → State → exception → State → Prop)
    (R : List Loc) (okCall : {α : Type} → State → Call α → Prop) : Prop where
  kit : Kit Rel Stop R replayWrites @okCall
  reads : openReads decoderReads ⊆ R
  gpr : m.regs.gpr = p.pre.regs.gpr
  sp : m.regs.SP_EL0 = p.pre.regs.SP_EL0
  /-- Neither decoder input takes the branch-target fault. Their BTYPE may differ. -/
  ref : CertiFFI.Card.Walk.Unfaulted m.regs
  act : CertiFFI.Card.Walk.Unfaulted a₀.regs
  lse : featureAt m.regs .FEAT_LSE2 = true
  calls : ∀ see op, GprCalls Rel Stop m.mem a₀.mem (Register.SEE.set see m.regs)
    (Register.SEE.set see a₀.regs)
    op (@Allowed P p op)
  late : ∀ see op, LateCalls (fun x => x = Register.SEE.set see m.regs)
    m.mem op (@Allowed P p op)

variable {P : VA → Prop} {p : RunStep} {m a₀ : State}
  {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}

namespace SiteInputs
variable (h : SiteInputs P p m a₀ Rel Stop R @okCall)
include h

theorem base (n : BitVec 5) : baseVal n m.regs = baseVal n p.pre.regs := by
  simp only [baseVal,IsaWitness.Forms.Impl.Forms.AddSubShift.rd64,h.sp,h.gpr]

theorem stack (see : Int) (aligned : p.pre.regs.SP_EL0.toNat % 16 = 0) :
    spBad (Register.SEE.set see m.regs) = false := by
  have eq : ArmFull.Functions.Align_bits m.regs.SP_EL0 16 = m.regs.SP_EL0 := by
    apply BitVec.eq_of_toNat_eq
    rw [IsaWitness.Std.Mem.Store.alignBits16_toNat,h.sp]
    omega
  unfold spBad
  rw [show (Register.SEE.set see m.regs).SP_EL0 = m.regs.SP_EL0 from rfl,eq]
  simp

theorem short : shortReads ⊆ R := by
  refine List.Subset.trans (fun x hx => mem_openReads.mpr ⟨?_,?_⟩) h.reads
  · unfold decoderReads; simp [hx]
  · rintro rfl
    exact (by decide +kernel : .pstate .BTYPE ∉ shortReads) hx

end SiteInputs

end CertiFFI.Card.Interrupt.Entry
end
