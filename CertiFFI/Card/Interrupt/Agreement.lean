/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Static
public import CertiFFI.Card.Interrupt.Step

/-! Separate user locations from the hidden decoder controls. Register
agreement concerns exactly the locations read by the selected program. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false
set_option maxRecDepth 20000

inductive Visible : Loc → Prop where
  | gpr (i : Fin 31) : Visible (.gpr i)
  | pc : Visible (.field ._PC)
  | sp : Visible (.field .SP_EL0)
  | flags : Visible .nzcv
  | btype : Visible (.pstate .BTYPE)
  | dit : Visible (.pstate .DIT)
  | ssbs : Visible (.pstate .SSBS)
  | il : Visible (.pstate .IL)
  | el : Visible (.pstate .EL)

def ControlAt (reads : List Loc) (base : Regs) (s : State) : Prop :=
  ∀ l ∈ reads, ¬ Visible l → l.copy s.regs base = base

variable {s t : State} {l : Loc}

theorem Visible.copy (v : Visible l) (el : s.regs.PSTATE.EL = 0#2)
    (el' : t.regs.PSTATE.EL = 0#2) (h : userRegs s = userRegs t) :
    l.copy s.regs t.regs = t.regs := by
  simp only [userRegs,UserView.projRegs,el,el',beq_self_eq_true,↓reduceIte,
    OSWitness.Machine.UserRegs.mk.injEq,UserView.UserRegs.mk.injEq] at h
  obtain ⟨⟨pc,sp,gpr,_,_,_,_,_,n,z,c,vf⟩,dit,ssbs,bt,il⟩ := h
  cases v with
  | gpr i =>
    have e : s.regs.gpr[i] = t.regs.gpr[i] := congrFun gpr i
    simp [Loc.copy,e]
  | pc => simp [Loc.copy,pc]
  | sp => simp [Loc.copy,sp]
  | flags => simp [Loc.copy,n,z,c,vf]
  | btype => simp [Loc.copy,PField.get,PField.set,bt]
  | dit => simp [Loc.copy,PField.get,PField.set,dit]
  | ssbs => simp [Loc.copy,PField.get,PField.set,ssbs]
  | il => simp [Loc.copy,PField.get,PField.set,il]
  | el =>
    have e := el.trans el'.symm
    simp [Loc.copy,PField.get,PField.set,e]

theorem decoderAgree {reads : List Loc} {base : Regs}
    (r : ControlAt reads base s) (a : ControlAt reads base t)
    (el : s.regs.PSTATE.EL = 0#2) (el' : t.regs.PSTATE.EL = 0#2)
    (regs : userRegs s = userRegs t) : Agree reads s.regs t.regs := by
  intro x hx
  by_cases vis : Visible x
  · exact vis.copy el el' regs
  have left : Agree [x] s.regs base := by simpa [Agree] using r x hx vis
  have right : Agree [x] t.regs base := by simpa [Agree] using a x hx vis
  exact IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts.agree_trans left
    (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts.agree_symm right) x
    (List.mem_singleton_self x)

end CertiFFI.Card.Interrupt
end
