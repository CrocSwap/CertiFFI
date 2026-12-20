/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.InputFrame
public import CertiFFI.Card.Rules.Release.Export.WordRunOfCode

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
open IsaWitness.Std.UserView (fetchAccess)
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

/-- Y2 narrows the host NORESIDUAL constraint at restoration to EL0
to aligned instruction addresses executable at entry. The translation
can fault, and no physical address is fixed across a kernel action. -/
def RestoredFetch (entry s : State) : Prop :=
  ∀ v : VA, v.toNat % 4 = 0 → (el0FetchPA? entry v).isSome →
    ∀ c, cfgAt s v = some c → (translate c (memOf s) fetchAccess v).residuals = []

theorem RestoredFetch.initial (entry : State) : RestoredFetch entry entry := by
  intro v _ live c cfg
  obtain ⟨pa,h⟩ := Option.isSome_iff_exists.mp live
  unfold el0FetchPA? at h
  simp only [cfg,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at h
  obtain ⟨x,ok,_⟩ := h
  exact WordRunOfCode.residuals_nil_of_fetch_ok c _ v ok

theorem RestoredFetch.after {entry s t : State} (h : RestoredFetch entry s) (f : WalkFrame s t) :
    RestoredFetch entry t := by
  intro v aligned live c cfg
  have before := (f.cfg v).symm.trans cfg
  exact f.clean v c before fetchAccess (h v aligned live c before)

theorem Start.btype {P : VA → Prop} {k l : OSWitness.Linux.LinuxK} {p : RunStep} {s : State}
    (start : Start P k p l s) (el : s.regs.PSTATE.EL = 0#2)
    (ref : p.pre.regs.PSTATE.EL = 0#2) : s.regs.PSTATE.BTYPE = p.pre.regs.PSTATE.BTYPE := by
  have h := congrArg (fun x : OSWitness.Machine.UserRegs => x.btype) start.regs.symm
  simpa only [OSWitness.Machine.userRegs,el,ref,beq_self_eq_true,↓reduceIte] using h

end CertiFFI.Card.Interrupt
end
