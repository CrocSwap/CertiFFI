/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Hidden

/-! All five overlapping decoder reads are determined by the successful
prefix and the per-call control and guarded-page instances. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView (fetchWord? el0FetchByte? el0FetchGuarded? fetchAccess)
open IsaWitness.Std.Translate (cfgAt okResult translate memOf)
open IsaWitness.Release.Export.TwoRunReachExec
set_option autoImplicit false
set_option maxRecDepth 20000

variable {P : VA → Prop} {p : RunStep} {k l : LinuxK} {s r a entry : State}
  {c d : Translate.Cfg}

theorem guardedOfWord {v : VA} {w : BitVec 32} (h : fetchWord? s v = some w) :
    (el0FetchGuarded? s v).isSome := by
  simp only [fetchWord?,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,first,_⟩ := h
  unfold el0FetchByte? at first
  unfold el0FetchGuarded?
  cases cfg : cfgAt s v with
  | none => simp [cfg] at first
  | some c =>
    simp only [cfg,Option.bind_eq_bind,Option.bind_some] at first
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases res : okResult (translate c (memOf s) fetchAccess v) with
    | none => simp [res] at first
    | some pair =>
      unfold okResult at res
      split at res
      · rename_i _ _ _ _ _ eq
        simp [UserView.okGuarded,eq]
      · cases res

theorem Template.events (h : Template entry s) :
    Register.SPESampleEvents.get s.regs = Register.SPESampleEvents.get entry.regs := by
  have e := h.fields (.bBitVec_64 .SPESampleEvents) (by decide +kernel)
  have z := congrArg (fun u : Regs => u.bank_BitVec_64 .SPESampleEvents) e
  change s.regs.bank_BitVec_64 _ = entry.regs.bank_BitVec_64 _
  simpa [Loc.copy] using z

theorem Template.subclass (h : Template entry s) :
    Register.SPESampleSubclass.get s.regs = Register.SPESampleSubclass.get entry.regs := by
  have e := h.fields (.bBitVec_8 .SPESampleSubclass) (by decide +kernel)
  have z := congrArg (fun u : Regs => u.bank_BitVec_8 .SPESampleSubclass) e
  change s.regs.bank_BitVec_8 _ = entry.regs.bank_BitVec_8 _
  simpa [Loc.copy] using z

theorem prefixAgree {w w' : BitVec 32}
    (left : ReachFrame (resetSeeV42 p.pre) r c)
    (right : ReachFrame (resetSeeV42 s) a d)
    (start : OpenStart P k p l s) (el : s.regs.PSTATE.EL = 0#2)
    (ref : p.pre.regs.PSTATE.EL = 0#2)
    (ctrl : Template entry (resetSeeV42 p.pre)) (ctrl' : Template entry (resetSeeV42 s))
    (gp : GuardTemplate entry p.pre) (gp' : GuardTemplate entry s)
    (got : fetchWord? (resetSeeV42 p.pre) p.pre.regs._PC = some w)
    (got' : fetchWord? (resetSeeV42 s) s.regs._PC = some w') :
    Agree updatedReads r.regs a.regs := by
  have x := (gp.walk (WalkFrame.reset p.pre)).eq (guardedOfWord got)
  have y := (gp'.walk (WalkFrame.reset s)).eq (guardedOfWord got')
  refine updatedAgree ?_ (left.compatible.trans right.compatible.symm)
    (left.pipe_eq right (ctrl.debug.trans ctrl'.debug.symm)) ?_ ?_
  · exact left.guarded.trans (x.trans ((congrArg (UserView.fetchGuarded entry)
      (start.pc el ref).symm).trans (y.symm.trans right.guarded.symm)))
  · exact (left.events.trans ctrl.events).trans (right.events.trans ctrl'.events).symm
  · exact (left.subclass.trans ctrl.subclass).trans (right.subclass.trans ctrl'.subclass).symm

/-- The reference takes no branch-target fault, so an actual start with its BTYPE or 0 takes none
either. The guarded bit of the page is a control that both share. -/
theorem OpenStart.branch {w : BitVec 32} (start : OpenStart P k p l s)
    (el : s.regs.PSTATE.EL = 0#2) (ref : p.pre.regs.PSTATE.EL = 0#2)
    (gp : GuardTemplate entry p.pre) (gp' : GuardTemplate entry s)
    (got : fetchWord? (resetSeeV42 s) s.regs._PC = some w)
    (h : IsaWitness.Release.Export.Walk.BranchOk p.pre) : IsaWitness.Release.Export.Walk.BranchOk s := by
  have bt := start.saved.btype
  rw [btype_of_el el,btype_of_el ref] at bt
  rcases bt with bt | bt
  · rcases h with clear | page
    · exact .inl (bt.trans clear)
    · have some := guardedOfWord ((resetWord s _).symm.trans got)
      have x := gp.eq (v := p.pre.regs._PC) (by rw [page]; rfl)
      have y := gp'.eq some
      rw [start.pc el ref] at y
      have off : UserView.fetchGuarded s p.pre.regs._PC = false := by
        refine y.trans (x.symm.trans ?_)
        exact congrArg (fun o : Option Bool => o.getD false) page
      rw [start.pc el ref] at some
      obtain ⟨g,eq⟩ := Option.isSome_iff_exists.mp some
      have value : UserView.fetchGuarded s p.pre.regs._PC = g :=
        congrArg (fun o : Option Bool => o.getD false) eq
      exact .inr (by rw [start.pc el ref,eq,← value,off])
  · exact .inl bt

end CertiFFI.Card.Interrupt
end
