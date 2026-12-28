/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.NoResidual
public import CertiFFI.Card.Rules.Release.Export.KitMemDefs
public import CertiFFI.Card.Bridge.Sail.AbstractRealRat
public import OSWitness.Standard.V1SealPath
public import OSWitness.Contract.Resume
public import IsaWitness.Cycle.Interface.UserMemFetch
public import CertiFFI.Card.Interrupt.FetchOffGICDefs

/-! A single interrupted instruction. The reference step is fixed before
the actual starting state. A previous failed attempt may already have
installed some of the reference output bytes. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
set_option autoImplicit false

def content (k : LinuxK) (s : State) (v : VA) :=
  OSWitness.Linux.space.content k (userSide s) v

structure Start (P : VA → Prop) (k : LinuxK) (p : RunStep) (l : LinuxK) (s : State) : Prop where
  regs : userRegs p.pre = userRegs s
  bytes : ∀ v, TagClosed P v →
    content l s v = content k p.pre v ∨ content l s v = content k p.post v

def translated (s : State) (v : VA) (a : Nat) : Prop :=
  el0ReadPA? s v = some a ∨ IsaWitness.Std.Leak.el0WritePA? s v = some a ∨
    el0FetchPA? s v = some a

/-- An exception ends at the actual handoff. Hold the original translation
fixed when measuring physical changes at that boundary. -/
def Changed (s t : State) (v : VA) : Prop :=
  v.getLsbD 55 = false ∧
    if t.regs.PSTATE.EL = 0#2 then userMem s v ≠ userMem t v
    else ∃ a, translated s v a ∧ s.mem.get? a ≠ t.mem.get? a

/-- A changed byte belongs to the work set and the actual starting content
was different from the intended value. This applies also to partial stores. -/
def Impact (P : VA → Prop) (k : LinuxK) (p : RunStep) (l : LinuxK) (s t : State) : Prop :=
  ∀ v, Changed s t v → TagClosed P v ∧ content l s v ≠ content k p.post v

structure Commit (P : VA → Prop) (k : LinuxK) (p : RunStep) (l : LinuxK) (s t : State) : Prop where
  regs : userRegs p.post = userRegs t
  bytes : ∀ v, TagClosed P v → content k p.post v = content l t v
  impact : Impact P k p l s t

structure Retry (P : VA → Prop) (k : LinuxK) (p : RunStep) (l : LinuxK) (s t : State) : Prop where
  regs : userRegs p.pre = userRegs t
  bytes : ∀ v, TagClosed P v → content l t v = content l s v ∨ content l t v = content k p.post v
  impact : Impact P k p l s t

def Outcome (P : VA → Prop) (Config : LinuxK → State → Prop)
    (k : LinuxK) (p : RunStep) (l : LinuxK) (s t : State) : Prop :=
  if t.regs.PSTATE.EL = 0#2 then Commit P k p l s t ∧ Config l t
  else Commit P k p l s t ∨ Retry P k p l s t

/-- Both input configurations are supplied by induction. The reference
configuration advances on a commit and stays fixed during a retry. Before the
cycle, the actual EL0 fetch at the PC is off the GIC window (D2785): the
architecture's origin theorem takes it at the cycle's start state. -/
def Form (P : VA → Prop) (Config : LinuxK → State → Prop) (k : LinuxK) (p : RunStep) : Prop :=
  Config k p.pre → ∀ l s, Config l s → (s = p.pre ∨ NoResidual.AtFetch s) → Start P k p l s →
    s.regs.PSTATE.EL = 0#2 →
    FetchNoGIC.FetchOffGIC s ∧ ∀ t, SailCycleV42 Rat s t → Outcome P Config k p l s t

/-! A function entered through a pointer starts with BTYPE nonzero. An exception in its first
instruction may save that BTYPE or 0. So a retry has the BTYPE of the reference or 0. After the
instruction both agree again. -/

/-- The user registers without BTYPE. -/
def unbranched (u : OSWitness.Machine.UserRegs) : OSWitness.Machine.UserRegs := {u with btype := 0#2}

/-- The same user registers, except that BTYPE may have become 0. -/
structure Saved (s t : State) : Prop where
  regs : unbranched (userRegs s) = unbranched (userRegs t)
  btype : (userRegs t).btype = (userRegs s).btype ∨ (userRegs t).btype = 0#2

structure OpenStart (P : VA → Prop) (k : LinuxK) (p : RunStep) (l : LinuxK) (s : State) : Prop where
  saved : Saved p.pre s
  bytes : ∀ v, TagClosed P v →
    content l s v = content k p.pre v ∨ content l s v = content k p.post v

structure OpenRetry (P : VA → Prop) (k : LinuxK) (p : RunStep) (l : LinuxK) (s t : State) : Prop where
  saved : Saved s t
  bytes : ∀ v, TagClosed P v → content l t v = content l s v ∨ content l t v = content k p.post v
  impact : Impact P k p l s t

def OpenOutcome (P : VA → Prop) (Config : LinuxK → State → Prop)
    (k : LinuxK) (p : RunStep) (l : LinuxK) (s t : State) : Prop :=
  if t.regs.PSTATE.EL = 0#2 then Commit P k p l s t ∧ Config l t
  else Commit P k p l s t ∨ OpenRetry P k p l s t

/-- `Form` for an actual start whose BTYPE is that of the reference or 0. -/
def OpenForm (P : VA → Prop) (Config : LinuxK → State → Prop) (k : LinuxK) (p : RunStep) : Prop :=
  Config k p.pre → ∀ l s, Config l s → (s = p.pre ∨ NoResidual.AtFetch s) → OpenStart P k p l s →
    s.regs.PSTATE.EL = 0#2 →
    FetchNoGIC.FetchOffGIC s ∧ ∀ t, SailCycleV42 Rat s t → OpenOutcome P Config k p l s t

variable {P : VA → Prop} {k l : LinuxK} {p : RunStep} {s t : State} {v : VA}

theorem content_of_raw {a b : State} (h : userMem a v = userMem b v) :
    content k a v = content k b v := by
  change (userMem a v <|> OSWitness.Linux.space.stored k v) =
    (userMem b v <|> OSWitness.Linux.space.stored k v)
  rw [h]

theorem Start.clean (a : Start P k p l s) (hv : TagClosed P v)
    (eq : userMem p.pre v = userMem p.post v) : content l s v = content k p.pre v := by
  exact (a.bytes v hv).elim id fun h => h.trans (content_of_raw eq).symm

theorem Start.changed (a : Start P k p l s) (b : Impact P k p l s t) (h : Changed s t v) :
    userMem p.pre v ≠ userMem p.post v := by
  obtain ⟨hv,ne⟩ := b v h
  exact fun eq => ne ((a.clean hv eq).trans (content_of_raw eq))

theorem Retry.start (b : Retry P k p l s t) (a : Start P k p l s) : Start P k p l t := by
  refine ⟨b.regs,fun v hv => ?_⟩
  rcases b.bytes v hv with eq | eq
  · rw [eq]; exact a.bytes v hv
  · exact .inr eq

theorem unbranched_eq {u v : OSWitness.Machine.UserRegs} (h : unbranched u = unbranched v)
    (b : u.btype = v.btype) : u = v := by
  cases u
  cases v
  simp only [unbranched,OSWitness.Machine.UserRegs.mk.injEq] at h b ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,b,h.2.2.2.2⟩

theorem Saved.of_eq (h : userRegs s = userRegs t) : Saved s t :=
  ⟨congrArg unbranched h,.inl (congrArg (fun u => u.btype) h).symm⟩

theorem Saved.trans {u : State} (h : Saved s t) (g : Saved t u) : Saved s u :=
  ⟨h.regs.trans g.regs,g.btype.elim (fun e => h.btype.imp e.trans e.trans) .inr⟩

theorem Saved.exact (h : Saved s t) (zero : (userRegs s).btype = 0#2) : userRegs s = userRegs t :=
  unbranched_eq h.regs (zero.trans (h.btype.elim (fun e => e.trans zero) id).symm)

theorem Start.opened (h : Start P k p l s) : OpenStart P k p l s :=
  ⟨.of_eq h.regs,h.bytes⟩

theorem OpenStart.clean (a : OpenStart P k p l s) (hv : TagClosed P v)
    (eq : userMem p.pre v = userMem p.post v) : content l s v = content k p.pre v :=
  (a.bytes v hv).elim id fun h => h.trans (content_of_raw eq).symm

theorem OpenStart.changed (a : OpenStart P k p l s) (b : Impact P k p l s t)
    (h : Changed s t v) : userMem p.pre v ≠ userMem p.post v := by
  obtain ⟨hv,ne⟩ := b v h
  exact fun eq => ne ((a.clean hv eq).trans (content_of_raw eq))

theorem OpenRetry.start (b : OpenRetry P k p l s t) (a : OpenStart P k p l s) :
    OpenStart P k p l t := by
  refine ⟨a.saved.trans b.saved,fun v hv => ?_⟩
  rcases b.bytes v hv with eq | eq
  · rw [eq]; exact a.bytes v hv
  · exact .inr eq

theorem btype_of_el (el : s.regs.PSTATE.EL = 0#2) : (userRegs s).btype = s.regs.PSTATE.BTYPE := by
  simp only [OSWitness.Machine.userRegs,el,beq_self_eq_true,↓reduceIte]

/-- From BTYPE 0 the open retry is the exact one. -/
theorem OpenRetry.exact (b : OpenRetry P k p l s t) (a : Start P k p l s)
    (zero : (userRegs p.pre).btype = 0#2) : Retry P k p l s t := by
  exact ⟨a.regs.trans (b.saved.exact (a.regs ▸ zero)),b.bytes,b.impact⟩

/-- A reference that starts with BTYPE 0 gives the exact form. -/
theorem OpenForm.form {Config : LinuxK → State → Prop} (h : OpenForm P Config k p)
    (el : p.pre.regs.PSTATE.EL = 0#2) (zero : p.pre.regs.PSTATE.BTYPE = 0#2) :
    Form P Config k p := by
  intro pre l s cfg clean start low
  have rz : (userRegs p.pre).btype = 0#2 := (btype_of_el el).trans zero
  obtain ⟨off,all⟩ := h pre l s cfg clean start.opened low
  refine ⟨off,fun t cy => ?_⟩
  have out := all t cy
  unfold OpenOutcome at out
  unfold Outcome
  split
  · rwa [ite_eq_left ‹_›] at out
  · rw [ite_eq_right ‹_›] at out
    exact out.imp_right fun r => r.exact start rz

theorem OpenOutcome.of_commit {Config : LinuxK → State → Prop} (commit : Commit P k p l s t)
    (preserve : t.regs.PSTATE.EL = 0#2 → Config l t) : OpenOutcome P Config k p l s t := by
  unfold OpenOutcome
  split
  · exact ⟨commit,preserve ‹_›⟩
  · exact .inl commit

theorem OpenOutcome.of_retry {Config : LinuxK → State → Prop} (away : t.regs.PSTATE.EL ≠ 0#2)
    (retry : OpenRetry P k p l s t) : OpenOutcome P Config k p l s t := by
  unfold OpenOutcome
  rw [ite_eq_right away]
  exact .inr retry

end CertiFFI.Card.Interrupt
end
