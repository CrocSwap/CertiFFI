/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.NoResidual
public import CertiFFI.Card.Rules.Release.Export.KitMemDefs
public import CertiFFI.Card.Bridge.Sail.AbstractRealRat
public import OSWitness.Standard.V1SealStep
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

end CertiFFI.Card.Interrupt
end
