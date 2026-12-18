/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Interface.CT.Entry
public import IsaWitness.ModelIface.Step.Interface.CT.Event
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.SvcDecode

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.CT.Layout
namespace CertiFFI.Card.Rules.Release.CT
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.CT
set_option autoImplicit false

/-- A record denotes one normal retirement. A fault or visit has no normal witness. -/
structure Tick where
  before : BitVec 64
  opcode : BitVec 32
  selected : Form
  after : BitVec 64
  slots : List (Option Event)

def successor (l : Layout) (i : Nat) : BitVec 64 :=
  if i < l.loads then pc l (i + 1) else (target l)

def expected (l : Layout) (i : Nat) : List (Nat × Option Nat × Nat) :=
  if i < l.loads then [(l.inputPA, some (input l).toNat, 8)] else []

def Bound (inv : InventoryWitnesses) (l : Layout) : Prop :=
  ∀ i, i ≤ l.loads →
    ∃ d, classify inv (word l i) = some d ∧ d.form = form l i

variable (real : Type) [SailReal real]

structure Normal (l : Layout) (i : Nat) (s t : State) (tick : Tick) : Prop where
  index : i ≤ l.loads
  start : s.regs._PC = pc l i
  first : s.regs._PC ≠ (target l)
  base : s.regs.gpr[1] = (input l)
  lr : s.regs.gpr[30] = (target l)
  installed : Installed l s
  fetched : Exception.SvcDecode.cycleA64Word s = some (word l i)
  cycle : (__TopLevel (real := real) () : SailM Unit) s = .ok () t
  el : t.regs.PSTATE.EL = 0#2
  a64 : t.regs.PSTATE.nRW = 0#1
  next : t.regs._PC = successor l i
  events : ∃ es, Cut s t es ∧ es.filterMap explicitRead = expected l i ∧
    tick = ⟨s.regs._PC, word l i, form l i, t.regs._PC, es.map slot⟩

/-- No skip rule. The last cycle must itself be the return. -/
def Run (l : Layout) (t : State) : Nat → State → List Tick → Prop
  | i, s, [] => i = l.loads + 1 ∧ s = t ∧ s.regs._PC = (target l)
  | i, s, a :: rest => ∃ u, Normal real l i s u a ∧ Run l t (i + 1) u rest

/-- X0 contains secret data. The other GPRs, status and non-secret bytes are public. -/
structure Final (l : Layout) (s t : State) : Prop where
  regs : ∀ i : Fin 31, i.val ≠ 0 → s.regs.gpr[i.val] = t.regs.gpr[i.val]
  stack : s.regs.SP_EL0 = t.regs.SP_EL0
  vector : s.regs._Z = t.regs._Z
  predicate : s.regs._P = t.regs._P
  firstFault : s.regs._FFR = t.regs._FFR
  fp : s.regs.FPCR = t.regs.FPCR ∧ s.regs.FPSR = t.regs.FPSR
  flags : s.regs.PSTATE = t.regs.PSTATE
  publicMem : ∀ p, PublicByte l p → s.mem.get? p = t.mem.get? p

/-- Ordered model pilot. Pointwise success is a conclusion for every admitted pair.
The profile and inventory must be fixed before the entries are quantified. -/
structure V1 (inv : InventoryWitnesses) (l : Layout) (profile : State → Prop) : Prop where
  binding : Bound inv l
  exercise : Exercised l profile
  paired : ∀ s t, Admitted l profile s → Admitted l profile t → Related l s t →
    ∃ xs u v, Run real l u 0 s xs ∧ Run real l v 0 t xs ∧ Final l u v

end CertiFFI.Card.Rules.Release.CT
