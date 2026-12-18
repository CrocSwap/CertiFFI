/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.CT
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- Public layout for repeated loads from one aligned eight-byte object, then RET. -/
structure Layout where
  loads : Nat
  inputPA : Nat
  codePA : Nat
  codeVA : BitVec 64
  inputVA : BitVec 64
  targetVA : BitVec 64
  alignedVA : Mem.Store.isAligned inputVA 8 = true
  oneQuantity : Mem.Store.inQuantity16 inputVA 8

def pc (l : Layout) (i : Nat) : BitVec 64 := l.codeVA + BitVec.ofNat 64 (4 * i)
def input (l : Layout) : BitVec 64 := l.inputVA
def target (l : Layout) : BitVec 64 := l.targetVA

def word (l : Layout) (i : Nat) : BitVec 32 :=
  if i < l.loads then 0xf9400020#32 else 0xd65f03c0#32

def form (l : Layout) (i : Nat) : Form :=
  if i < l.loads then .ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned
  else .ret_aarch64_instrs_branch_unconditional_register

def PublicByte (l : Layout) (p : Nat) : Prop :=
  p < l.inputPA ∨ l.inputPA + 8 ≤ p

structure Valid (l : Layout) : Prop where
  count : l.loads ∈ [1, 2, 4, 8]
  aligned : l.inputPA % 8 = 0
  linked : l.codePA % 4 = 0
  apart : l.codePA + 4 * (l.loads + 1) ≤ l.inputPA ∨ l.inputPA + 8 ≤ l.codePA

structure Entry (l : Layout) (s : State) : Prop where
  valid : Valid l
  el : s.regs.PSTATE.EL = 0#2
  a64 : s.regs.PSTATE.nRW = 0#1
  start : s.regs._PC = pc l 0
  base : s.regs.gpr[1] = (input l)
  lr : s.regs.gpr[30] = (target l)
  initialized : ∀ j : Fin 8, (s.mem.get? (l.inputPA + j.val)).isSome = true

structure Installed (l : Layout) (s : State) : Prop where
  image : ∀ i, i ≤ l.loads → UserView.fetchWord? s (pc l i) = some (word l i)
  code : ∀ i, i ≤ l.loads → ∀ j : Fin 4,
    Translate.el0FetchPA? s (pc l i + BitVec.ofNat 64 j.val) = some (l.codePA + 4 * i + j.val)
  data : ∀ j : Fin 8,
    Translate.el0ReadPA? s ((input l) + BitVec.ofNat 64 j.val) = some (l.inputPA + j.val)

structure Related (l : Layout) (s t : State) : Prop where
  control : { s with mem := t.mem } = t
  publicMem : ∀ p, PublicByte l p → s.mem.get? p = t.mem.get? p

def Different (l : Layout) (s t : State) : Prop :=
  ∃ j : Fin 8, s.mem.get? (l.inputPA + j.val) ≠ t.mem.get? (l.inputPA + j.val)

/-- Deployment supplies the entry profile, including the loader and environment restrictions.
The consumer must pin this predicate and show its scope independently. -/
def Admitted (l : Layout) (profile : State → Prop) (s : State) : Prop :=
  Entry l s ∧ Installed l s ∧ profile s

def Exercised (l : Layout) (profile : State → Prop) : Prop :=
  ∃ s t, Admitted l profile s ∧ Admitted l profile t ∧ Related l s t ∧ Different l s t

end CertiFFI.Card.Rules.Release.CT
