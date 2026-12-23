# SPDX-License-Identifier: Apache-2.0
"""Bind the checked two-word fill/read schedule to a scalar header."""
from . import local_run
from .compose import Gap, compose
from .frame import infer
from .local_array import index_bound


def matches(rows):
    return local_run.matches(rows)


def plan(rows, interface):
    rows = tuple(rows)
    if not matches(rows):
        raise Gap(0, "local", "binding", "expected two-word stack fill and lookup")
    if (interface.length is not None or interface.inputs != (0, 1)
            or interface.result != 0 or interface.input_bits != (64, 64)
            or interface.result_bits != 64):
        raise Gap(0, "local", "binding", "expected two 64-bit inputs x0 x1 and result x0")
    infer(rows, interface.frame, index_bound=index_bound)
    return compose(rows, inputs={**interface.scalar_inputs, 31: "sp"}, local_read=7)


def reduction(rows, interface, program):
    """Emit after the linked scalar Spec and the three path contracts."""
    if program != plan(rows, interface):
        raise Gap(0, "local", "binding", "stale local array plan")
    return ("""open CertiFFI.Card.Entry.CallSafety.LocalArray
variable {E : Env}
""" + local_run.linked_helpers(rows) + _PROVE + local_run.JOIN + _PROJECT)


_PROVE = """
def scalarValue (_x0 x1 : BitVec 64) : BitVec 64 := x1

theorem prove (img : Image) (shape : Certify.MultiShape)
    (f : BitVec 64 → BitVec 64 → BitVec 64)
    (fit : shape = abi) (value : ∀ x0 x1, scalarValue x0 x1 = f x0 x1) :
    Spec img shape f := by
  refine ⟨fit, ?_⟩
  intro plan E s l good det cur budget entry retLow lr
  let a := initial s
  let P := stackScope s
  have snap : atSnap s a s := startSnap s
  have below : 16 ≤ a.sp.toNat := entry.1
  have low : a.sp.toNat ≤ 2^55 := entry.2.1
  have bottom : base a.sp 16 = s.regs.SP_EL0 - BitVec.ofNat 64 16 := by
    change base s.regs.SP_EL0 16 = _
    rw [base,Saved.addr,BitVec.ofInt_neg,BitVec.ofInt_natCast,BitVec.add_neg_eq_sub]
  have grant : ByteBudget E s (base a.sp 16) 16 := by rw [bottom]; exact budget
  have cover : ∀ j < 16, P (base a.sp 16 + BitVec.ofNat 64 j) := by
    intro j hj
    rw [bottom]
    exact ⟨j,hj,rfl⟩
"""


_PROJECT = """  have unchanged : Versions.Effect a.V z.V (base a.sp 16) 16 := by
    intro q away
    have out : ¬ P q := by
      change ¬ KitMem.InFootX (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16 q
      rintro ⟨j,hj,rfl⟩
      rw [bottom, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at away
      change j < 16 at hj
      omega
    change (path1.out img w).V q = a.V q
    rw [outsideStore img w sp1 q out, outside0 q out, entryV]
  rw [bottom] at unchanged
  refine ⟨z.g, z.V, ⟨done.1, done.2.1, done.2.2.1.trans restore, trivial,
    done.2.2.2.2⟩, ?_, unchanged, result.trans (value _ _)⟩
  intro j hj high
  exact preserved j high hj
"""


def scalar_spec():
    return """
def abi : Certify.MultiShape := ⟨[0,1], 0, 16⟩
abbrev steps (_s : State) : Nat := 14
def stackScope (s : State) (q : BitVec 64) : Prop :=
  KitMem.InFootX (s.regs.SP_EL0 - BitVec.ofNat 64 abi.frame) abi.frame q

def Same (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), 18 ≤ j → g[j] = s.regs.gpr[j]

def Done (s : State) (acc : BitVec 64) (u : State) : Prop :=
  ∃ (g : Vector (BitVec 64) 31) (V : Bytes), atState s g s.regs.SP_EL0 none V u ∧
    Same s g ∧ Versions.Effect (initial s).V V (s.regs.SP_EL0 - BitVec.ofNat 64 abi.frame) abi.frame ∧ g[0] = acc

def Spec (img : Image) (shape : Certify.MultiShape) (f : BitVec 64 → BitVec 64 → BitVec 64) : Prop :=
  shape = abi ∧ ∀ (plan : AccessPlan) (E : Env) (s : State),
    Loaded img plan E → E.Safe → CodeDet E.code → At E (site img 0) s →
    ByteBudget E s (s.regs.SP_EL0 - BitVec.ofNat 64 abi.frame) abi.frame →
    (abi.frame ≤ s.regs.SP_EL0.toNat ∧ s.regs.SP_EL0.toNat ≤ 2^55 ∧ s.regs.SP_EL0.toNat % 16 = 0) →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ dst, Run E (steps s) s dst ∧ Recorded plan E (stackScope s) (steps s) s dst ∧
      dst.regs._PC = E.ret ∧ Done s (f s.regs.gpr[0] s.regs.gpr[1]) dst
"""
