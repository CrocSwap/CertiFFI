# SPDX-License-Identifier: Apache-2.0
"""Bind the checked two-word fill/read schedule to a scalar header."""
from . import local_run
from .compose import Gap, compose
from .local_array import index_bound
from .scalar_frame import check_size
from .typed_spec import BranchCost

COST = BranchCost("", "14")
IMPORTS = (*("CertiFFI.Card.Walk." + name for name in
             ("OpStepBranch", "OpStepCompare", "OpStepScalar", "OpStepSigned", "Uxtx")),
           "CertiFFI.Card.Entry.CallSafety.LoopJoin",
           "CertiFFI.Card.Entry.CallSafety.LocalAccess",
           "CertiFFI.Card.Entry.CallSafety.VersionSnapshots")


def matches(rows):
    return local_run.matches(rows)


def selects(rows, interface):
    """Only this exact listing leaves the common scalar path."""
    return getattr(interface, "length", 0) is None and matches(rows)


def witness_kinds(rows, interface):
    """The lookup is run at both indices. Any other scalar needs one entry."""
    return ("scalar", "odd") if selects(rows, interface) else ("scalar",)


def plan(rows, interface):
    rows = tuple(rows)
    if not matches(rows):
        raise Gap(0, "local", "binding", "expected two-word stack fill and lookup")
    if (interface.length is not None or interface.inputs != (0, 1)
            or interface.result != 0 or interface.input_bits != (64, 64)
            or interface.result_bits != 64):
        raise Gap(0, "local", "binding", "expected two 64-bit inputs x0 x1 and result x0")
    check_size(rows, interface.frame, index_bound=index_bound)
    return compose(rows, inputs={**interface.scalar_inputs, 31: "sp"}, local_read=7)


def reduction(rows, interface, program):
    """Emit after the linked scalar Spec and the three path contracts."""
    if program != plan(rows, interface):
        raise Gap(0, "local", "binding", "stale local array plan")
    return ("""open CertiFFI.Card.Entry.CallSafety.LocalArray
variable {E : Env}
""" + local_run.linked_helpers(rows) + _PROVE + local_run.JOIN + _PROJECT)


_PROVE = """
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
  have atBottom : base a.sp 16 = s.regs.SP_EL0 - BitVec.ofNat 64 16 := by
    change base s.regs.SP_EL0 16 = _
    rw [base,Saved.addr,BitVec.ofInt_neg,BitVec.ofInt_natCast,BitVec.add_neg_eq_sub]
  have grant : ByteBudget E s (base a.sp 16) 16 := by rw [atBottom]; exact budget
  have cover : ∀ j < 16, P (base a.sp 16 + BitVec.ofNat 64 j) := by
    intro j hj
    rw [atBottom]
    exact ⟨j,hj,rfl⟩
"""


_PROJECT = """  have unchanged : Versions.Effect a.V z.V (base a.sp 16) 16 := by
    intro q away
    have out : ¬ P q := by
      change ¬ IsaWitness.Release.Export.KitMem.InFootX (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16 q
      rintro ⟨j,hj,rfl⟩
      rw [atBottom, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at away
      change j < 16 at hj
      omega
    change (path1.out img w).V q = a.V q
    rw [outsideStore img w sp1 q out, outside0 q out, entryV]
  rw [atBottom] at unchanged
  refine ⟨z.g, z.V, ⟨done.1, done.2.1, done.2.2.1.trans restore, trivial,
    done.2.2.2.2⟩, ?_, unchanged, result.trans (value _ _)⟩
  intro j hj high
  exact preserved j high hj
"""

