# SPDX-License-Identifier: Apache-2.0
"""Conditional input for two readable byte sequences sharing a length."""
from ..encodings import require
from .typed_spec import Interface, _check_listing, preserve_from


def emit(rows, *, left, right, length):
    rows = tuple(rows)
    require(length is not None and left != right, "expected three distinct inputs")
    _check_listing(rows, Interface(left, left, length))
    Interface(right, right, length)
    keep = preserve_from(rows)
    spans = []
    for side, reg, branch in (("left", left, "inl"), ("right", right, "inr")):
        spans.append(f"""
theorem Input.span{side.title()} {{s : State}} {{xs : Request}} (inp : Input s xs)
    (i : Nat) (hi : i < xs.length) :
    SpanAt (dataScope s xs) (addr s.regs.gpr[{reg}] i) 1 1 := by
  refine ⟨(inp.{side} i hi).low, Nat.mod_one _, ?_⟩
  intro j hj
  obtain rfl : j = 0 := by omega
  exact ⟨i,hi,Or.{branch} (by simp)⟩""")
    return f"""structure Request where
  length : Nat
  left : Nat → BitVec 8
  right : Nat → BitVec 8

def hit (xs : Request) (i : Nat) := decide (xs.left i ≠ xs.right i)
def result (xs : Request) (i : Nat) : BitVec 32 :=
  if i < xs.length then (xs.left i).setWidth 32 - (xs.right i).setWidth 32 else 0

def addr (base : BitVec 64) (i : Nat) := base + BitVec.ofNat 64 i
def dataScope (s : State) (xs : Request) (v : BitVec 64) : Prop :=
  ∃ i < xs.length, v = addr s.regs.gpr[{left}] i ∨ v = addr s.regs.gpr[{right}] i

structure Input (s : State) (xs : Request) : Prop where
  len : s.regs.gpr[{length}].toNat = xs.length
  left : ∀ i < xs.length, ReadOK s (initial s).V (addr s.regs.gpr[{left}] i) 1 (xs.left i)
  right : ∀ i < xs.length, ReadOK s (initial s).V (addr s.regs.gpr[{right}] i) 1 (xs.right i)
{chr(10).join(spans)}

def Same (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), {keep} ≤ j → g[j] = s.regs.gpr[j]

def Frame (s : State) (P : Vector (BitVec 64) 31 → Prop) (u : State) : Prop :=
  ∃ g, atState s g s.regs.SP_EL0 none (initial s).V u ∧ Same s g ∧ P g
"""
