# SPDX-License-Identifier: Apache-2.0
"""Conditional read-only record contracts for a placed listing and a word selector."""
from dataclasses import dataclass

from ..encodings import require
from .typed_spec import InputCost, Interface, _check_listing, preserve_from


@dataclass(frozen=True)
class RecordInterface:
    input: int
    result: int
    length: int
    selector: int
    fields: tuple[tuple[int, int], ...]
    stride: int

    def __post_init__(self):
        require(self.length is not None, "expected count")
        Interface(self.input, self.result, self.length)
        require(type(self.selector) is int and 0 <= self.selector < 18 and
                self.selector not in (self.input, self.length), "invalid selector register")
        require(self.fields and type(self.stride) is int and self.stride > 0, "empty layout")
        end = 0
        for off, size in self.fields:
            require(type(off) is int and type(size) is int and size in (1, 2, 4, 8) and
                    end <= off and off + size <= self.stride and
                    off % size == self.stride % size == 0, "invalid field layout")
            end = off + size


def emit(rows, interface: RecordInterface, *, steps: InputCost):
    """The caller supplies a generated exact cost over xs and key, including RET."""
    rows = tuple(rows)
    a = interface
    _check_listing(rows, a)
    keep = preserve_from(rows)
    require(isinstance(steps, InputCost) and isinstance(steps.expr, str) and
            steps.expr.strip() and len(steps.expr.splitlines()) == 1, "expected input cost")
    ptr = f"s.regs.gpr[{a.input}]"
    stride = a.stride
    align = max(size for _, size in a.fields)
    fields, reads, spans = [], [], []
    for off, size in a.fields:
        fields.append(f"  f{off} : BitVec {8 * size}")
        at = f"addr {ptr} i" + (f" + {off}#64" if off else "")
        offset = f"{stride} * i" + (f" + {off}" if off else "")
        start = "by unfold addr; rw [BitVec.add_assoc, BitVec.ofNat_add]" if off else "rfl"
        reads.append(f"""  read{off} : ∀ i (hi : i < xs.length),
    ReadOK s (initial s).V ({at}) {size} xs[i].f{off}""")
        spans.append(f"""
theorem Input.span{off} {{s : State}} {{xs : List Record}} {{k : BitVec 32}}
    (inp : Input s xs k) (i : Nat) (hi : i < xs.length) :
    SpanAt (scope {ptr} xs.length) ({at}) {size} {size} := by
  have whole : SpanAt (scope {ptr} xs.length) {ptr} ({stride} * xs.length) {align} :=
    ⟨inp.low, inp.aligned, fun j h => ⟨j,h,rfl⟩⟩
  have start : {at} = {ptr} + BitVec.ofNat 64 ({offset}) := {start}
  apply whole.narrow ({offset}) (by omega) start
  have := inp.low
  have := inp.aligned
  rw [start, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega""")
    return f"""structure Record where
{chr(10).join(fields)}

def scope (base : BitVec 64) (n : Nat) (p : BitVec 64) : Prop :=
  ∃ i < {stride} * n, p = base + BitVec.ofNat 64 i

def addr (base : BitVec 64) (i : Nat) := base + BitVec.ofNat 64 ({stride} * i)

structure Input (s : State) (xs : List Record) (k : BitVec 32) : Prop where
  len : s.regs.gpr[{a.length}].toNat = xs.length
  low : {ptr}.toNat + {stride} * xs.length ≤ 2^55
  aligned : {ptr}.toNat % {align} = 0
  key : s.regs.gpr[{a.selector}].extractLsb' 0 32 = k
{chr(10).join(reads)}
{chr(10).join(spans)}

abbrev dataScope (s : State) (xs : List Record) := scope {ptr} xs.length

{steps.prelude}
abbrev steps (xs : List Record) (key : BitVec 32) : Nat := {steps.expr}

def Same (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), {keep} ≤ j → g[j] = s.regs.gpr[j]

def Done (s : State) (acc : BitVec 64) (u : State) : Prop :=
  ∃ g : Vector (BitVec 64) 31, atState s g s.regs.SP_EL0 none (initial s).V u ∧
    Same s g ∧ g[{a.result}] = acc

def Spec (img : BitVec 64) (f : List Record → BitVec 32 → BitVec 64) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State) (xs : List Record) (key : BitVec 32),
    Loaded img plan E → E.Safe → CodeDet E.code → At E (site img 0) s →
    Input s xs key → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ dst, Run E (steps xs key) s dst ∧ Recorded plan E (dataScope s xs) (steps xs key) s dst ∧
      dst.regs._PC = E.ret ∧ Done s (f xs key) dst
"""
