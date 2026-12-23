# SPDX-License-Identifier: Apache-2.0
"""Comparison provenance along a single recorded loop path."""
from dataclasses import dataclass

from .compose import Gap
from .transfer import writes_flags


def producer(rows, path, consumer):
    """Find the reaching NZCV definition, respecting snapshot barriers."""
    for i in reversed(path.words[:path.words.index(consumer)]):
        row = rows[i]
        if writes_flags(row):
            return i
        if row.tag in ("cbz", "cbnz", "tbz", "tbnz", "jump"):
            break
    raise Gap(consumer, rows[consumer].tag, "flags", "missing reaching NZCV definition")


@dataclass(frozen=True)
class ImmediateTest:
    word: int
    operand: str
    immediate: int

    def predicate(self, cond):
        comparison = f"({self.operand} == {self.immediate}#64)"
        return comparison if cond == 0 else "!" + comparison


@dataclass(frozen=True)
class RegisterTest:
    word: int
    left: str
    right: str

    def predicate(self, cond):
        comparison = f"({self.left} == {self.right})"
        return comparison if cond == 0 else "!" + comparison


def select(row, predicate, left, right):
    otherwise = f"({right} + 1#64)" if row.tag == "csinc" else right
    return f"(if {predicate} then {left} else {otherwise})"


def select_step(row, i, prev, nxt, comparison, source, producer_row):
    """Prove against the flags at the select and the GPRs at the comparison."""
    _, rm, cond, rn, rd = row.fields
    fields = producer_row.fields
    current = f"{prev}.g"
    flags = f"({prev}.fl.getD 0#4)"
    if producer_row.tag == "subsShift":
        cmp_rm, cmp_rn = fields[2], fields[4]
        test = RegisterTest(comparison, f"{source}.g[{cmp_rn}]", f"{source}.g[{cmp_rm}]")
        proof = f"Loop.cmpZero {source}.g {cmp_rm} {cmp_rn} (by decide) (by decide)"
    else:
        _, _, reg, imm, sh = fields
        test = ImmediateTest(comparison, f"{source}.g[{reg}]", imm << (12 * sh))
        regs = f"(snapRegs (site img {comparison}) {source}.g {source}.sp 0#4)"
        proof = f"Counter.subsImm64 ⟨1,31,{reg},{imm},{sh}⟩ {regs} rfl"
    predicate = test.predicate(cond)
    def read(r, gpr):
        return "0#64" if r == 31 else f"{gpr}[{r}]"
    rhs = select(row, predicate, read(rn, current), read(rm, current))
    # Keep the preceding snapshot chain opaque during select reduction.
    left, right = read(rn, "baseRegs"), read(rm, "baseRegs")
    abstract = select(row, "b", left, right)
    method = "eqFlag" if cond == 0 else "neFlag"
    inc = "true" if row.tag == "csinc" else "false"
    ctor = ", ".join(map(str, row.fields))
    ops = f"(Conditional.{row.tag.capitalize()}.operands ⟨{ctor}⟩)"
    return f"""have pred{i} : condHolds {cond}#4 {flags} = {predicate} := by
  exact Loop.{method} ({proof})
have eq{i} : {nxt}.g = {current}.setIfInBounds {rd} {rhs} := by
  have chooseStep (baseRegs : Vector (BitVec 64) 31) (pc sp : BitVec 64) (fl : BitVec 4)
      (b : Bool) (pred : condHolds {cond}#4 fl = b) :
      KitL1.selectU {inc} false {ops} (snapRegs pc baseRegs sp fl) = {abstract} := by
    have h := FlagValue.select_eq baseRegs pc sp {inc} false {ops} fl
    change _ = (if condHolds {cond}#4 fl then {left} else Conditional.alter {inc} false {right}) at h
    rw [pred] at h
    exact h
  have chosen := chooseStep {current} (site img {i}) {prev}.sp {flags} _ pred{i}
  exact congrArg (fun z => {current}.setIfInBounds {rd} z) chosen"""
