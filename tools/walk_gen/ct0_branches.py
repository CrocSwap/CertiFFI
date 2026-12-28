# SPDX-License-Identifier: Apache-2.0
"""CT0 branch facts for shared Recorded visits.

Selectors describe the input *at the comparison*, not a dataflow proof.
The prefix obligation ties it to the actual snapshot. A public parameter
is fixed outside the quantifier over entries, even when PCs repeat.
"""
from dataclasses import dataclass

from .ct0_route import lean_name
from .program import program
from .encodings import require
from .function_spec import FunctionSpec


@dataclass(frozen=True)
class Counter:
    """Value at the flag setter, indexed by the public iteration or rank."""
    head: int
    reg: int
    offset: int
    stride: int = 1


@dataclass(frozen=True)
class Controls:
    # Only explicitly public ABI scalars, with register at the test.
    scalars: tuple[tuple[str, int], ...] = ()
    counters: tuple[Counter, ...] = ()
    # Explicit common NZCV supplied by an invariant at these branch sites.
    flags: tuple[int, ...] = ()


def _setter(rows, site):
    """Never follow a fall-through past a join, call, or other flag setter."""
    targets = {r.targets[0] for r in rows if r.flow in ("jump", "branch")}
    for j in reversed(range(site)):
        r = rows[j]
        if j+1 in targets or r.flow != "next":
            break
        if r.tag in ("addsImm", "subsImm"):
            return r
        if r.tag not in ("addImm", "subImm", "orr", "orrImm", "eorShift", "rev",
                         "andShift", "addShift", "ubfm", "extr", "ldrbPost",
                         "ldrPost", "strPost", "strbPost", "strbU", "strU",
                         "ldrU", "ldur", "movz", "movk", "bic", "orn"):
            break
    return None


def _zero(site, row, bits, reg):
    sense = "" if row.tag == "cbz" else "!"
    return f"""
def test{site} (s : State) := {sense}(cbzIsZero {row.fields[0]}#1 {reg}#5 s.regs.gpr)

theorem agree{site} (value : BitVec {bits})
    (runs : Prefix I n (fun u => u.regs.gpr[{reg}].extractLsb' 0 {bits} = value))
    (kernel : LinuxK) (hs : reached I n s) (ht : reached I n t) :
    test{site} s = test{site} t := by
  have h := (runs.atVisit kernel hs).trans (runs.atVisit kernel ht).symm
  have low : s.regs.gpr[{reg}].setWidth {bits} = t.regs.gpr[{reg}].setWidth {bits} := by
    simpa [BitVec.extractLsb'] using h
  change ({sense}(s.regs.gpr[{reg}].setWidth {bits} == 0#{bits})) =
    ({sense}(t.regs.gpr[{reg}].setWidth {bits} == 0#{bits}))
  rw [low]
"""


def _flags(site, setter, counter):
    if setter is None:
        param, binder, fl = "fl", "(fl : BitVec 4)", "fl"
        post, proof, decl = "(flagsMatch (some fl))", "runs.atVisit kernel hu", ""
    else:
        fields = "⟨" + ",".join(map(str, setter.fields)) + "⟩"
        bits = 64 if setter.fields[0] else 32
        sub = str(setter.tag == "subsImm").lower()
        arg = "value"
        binder = f"(value : BitVec {bits})"
        if counter:
            binder = "(i : Nat)"
            expr = "i" if counter.stride == 1 else f"{counter.stride} * i"
            if counter.offset < 0:
                arg = f"(BitVec.ofNat {bits} ({expr}) - {-counter.offset}#{bits})"
            else:
                arg = f"(BitVec.ofNat {bits} ({expr} + {counter.offset}))"
        decl = f"""
def op{site} : AddSubImm.Fields := {fields}
def fl{site} {binder} := nzcv{bits} {sub} op{site} {arg}
"""
        param = "i" if counter else "value"
        fl = f"fl{site} {param}"
        operand = f"IsaWitness.Release.Export.KitL1.op64U op{site}.Rn v"
        if bits == 32:
            operand = f"({operand}).setWidth 32"
        post = f"""(fun u => ∃ v : IsaWitness.Std.UserView.UserRegs, {operand} = {arg} ∧
      flagsMatch (some (IsaWitness.Release.Export.KitL1.addSubImmU {sub} op{site} v).2) u)"""
        proof = f"""by
    obtain ⟨v,input,snap⟩ := runs.atVisit kernel hu
    exact match{bits} (by decide) input snap"""
    return decl + f"""
theorem fixed{site} {binder} (L : Labels)
    (atTest : ∀ u, reached I n u → flagsMatch (some ({fl})) u)
    (hs : reached I n s) : Fixed (L.point (reached I) n {site}) s :=
  fixed L {site} atTest hs

theorem recorded{site} {binder} (L : Labels)
    (runs : Prefix I n {post})
    (kernel : LinuxK) (hs : reached I n s) : Fixed (L.point (reached I) n {site}) s :=
  fixed{site} {param} L (fun u hu => {proof}) hs
"""


def render_branches(spec: FunctionSpec, rows, public: Controls):
    """Return a Lean module and all unresolved site indices with reasons."""
    args = {s.name: s for s in spec.scalars}
    scalar = {r: args[name] for name, r in public.scalars if name in args and 0 <= r < 31}
    counters = {c.head: c for c in public.counters}
    flags = set(public.flags)
    require(len(scalar) == len(public.scalars), "unknown or ambiguous public scalar")
    require(len(counters) == len(public.counters) and
            all(c.head in {loop.head for loop in spec.loops} and 0 <= c.reg < 31 and
                type(c.stride) is int and c.stride > 0 and type(c.offset) is int for c in public.counters), "bad public counter")
    ns = program().card + ".CT0Branch." + lean_name(spec.symbol)
    parts = [f"""-- Generated by walk_gen.ct0_branches. Do not edit.
module
public import {program().card}.CT0Branch
@[expose] public noncomputable section
namespace {ns}
open CertiFFI.Card.Walk.OpStep CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms OSWitness.Machine OSWitness.Linux
open CT0Decode CT0KernelEnv CT0LabelPlan
set_option autoImplicit false
variable {{I : State → Prop}} {{n : Nat}} {{s t : State}}
"""]
    gaps = {}
    for i, row in enumerate(rows):
        if row.tag in ("cbz", "cbnz"):
            sf, _, r = row.fields
            bits = 64 if sf else 32
            if r in scalar and scalar[r].bits >= bits:
                parts.append(_zero(i, row, bits, r))
                if row.tag == "cbnz":
                    gaps[i] = "zero agreement only, no CBNZ replay rule"
            else:
                gaps[i] = f"no public {bits}-bit scalar for register {r}"
        elif row.tag == "condBranch":
            if i in flags:
                flags.remove(i)
                parts.append(_flags(i, None, None))
                continue
            setter = _setter(rows, i)
            if setter is None:
                gaps[i] = "no supported public flag source"
                continue
            sf, _, r, _, _ = setter.fields
            c = counters.pop(row.targets[0], None) if row.targets[0] <= i else None
            if c:
                require(c.reg == r, "loop counter disagrees with flag setter")
            elif r not in scalar or scalar[r].bits < (64 if sf else 32):
                gaps[i] = f"no public comparison input for register {r}"
                continue
            parts.append(_flags(i, setter, c))
        elif row.flow == "branch":
            gaps[i] = "unknown conditional branch"
    require(not counters and not flags, "unused public counter or flags")
    return "".join(parts) + f"\nend {ns}\nend\n", gaps
