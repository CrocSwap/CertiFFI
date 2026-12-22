# SPDX-License-Identifier: Apache-2.0
"""Bind generated block records to the reached snapshot and one placed plan."""
from dataclasses import replace
import re

from .cli import camel_name
from .emit_block import split_basic_blocks
from .encodings import require
from .function_schedule import Schedule
from .function_spec import FunctionSpec
from .linked_cost import costs
from .program import program
from .record_block import emit_recorded_blocks
from .record_region import linked_regions
from .render import module


def _bind(text, name, method):
    """Retain exactly the symbolic load arguments and coverage of this edge."""
    token = "theorem " + method + " "
    require(text.count(token) == 1, "missing recorded edge " + method)
    sig = text.split(token)[1].split(" := by\n", 1)[0]
    params, result = sig.split(" :\n    RecordedContractN ")
    params = params.split("(V : Bytes)", 1)[1]
    loads, rest = params.split("\n    (hCode : CodeAt E base) ")
    values = re.findall(r"\((\w+) : ", loads)
    require(len(values) == loads.count(" : "), "unexpected load variables")
    checks, end = rest.split("\n    (align : Nat → Nat)")
    checks = "\n    " + checks
    names = re.findall(r"\((h\w+) : ", checks)
    require(names in (["hOk"], ["hOk", "hLow", "hCond"]), "unexpected branch obligations")
    cover = ""
    if "(cover :" in end:
        checks += "\n    (cover :" + end.split("(cover :")[1]
        cover = " cover"
    def snap(src):
        return re.sub(r"\b(g|sp|fl|V)\b", r"t.\1", src)
    args = " ".join(["base", "t.g", "t.sp", "t.fl", "t.V", *values, "h.code", *names])
    result = result.replace("(atState s₀ g sp fl V)", "(atSnap s₀ t)")
    require("(atSnap s₀ t)" in result, "unexpected entry state")
    return f"""
theorem {method} (h : Image plan E base align) (s₀ : State) (t : StateSnap){loads}{snap(checks)} :
    RecordedContractN {snap(result)} :=
  {name}RecordedBlocks.{method} E h.good h.det s₀ {args}
    align h.placed h.positive{cover}
"""


def _chain(index, edges):
    require(edges, "empty straight range")
    pcs = [edges[0][0]]
    total = 0
    args = []
    terms = []
    for start, end, steps, label in edges:
        require(start == pcs[-1] and end > start, "gap in linear calls")
        pcs.append(end)
        total += steps
        args.append(f"    ({label} : RecordedContractN plan E P {steps} (pcAt base {start}) "
                    f"(pcAt base {end}) p{start} p{end})")
        terms.append(label)
    expr = terms[-1]
    for term in reversed(terms[:-1]):
        expr = f"RecordedContractN.seq {term} ({expr})"
    return (f"\ntheorem chain{index} {{" + " ".join(f"p{i}" for i in pcs) +
            " : State → Prop}\n" + "\n".join(args) + " :\n" +
            f"    RecordedContractN plan E P {total} (pcAt base {pcs[0]}) (pcAt base {pcs[-1]}) "
            f"p{pcs[0]} p{pcs[-1]} :=\n  {expr}\n")


def _segments(plan, totals, stage):
    ns = program().gen
    name = camel_name(plan.spec.symbol)
    stop, = plan.returns
    imports = [f"{ns}.{name}RecordedBlock{b.idx}" for b in plan.blocks]
    fixed = bool(plan.spec.symbol in dict(program().fixed))
    if fixed:
        imports.append(f"{ns}.{name}RecordedRegion")
    body = f"""open {name} {name}Blocks {name}RecordedBlocks
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms OSWitness.Machine

structure Image (plan : AccessPlan) (E : Env) (base : BitVec 64) (align : Nat → Nat) : Prop where
  good : E.Safe
  det : CodeDet E.code
  code : CodeAt E base
  placed : ∀ i < {stop}, plan (pcAt base i) = some (operands i,align i)
  positive : ∀ i < count, 0 < align i

variable {{plan : AccessPlan}} {{E : Env}} {{base : BitVec 64}} {{align : Nat → Nat}} {{P : VA → Prop}}
"""
    paths = []
    for b in plan.blocks:
        text = (stage / f"{name}RecordedBlock{b.idx}.lean").read_text(encoding="utf-8")
        require(b.kind in ("fall", "condBranch"), "unsupported block kind")
        for suffix in (("",) if b.kind == "fall" else ("_taken", "_fall")):
            body += _bind(text, name, f"block{b.idx}{suffix}")
        if b.kind == "fall":
            paths.append((b.start, b.end, b.end-b.start, f"step{b.idx}"))
        else:
            require(b.branch_target == b.start, "expected single-block latch")
            paths.append((b.start, b.end, None, None))
    for i, child in plan.calls:
        paths.append((i, i+1, 1+totals[child, None], f"call{i}"))
    parts = [[]]
    cursor = 0
    for edge in sorted(paths):
        require(edge[0] == cursor, "missing or duplicated edge")
        cursor = edge[1]
        if edge[2] is None:
            parts.append([])
        else:
            parts[-1].append(edge)
    require(cursor == stop, "incomplete pre-return coverage")
    for i, part in enumerate(parts):
        body += _chain(i, part)
    return module(ns, name+"Segments", imports, body)


def generate(kernel, stage):
    owner = program()
    selected = replace(kernel, rows={s: kernel.rows[s] for s in owner.segments if s != owner.entry})
    linked_regions(kernel, selected, stage)
    totals = costs(owner, kernel)
    for sym, rows in selected.rows.items():
        name = camel_name(sym)
        links = tuple((i, kernel.edges[sym, i]) for i, r in enumerate(rows) if r.tag == "bl")
        frame = kernel.frames[sym]
        plan = Schedule(FunctionSpec(sym, (), frame, ()), frame, links, tuple(split_basic_blocks(rows)),
                        (len(rows)-1,), tuple(rows))
        if sym not in dict(owner.fixed):
            records = {p.name: p.read_text(encoding="utf-8") for p in stage.glob(name+"Record[0-9]*.lean")}
            files = emit_recorded_blocks(plan, rows, kernel.starts[sym], records, counted=True)
            for filename, text in files.items():
                with (stage / filename).open("x", encoding="utf-8") as dest:
                    dest.write(text)
        with (stage / (name+"Segments.lean")).open("x", encoding="utf-8") as dest:
            dest.write(_segments(plan, totals, stage))
