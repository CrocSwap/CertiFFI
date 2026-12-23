# SPDX-License-Identifier: Apache-2.0
"""Linked platform instances of a record fold for both selector outcomes."""
from ..encodings import require
from .witnesses import VA_LIMIT, _free_word, _image, _payload


def _case(fn, a, data, cert, kind, values, key, tag):
    n = int(kind != "empty")
    regs = "(Vector.replicate 31 0)"
    for reg, raw in ((a.input, data), (a.length, n), (a.selector, (1 << 63) + key)):
        regs = f"({regs}.setIfInBounds {reg} {raw})"
    reads = []
    for (off, size), value in zip(a.fields, values, strict=True):
        if not n:
            reads.append("  · intro i hi; cases hi")
        else:
            reads.append(f"""  · intro i hi
    obtain rfl : i = 0 := by simpa [rows] using hi
    exact Platform.Linked.readElement (d := args) mapping {fn.pc} {data+off} {size} {value}
      rfl (by decide +kernel) (by decide +kernel)""")
    row = "(" + ", ".join(map(str, values)) + ")"
    test = ""
    if n:
        test = f"""
theorem selected : (rows[0].f{tag} == selector) = {str(kind == "match").lower()} :=
  by decide +kernel
"""
    return f"""namespace {kind}Case
abbrev rows : List Record := [{row if n else ''}]
abbrev selector := {key}#32
abbrev args : SynCore.Input :=
  ⟨page, {regs}.setIfInBounds 30 stopPC, 0x2000, false, 2#2⟩
abbrev start := @Platform.Linked.state args mapping {fn.pc}#64
{test}
theorem entered : At machine (site image 0) start :=
  Platform.Linked.initialAt (d := args) (i := {fn.pc}) rfl checked (by decide +kernel)

theorem granted : Input start rows selector := by
  refine ⟨rfl, by change {data} + {a.stride} * {n} ≤ 2^55; decide, rfl, rfl{', ?_' * len(reads)}⟩
{chr(10).join(reads)}

def Result {{model : List Record → BitVec 32 → BitVec 64}} (_ : Spec image abi model) : Prop :=
  ∃ dst, Run machine (steps rows selector) start dst ∧
    Recorded accessPlan machine (dataScope start rows) (steps rows selector) start dst ∧
    dst.regs._PC = machine.ret ∧ Done start (model rows selector) dst

theorem concrete_run {{model : List Record → BitVec 32 → BitVec 64}} (h : Spec image abi model) :
    Result h :=
  h.2 accessPlan machine start rows selector loadedHere (Platform.Linked.safe checked)
    (Platform.Linked.det checked) entered granted stopLow rfl

theorem witnessed : Result {cert} := concrete_run {cert}
end {kind}Case
"""


def emit(fn, a, tag, namespace, layout, author_namespace):
    sites, chunks = _image({fn.name: fn})
    occupied = {pc // 4096 for pc in sites}
    data = 4096
    while data // 4096 in occupied:
        data += 4096
    require(data + 4096 <= VA_LIMIT and a.stride <= 4096, "expected a small record in one page")
    stop = _free_word(sites, data + 4096)
    values, payload = {}, []
    for i, ((off, size), (_, ty)) in enumerate(zip(a.fields, a.labels, strict=True)):
        value = i + 2
        if ty.startswith("I"):
            value |= 1 << (size * 8 - 1)
        value %= 1 << (size * 8)
        values[off] = value
        payload.extend(f"if i = {data + off + j} then {b} else"
                       for j, b in enumerate(value.to_bytes(size, "little")) if b)
    require((tag, 4) in a.fields, "expected 32-bit selection field")
    key = values[tag]
    cert = "_root_." + (author_namespace + "." if author_namespace else "")
    cert += f"{layout}.{fn.name}.certified"
    cases = "\n".join(_case(fn, a, data, cert, kind, list(values.values()), k, tag)
                      for kind, k in (("empty", key), ("match", key), ("miss", key ^ 1)))
    page = _payload(sites, chunks + "\n  " + "\n  ".join(payload), 0)
    return f"""namespace {namespace}.Concrete
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

{page}def mapping := Platform.Linked.mapping sites {data}
abbrev stopPC := {stop}#64
abbrev machine := Platform.Linked.imageEnv page sites stopPC
theorem checked : Platform.Linked.valid mapping page sites stopPC = true := by decide +kernel
theorem stopLow : machine.ret.toNat < 2^55 := by decide +kernel

namespace {fn.name}
open _root_.{namespace}.{layout}.{fn.name}
theorem loadedHere : Loaded image accessPlan machine :=
  loaded (Platform.Linked.links (bytes := page) (sites := sites)
    (pc := site image) (words := listing.words) (count := listing.count) (ret := stopPC)
    (by decide +kernel))

{cases}
end {fn.name}
end {namespace}.Concrete
"""
