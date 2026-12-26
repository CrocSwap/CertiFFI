# SPDX-License-Identifier: Apache-2.0
"""Generate kernel-checked concrete uses of linked AAPCS64 certificates.

The separate witness module imports PlatformEntry and the public author
module. Only the certificate supplies the model and machine proof.
"""
from __future__ import annotations

from typing import TYPE_CHECKING

from ..encodings import require
from . import local_dispatch, stack_witness
from .linked import Function, _ident

if TYPE_CHECKING:
    from .typed_spec import Interface


VA_LIMIT = 1 << 48  # Translation regime of the concrete platform.


def _free_word(sites, start):
    """First aligned 8-byte hole, without iterating through address gaps."""
    pos = start
    for pc in sites:
        if pos + 8 <= pc:
            break
        if pc >= pos:
            pos += 8
    require(pos + 8 <= VA_LIMIT, "no free aligned witness word in the 48-bit address space")
    return pos


def _locations(sites):
    """Choose pages outside text for the output, source and return address."""
    busy = {pc // 4096 for pc in sites}
    pages = []
    i = 1
    while len(pages) < 3:
        require(i * 4096 < VA_LIMIT, "no free page in the 48-bit witness address space")
        if i not in busy:
            pages.append(i * 4096)
        i += 1
    return tuple(pages)


def _image(functions):
    sites = []
    chunks = []
    end = 0
    for fn in sorted(functions.values(), key=lambda f: f.pc):
        _ident(fn.name)
        require(fn.words and len(fn.words) == len(fn.rows) == len(fn.widths),
                f"{fn.name}: empty or inconsistent listing")
        require(type(fn.pc) is int and fn.pc >= end and fn.pc % 4 == 0,
                f"{fn.name}: unaligned, overlapping or negative address")
        end = fn.pc + 4 * len(fn.words)
        require(end <= VA_LIMIT,
                f"{fn.name}: text [{fn.pc:#x}, {end:#x}) exceeds the 48-bit witness address space")
        require(all(type(w) is int and 0 <= w < 2**32 for w in fn.words),
                f"{fn.name}: invalid instruction word")
        sites.extend(range(fn.pc, end, 4))
        words = ", ".join(f"{w:#010x}" for w in fn.words)
        chunks.append(f"  if {fn.pc} ≤ i ∧ i < {end} then part [{words}] (i - {fn.pc}) else")
    return sites, "\n".join(chunks)


def _payload(sites, chunks, data):
    tail = f"if i = {data} then 7 else 0" if data else "0"
    return f"""def part (ws : List (BitVec 32)) (j : Nat) : BitVec 8 :=
  (ws[j/4]?.getD 0).extractLsb' (8 * (j%4)) 8

def page (i : Nat) : BitVec 8 :=
{chunks}
  {tail}

def sites : List Nat := {sites}

"""


def _shared(sites, chunks, data, stop):
    separate = ""
    if data:
        separate = f"""
theorem separated : ∀ pc ∈ sites, pc + 4 ≤ {data} ∨ {data} + 8 ≤ pc := by
  have ok : (sites.all fun i => decide (i + 4 ≤ {data} ∨ {data} + 8 ≤ i)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
"""
    return f"""{_payload(sites, chunks, data)}def mapping := Platform.Linked.mapping sites {data}
abbrev stopPC := {stop:#x}#64
abbrev machine := Platform.Linked.imageEnv page sites stopPC

theorem checked : Platform.Linked.valid mapping page sites stopPC = true := by decide +kernel

theorem stopLow : machine.ret.toNat < 2^55 := by decide +kernel
{separate}"""


def _examples(abi, first=128):
    # Distinct low values in declaration order. Set a high bit on narrow inputs.
    for i, (reg, bits) in enumerate(zip(abi.inputs, abi.input_bits, strict=True)):
        value = first + i
        yield reg, value if bits == 64 else (1 << 63) + value, value


def _inputs(pc, abi, data, stack=None, reaches=(), *, first=128):
    array = abi.length is not None
    regs = "(Vector.replicate 31 0)"
    assignments = [(abi.input, data, None)] if array else _examples(abi, first)
    for reg, raw, _ in assignments:
        regs = f"({regs}.setIfInBounds {reg} {raw})"
    if array:
        for i, r in enumerate(abi.parameters):
            regs = f"({regs}.setIfInBounds {r} {7+i})"
        bound = f"({data} + {abi.width} * n)" if abi.end else "n"
        regs = f"({regs}.setIfInBounds {abi.length} (BitVec.ofNat 64 {bound}))"
    if stack is None:
        return _entry(pc, regs, array, reaches=reaches)
    text = ((stack.env(abi.frame) + "\n" if first == 128 else "")
            + _entry(pc, regs, array, sp=stack.sp, reaches=reaches))
    return text + ("\n" + stack.grant(pc, abi.frame, array) if abi.frame else "")


def _loaded(reaches):
    """The code of the function, and with calls that of every function it reaches."""
    def links(prefix):
        return f"""(Platform.Linked.links (bytes := page) (sites := sites)
    (pc := {prefix}site image) (words := {prefix}listing.words) (count := {prefix}listing.count) (ret := stopPC)
    (by decide +kernel))"""
    if not reaches:
        return f"theorem loadedHere : Loaded image accessPlan machine :=\n  loaded {links('')}"
    return ("theorem loadedHere : Linked image jointPlan machine :=\n  linked "
            + "\n    ".join(links(p) for p in ("", *(name + "." for name in reaches))))


def _entry(pc, regs, array, *, sp=0x2000, reaches=()):
    binder, arg = (" (n : Nat)", " n") if array else ("", "")
    return f"""abbrev args{binder} : SynCore.Input :=
  ⟨page, {regs}.setIfInBounds 30 stopPC, {sp:#x}, false, 2#2⟩

abbrev start{binder} := @Platform.Linked.state (args{arg}) mapping {pc}#64

{_loaded(reaches)}

theorem entered{binder} : At machine (site image 0) (start{arg}) :=
  Platform.Linked.initialAt (d := args{arg}) (i := {pc}) rfl checked (by decide +kernel)
"""


def _array(pc, data, width):
    read = (f"readWord (d := args 1) mapping {pc} {data}" if width == 8 else
            f"readElement (d := args 1) mapping {pc} {data} {width}")
    return f"""theorem emptyInput : Input (start 0) [] :=
  ⟨rfl, by change {data} + {width} * 0 ≤ 2^55; decide, rfl, fun i hi => by cases hi⟩

theorem oneInput : Input (start 1) [7] := by
  refine ⟨rfl, by change {data} + {width} * 1 ≤ 2^55; decide, rfl, ?_⟩
  intro i hi
  obtain rfl : i = 0 := by simpa using hi
  exact Platform.Linked.{read} 7 rfl
    (by decide +kernel) (by decide +kernel)
"""


def _apart(stack, abi, data):
    """The array of the examples lies outside the lent stack bytes."""
    low = stack.sp - abi.frame
    return "\n".join(f"""theorem {kind}Apart : Versions.Apart (bottom (start {n})) abi.frame (start {n}).regs.gpr[{abi.input}]
    ({abi.width} * {xs}.length) := by
  change Versions.Apart {low}#64 {abi.frame} {data}#64 {abi.width * n}
  unfold Versions.Apart
  decide
""" for kind, n, xs in (("empty", 0, f"([] : List (BitVec {8 * abi.width}))"),
                        ("one", 1, f"([7] : List (BitVec {8 * abi.width}))")))


def _code(namespace, layout, fn):
    """`Claim.Code` of one function, as accept.lean makes it: its address and its listing and widths in Gen.Paths."""
    where = f"_root_.{namespace}.{layout}.{fn.name}"
    return f"⟨{fn.pc}#64, {where}.listing, {where}.width⟩"


def _satisfiable(kind, abi, codes, plan, safe):
    """For a caller: one start state meets every premise of its claim, so that the claim is not empty.

    `codes` are the codes of the function and of those it reaches (`_code`), in the order of `call_graph.reaches`.
    accept.lean builds the same statement again from the request, and the kernel compares the two. The proof is made
    of the pieces that `concrete_run` gives to `Spec`, which are stated in the terms of Gen.Image; the kernel and the
    elaborator unfold those to the terms of the claim. An array caller has it in its example of one element.
    """
    own, *others = codes
    if not others:
        return ""
    reached = "[" + ", ".join(others) + "]"
    if kind == "one" and abi.calls:
        return f"""theorem satisfiable : Claim.ArrayCalls.Satisfiable {abi.width} {own}
    {reached} {abi.input} {str(abi.end).lower()} {abi.length} {abi.frame} :=
  ⟨{plan}, machine, start 1, [7], loadedHere, {safe}, Platform.Linked.det checked, entered 1, stopLow, rfl,
    ⟨oneInput.1, oneInput.2, oneInput.3, oneInput.4⟩, by decide, stackByteGrant 1, stackEntry 1, oneApart⟩

"""
    if kind != "scalar" or abi.length is not None:
        return ""
    if not abi.frame:
        return f"""theorem satisfiable : Claim.Scalar.Satisfiable {own}
    {reached} :=
  ⟨{plan}, machine, start, loadedHere, {safe}, Platform.Linked.det checked, entered, stopLow, rfl⟩

"""
    return f"""theorem satisfiable : Claim.Calls.Satisfiable {own}
    {reached} {abi.frame} :=
  ⟨{plan}, machine, start, loadedHere, {safe}, Platform.Linked.det checked, entered, stopLow, rfl,
    stackByteGrant, stackEntry⟩

"""


def _run(cert, kind, abi, branched=False, stack=None, plan="accessPlan", *, pc=None, codes=()):
    """A framed scalar takes the stack grant and SP bounds right after entry,
    and records its accesses in the frame."""
    inputs = ""
    array = kind not in ("scalar", "odd")
    if not array:
        first = 128
        if kind == "odd":
            # Its own entry state, with the low bit of the first argument set.
            first = 129
            inputs = _inputs(pc, abi, 0, stack, first=first) + "\n"
        domain, cost = abi.scalar_type, "(steps start)" if branched else "steps"
        arg = " ".join(str(value) for _, _, value in _examples(abi, first))
        state, entry, grant, xs = "start", "entered", "", ""
        scope = "(fun _ => False)"
    else:
        n, arg = (0, "[]") if kind == "empty" else (1, "[7]")
        domain, cost = abi.array_type, f"(costFor {arg})"
        state, entry = f"(start {n})", f"(entered {n})"
        grant, xs = f"{kind}Input ", f" {arg}"
        scope = f"(dataScope {state} {arg})"
        if abi.calls:
            cost, scope = f"(steps {state} {arg})", f"(callScope {state} {arg})"
            grant += f"(stackByteGrant {n}) (stackEntry {n}) {kind}Apart "
        arg += "".join(f" {7+i}" for i, _ in enumerate(abi.parameters))
    safe = "(Platform.Linked.safe checked)" if stack is None else "machineSafe"
    if stack is not None and abi.frame and not array:
        scope = "(stackScope start)"
        entry += " stackByteGrant stackEntry"
    satisfiable = _satisfiable(kind, abi, codes, plan, safe) if codes else ""
    return f"""namespace {kind}Case

{inputs}{satisfiable}def Result {{model : {domain}}} (_ : Spec image abi model) : Prop :=
  ∃ dst, Run machine {cost} {state} dst ∧
    Recorded {plan} machine {scope} {cost} {state} dst ∧
    dst.regs._PC = machine.ret ∧ Done {state} (model {arg}) dst

theorem concrete_run {{model : {domain}}} (h : Spec image abi model) :
    Result h :=
  h.2 {plan} machine {state}{xs} loadedHere {safe}
    (Platform.Linked.det checked) {entry} {grant}stopLow rfl

theorem witnessed : Result {cert} := concrete_run {cert}

end {kind}Case
"""


def _reached(fn, functions):
    """All functions below this one, callees first."""
    found = []
    for call in fn.calls:
        for name in (*_reached(functions[call.callee], functions), call.callee):
            if name not in found:
                found.append(name)
    return tuple(found)


def _function(fn, abi, namespace, layout, data, author_namespace, functions, stack=None, run=None):
    name = f"{layout}.{fn.name}"
    prefix = author_namespace + "." if author_namespace else ""
    cert = f"_root_.{prefix}{name}.certified"
    from .value_loop import ValueInterface
    if isinstance(abi, ValueInterface):
        return _value_function(fn, abi, namespace, name, cert, data)
    reaches = _reached(fn, functions)
    pieces = [f"namespace {fn.name}\nopen _root_.{namespace}.{name}\n",
              _inputs(fn.pc, abi, data, stack, [f"_root_.{namespace}.{layout}.{n}" for n in reaches])]
    if abi.length is not None:
        pieces.append(_array(fn.pc, data, abi.width))
    if abi.calls:
        pieces.append(_apart(stack, abi, data))
    local = abi.length is None and local_dispatch.selects(fn.rows, abi)
    kinds = ("scalar",) if run else local_dispatch.witness_kinds(fn.rows, abi) if abi.length is None else ("empty", "one")
    branched = abi.length is None and (local or any(
        r.flow != "next" and r.tag != "bl" for f in (fn, *(functions[n] for n in reaches)) for r in f.rows[:-1]))
    plan = "jointPlan" if reaches else "accessPlan"
    codes = [_code(namespace, layout, f) for f in (fn, *(functions[n] for n in reaches))]
    pieces.extend(run(cert, kind, abi, branched, stack, plan, pc=fn.pc) if run else
                  _run(cert, kind, abi, branched, stack, plan, pc=fn.pc, codes=codes) for kind in kinds)
    pieces.append(f"end {fn.name}\n")
    return "\n".join(pieces)


def emit_witnesses(functions: dict[str, Function], interfaces: dict[str, Interface],
                   namespace: str, layout: str, *, author_namespace: str = "", run=None) -> str:
    """Emit a shared sparse image with an entry at each linked symbol. `run` writes the example of a proof by hand."""
    for component in namespace.split("."):
        _ident(component)
    if author_namespace:
        for component in author_namespace.split("."):
            _ident(component)
    _ident(layout)
    require(functions and functions.keys() == interfaces.keys() and
            all(k == fn.name for k, fn in functions.items()), "inconsistent witness symbols")
    sites, chunks = _image(functions)
    array = any(abi.length is not None for abi in interfaces.values())
    data = _free_word(sites, 256) if array else 0
    stop = _free_word(sites, max(0x3000, data + 8))
    # Value contracts are frameless. One stack serves the deepest frame.
    for name, abi in interfaces.items():
        require(abi.length is None or not getattr(abi, "frame", 0) or abi.calls,
                f"{name}: no array contract yet separates the array from a stack frame")
    size = max(getattr(abi, "frame", 0) for abi in interfaces.values())
    stack = stack_witness.place(sites, data, stop, size) if size else None
    common = (_shared(sites, chunks, data, stop) if stack is None else
              _payload(sites, chunks, data) + stack.shared())
    proofs = "\n".join(_function(fn, interfaces[k], namespace, layout, data, author_namespace, functions, stack, run)
                       for k, fn in functions.items())
    return f"""namespace {namespace}.Concrete
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

{common}
{proofs}
end {namespace}.Concrete
"""

def _value_function(fn, abi, namespace, name, cert, data):
    """Apply the public certificate to concrete initial states. The exact
    length is existential and shared by the execution and its access record.
    """
    array = abi.length is not None
    types = [f"List (BitVec {bits})" if n is not None else f"BitVec {bits}"
             for _, bits, _, n in abi.arguments]
    domain = " → ".join([*types, "BitVec 64"])
    parts = [f"namespace {fn.name}\nopen _root_.{namespace}.{name}"]
    for kind in abi.cases:
        regs = "(Vector.replicate 31 0)"
        values, grants = [], []
        count = int(kind != "empty")
        for i, (_, bits, reg, length) in enumerate(abi.arguments):
            if length is not None:
                width = bits // 8
                regs = f"({regs}.setIfInBounds {length} (BitVec.ofNat 64 n))"
                raw = data
                values.append("[7]" if count else "[]")
                grants.append("oneInput" if count else "emptyInput")
            else:
                value = (6 + i + int(kind == "above")) if array else (0 if kind == "zero" else 128 + i)
                raw = value if bits == 64 else value + (1 << 63)
                values.append(str(value))
                grants.append("rfl")
            regs = f"({regs}.setIfInBounds {reg} {raw})"
        state = f"(start {count})" if array else "start"
        entry = f"(entered {count})" if array else "entered"
        scope = f"(dataScope {state} {values[0]})" if array else "(fun _ => False)"
        args = " ".join(values)
        parts.extend([f"namespace {kind}Case", _entry(fn.pc, regs, array)])
        if array:
            parts.append(_array(fn.pc, data, width))
        parts.append(f"""def Result {{model : {domain}}} (_ : Spec image abi model) : Prop :=
  ∃ n dst, Run machine n {state} dst ∧ Recorded accessPlan machine {scope} n {state} dst ∧
    dst.regs._PC = machine.ret ∧ Done {state} (model {args}).toNat dst

theorem concrete_run {{model : {domain}}} (h : Spec image abi model) : Result h :=
  h.2 accessPlan machine {state} {args} loadedHere (Platform.Linked.safe checked)
    (Platform.Linked.det checked) {entry} {' '.join(grants)} stopLow rfl

theorem witnessed : Result {cert} := concrete_run {cert}
end {kind}Case""")
    parts.append(f"end {fn.name}")
    return "\n".join(parts)
