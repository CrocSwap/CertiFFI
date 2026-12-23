# SPDX-License-Identifier: Apache-2.0
"""Generate kernel-checked concrete uses of linked AAPCS64 certificates.

The separate witness module imports PlatformEntry and the public author
module. Only the certificate supplies the model and machine proof.
"""
from __future__ import annotations

from typing import TYPE_CHECKING

from ..encodings import require
from .linked import Function, _ident

if TYPE_CHECKING:
    from .typed_spec import Interface


def _page(functions):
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
        require(end <= 4096, f"{fn.name}: text outside first page")
        require(all(type(w) is int and 0 <= w < 2**32 for w in fn.words),
                f"{fn.name}: invalid instruction word")
        sites.extend(range(fn.pc, end, 4))
        words = ", ".join(f"{w:#010x}" for w in fn.words)
        chunks.append(f"  if {fn.pc} ≤ i ∧ i < {end} then part [{words}] (i - {fn.pc}) else")
    data = max(256, (end + 7) // 8 * 8)
    return sites, "\n".join(chunks), data


def _shared(sites, chunks, data, array):
    tail = f"if i = {data} then 7 else 0" if array else "0"
    separate = ""
    if array:
        require(data + 8 <= 4096, "no aligned word after text on first page")
        separate = f"""
theorem separated : ∀ pc ∈ sites, pc + 4 ≤ {data} := by
  have ok : (sites.all fun i => decide (i + 4 ≤ {data})) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
"""
    return f"""def part (ws : List (BitVec 32)) (j : Nat) : BitVec 8 :=
  (ws[j/4]?.getD 0).extractLsb' (8 * (j%4)) 8

def page (i : Nat) : BitVec 8 :=
{chunks}
  {tail}

def sites : List Nat := {sites}

abbrev machine := Platform.Linked.imageEnv page sites 0x3000#64

theorem checked : Platform.Linked.valid page sites 0x3000#64 = true := by decide +kernel

theorem stopLow : machine.ret.toNat < 2^55 := by decide +kernel
{separate}"""


def _inputs(pc, abi, data):
    array = abi.length is not None
    value = data if array else 128
    regs = f"((Vector.replicate 31 0).setIfInBounds {abi.input} {value})"
    if array:
        bound = f"({data} + {abi.width} * n)" if abi.end else "n"
        regs = f"({regs}.setIfInBounds {abi.length} (BitVec.ofNat 64 {bound}))"
    binder, arg = (" (n : Nat)", " n") if array else ("", "")
    return f"""abbrev args{binder} : SynCore.Input :=
  ⟨page, {regs}.setIfInBounds 30 0x3000, 0x2000, false⟩

abbrev start{binder} := @SynCore.Placed.state (args{arg}) {pc}#64

theorem loadedHere : Loaded image accessPlan machine :=
  loaded (Platform.Linked.links (bytes := page) (sites := sites)
    (pc := site image) (words := listing.words) (count := listing.count) (ret := 0x3000)
    (by decide +kernel))

theorem entered{binder} : At machine (site image 0) (start{arg}) :=
  Platform.Linked.initialAt (d := args{arg}) (i := {pc}) rfl checked (by decide +kernel)
"""


def _array(pc, data, width):
    read = (f"readWord (d := args 1) {pc} {data}" if width == 8 else
            f"readElement (d := args 1) {pc} {data} {width}")
    return f"""theorem emptyInput : Input (start 0) [] :=
  ⟨rfl, by change {data} + {width} * 0 ≤ 2^55; decide, rfl, fun i hi => by cases hi⟩

theorem oneInput : Input (start 1) [7] := by
  refine ⟨rfl, by change {data} + {width} * 1 ≤ 2^55; decide, rfl, ?_⟩
  intro i hi
  obtain rfl : i = 0 := by simpa using hi
  exact Platform.Linked.{read} 7 rfl
    (by decide +kernel) (by decide +kernel)
"""


def _run(cert, kind, width):
    if kind == "scalar":
        domain, arg, cost = "BitVec 64", "128", "steps"
        state, entry, grant, xs = "start", "entered", "", ""
        scope = "(fun _ => False)"
    else:
        n, arg = (0, "[]") if kind == "empty" else (1, "[7]")
        domain, cost = f"List (BitVec {8 * width})", f"(costFor {arg})"
        state, entry = f"(start {n})", f"(entered {n})"
        grant, xs = f"{kind}Input ", f" {arg}"
        scope = f"(dataScope {state} {arg})"
    return f"""namespace {kind}Case

def Result {{model : {domain} → BitVec 64}} (_ : Spec image abi model) : Prop :=
  ∃ dst, Run machine {cost} {state} dst ∧
    Recorded accessPlan machine {scope} {cost} {state} dst ∧
    dst.regs._PC = machine.ret ∧ Done {state} (model {arg}) dst

theorem concrete_run {{model : {domain} → BitVec 64}} (h : Spec image abi model) :
    Result h :=
  h.2 accessPlan machine {state}{xs} loadedHere (Platform.Linked.safe checked)
    (Platform.Linked.det checked) {entry} {grant}stopLow rfl

theorem witnessed : Result {cert} := concrete_run {cert}

end {kind}Case
"""


def _function(fn, abi, namespace, layout, data):
    name = f"{layout}.{fn.name}"
    cert = f"_root_.{name}.certified"
    pieces = [f"namespace {fn.name}\nopen _root_.{namespace}.{name}\n",
              _inputs(fn.pc, abi, data)]
    if abi.length is not None:
        pieces.append(_array(fn.pc, data, abi.width))
    kinds = ("scalar",) if abi.length is None else ("empty", "one")
    pieces.extend(_run(cert, kind, abi.width) for kind in kinds)
    pieces.append(f"end {fn.name}\n")
    return "\n".join(pieces)


def emit_witnesses(functions: dict[str, Function], interfaces: dict[str, Interface],
                   namespace: str, layout: str) -> str:
    """Emit a module body, with one shared page and entry at each symbol."""
    for component in namespace.split("."):
        _ident(component)
    _ident(layout)
    require(functions and functions.keys() == interfaces.keys() and
            all(k == fn.name for k, fn in functions.items()), "inconsistent witness symbols")
    sites, chunks, data = _page(functions)
    array = any(abi.length is not None for abi in interfaces.values())
    common = _shared(sites, chunks, data, array)
    proofs = "\n".join(_function(fn, interfaces[k], namespace, layout, data)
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
