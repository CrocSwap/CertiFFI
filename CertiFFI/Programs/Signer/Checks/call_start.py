# SPDX-License-Identifier: Apache-2.0
"""Bind the ordinary generated standalone interfaces to the ECDSA trial."""
from types import SimpleNamespace

from generate import PROGRAM, require
from walk_gen.ct0 import _camel_name
from walk_gen.encodings import decode
from walk_gen.kernel_encodings import ALL_ENCODINGS
from walk_gen.function_entry import active, key
from walk_gen.function_schedule import schedules


def plans(functions, specs, census):
    """Recover the same transitive stack reservations as the standalone entries."""
    starts, rows = {}, {}
    for f, spec in zip(functions, specs, strict=True):
        name = spec.symbol
        starts[name] = f["va"]
        rows[name] = tuple(decode(name, j, w, encodings=ALL_ENCODINGS, allow_dit_sys=True)
                           for j, w in enumerate(f["words"]))
    edges = {(specs[c].symbol, j): specs[t].symbol for (c, j), t in census["edges"].items()}
    kernel = SimpleNamespace(rows=rows, edges=edges, frames={s.symbol: s.frame for s in specs})
    return schedules(kernel, starts, specs)


def projections(spec, depth):
    """Arguments are entry registers. SP denotes the top of its reservation."""
    out = {0: dict(base="z.stack", size=depth, align=16, span="h.frame", apart=None,
                   write="h.budget", reg="h.sp")}
    for b in active(spec):
        require(type(b.size) is int and b.active == "True", "conditional entry buffer")
        k = key(b)
        if b.reg is None:
            require(b.rodata_offset == "layout.gTableOff + 72", "unknown global root")
            root, base, reg = 32, "firstRow", None
        else:
            root, base, reg = b.reg + 1, f"z.p{k}", f"h.reg{k}"
        require(root not in out, "duplicate entry root")
        out[root] = dict(base=base, size=b.size, align=b.align, span=f"h.span{k}",
                         apart=f"h.apart{k}", write=f"h.writeSlice{k}" if b.writable else None,
                         reg=reg)
    return out


def emit_start(caller, spec):
    owner = PROGRAM.kernel + ".CallSafety"
    ns = owner + ".Gen"
    name = _camel_name(spec.symbol)
    params = vals = proofs = ""
    for x in spec.scalars:
        require(x.domain == f"{x.name} < 16" and x.bits == 64, "unsupported scalar domain")
        params += f" (x{x.reg} : BitVec 64) (hx{x.reg} : x{x.reg}.toNat < 16)"
        vals += f" x{x.reg}"
        proofs += f" hx{x.reg}"
    w = f"(Entries.{spec.symbol}{vals}{proofs})"
    s = f"({w}.site.start i)"
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {ns}.Context
public import {owner}.Entries
public import {owner}.Grants

@[expose] public noncomputable section
namespace {ns}
open CertiFFI.Card.Entry.CallSafety.Return
open {PROGRAM.card}.Shared {PROGRAM.card}.Shared.FunctionEntry
open {PROGRAM.card}.Standalone.{name}
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem start{caller}{params} (i : Fin 2) :
    Ready env scope (fixture args.ret{vals}) {s} ∧
    Prefix env 0 (locate {caller} + BitVec.ofNat 64 (4 * 0)) {s}
      (Entries.initialSnap {s}) {s} ∧
    Layout.EntryGrants {w}.site i := by
  obtain ⟨h, p⟩ := {w}.prefix i
  exact ⟨h, p, Layout.entryGrants {w}.site i⟩

end {ns}
end
"""

