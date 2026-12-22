# SPDX-License-Identifier: Apache-2.0
"""Lift tracked control-flow proofs over a common recorded scope."""
from .program import program
from dataclasses import dataclass
import re

from .function_entry import _camel_name, require
from .record_assembly import Assembly, emit_assembly
from .record_source import PARAMS, _blocks, lift


@dataclass(frozen=True)
class BodyBinding:
    symbol: str
    projection: str
    worker: str
    entry: str


@dataclass(frozen=True)
class BodyBindings:
    sources: dict[str, str]
    bodies: tuple[BodyBinding, ...]
    pair: str


@dataclass(frozen=True)
class Flow:
    sources: dict[str, str]
    # Equality from the current block SP to the enclosing frame base.
    sp: str
    frame_base: str
    # Pairs of generated module suffix and snapshot call type.
    calls: tuple[tuple[str, str], ...] = ()
    assembly: Assembly | None = None
    sites: dict[str, str] | None = None
    entry: tuple[str, tuple[str, ...]] | None = None
    bodies: BodyBindings | None = None


def emit_flow(plan, flow, *, emitters=None, plans=None, edges=None, children=None):
    """Preserve source induction, result branches, and the single real RET.

    Process declarations in dependency order. Only proofs using a frame read
    directly or through a prior proof receive the enclosing frame span.
    """
    require(plan.spec.frame > 0 and len(plan.returns) == 1, "expected one framed return")
    ret, = plan.returns
    frames = plan.frame_reads(flow.sp, flow.sp)
    name = _camel_name(plan.spec.symbol)
    require(flow.sources and all(re.fullmatch(r"[A-Za-z]\w*(?:\.[A-Za-z]\w*)*", m)
                                 for m in flow.sources), "bad flow module")
    imports = [program().kernel + "." + m for m in flow.sources]
    imports += [f"{program().card}.Standalone.{name}Scope", "CertiFFI.Card.Entry.RecordedJoin"]
    require(all(re.fullmatch(r"[A-Za-z]\w*", key) for pair in flow.calls for key in pair),
            "bad flow call binding")
    imports += list(dict.fromkeys(f"{program().card}.Standalone.{name}{module}" for module, _ in flow.calls))
    text = "/- SPDX-License-Identifier: Apache-2.0 -/\nmodule\n"
    text += "".join(f"public import {m}\n" for m in imports)
    text += "\n@[expose] public noncomputable section\n"
    proofs, used, calls = {}, set(), set()

    def emit(key, decl):
        require(key not in proofs, "duplicate flow declaration")
        sig, sep, body = decl.partition(" := by\n")
        require(sep and "(im : Image E base)" in sig, "expected a proof over the caller image")
        anchors = set(re.findall(r"\b(?:atSnap|holds) ([\w.₀]+) ", sig))
        require(len(anchors) == 1, "expected a single snapshot anchor")
        for _, fn in flow.calls:
            sig, count = re.subn(rf"\b{fn} E ", f"Recorded{fn} plan E P ", sig)
            if count:
                calls.add(fn)
                body = re.sub(rf"\bunfold {fn} at ", f"unfold Recorded{fn} at ", body)
        needs_frame = False

        def edge(k):
            nonlocal needs_frame
            if k not in frames:
                return ""
            used.add(k)
            needs_frame = True
            return f" (by rw [{frames[k]}]; exact frame)"

        def call(m):
            nonlocal needs_frame
            prefix, fn, base = m.groups()
            if fn not in proofs:
                return m[0]
            needs_frame |= proofs[fn]
            return f"{prefix}recorded_{fn}{base or ''} ctx" + (" frame" if proofs[fn] else "")

        body = _blocks(body, "ctx", edge)
        body = re.sub(r"\b((?:\w+\.)*)(\w+)( base)?(?= im\b)", call, body)
        body = body.replace("(returnThroughLR im.good im.det ",
                            f"(RecordedContract.returnThroughLR im.good im.det (ctx.rows {ret} (by decide)) ")
        proofs[key] = needs_frame
        params = f"{PARAMS} (ctx : Scope plan E P {anchors.pop()} base)"
        if needs_frame:
            params += f"\n    (frame : SpanAt P {flow.frame_base} {plan.spec.frame} 16)"
        sig = sig.replace("(im : Image E base)", params + " (im : Image E base)", 1)
        return sig + sep + body

    for src in flow.sources.values():
        text += lift(name, src, emit)
    require(calls == {fn for _, fn in flow.calls}, "unused flow call binding")
    require(used == frames.keys(), "unused frame binding")
    require(text.count("RecordedContract.returnThroughLR ") == 1, "expected one placed RET")
    require(not re.search(r"\bContract\b|(?<!\.)\breturnThroughLR\b", text), "unlifted flow")
    sources = {"Flow": text + "end\n"}
    if flow.assembly:
        sources["Assembly"] = emit_assembly(plan, flow.assembly, flow.frame_base)
    if flow.sites is not None:
        from .record_sites import emit_sites
        require(flow.assembly and children and flow.bodies, "missing site assembly")
        symbols = {b.symbol for b in flow.bodies.bodies}
        bodies = [s.pc for s in plan.bindings.sites if s.child in symbols]
        body_sites = plan.bindings.select(bodies, children.calls)
        sources["Sites"] = emit_sites(plan, flow.sites, plans, body_sites)
    require(not flow.bodies or flow.entry, "missing body entry")
    if flow.entry:
        require(flow.sites and children and edges, "missing entry site dependencies")
        # A local frame includes nested input spans only with the incoming graph.
        if children.calls and all(child.pointers for child in children.calls.values()):
            parent, roles = flow.entry
            sources["EntryGrant"] = emitters.emit_entry_grant(plan, children, roles)
            sources["EntryReturn"] = emitters.emit_entry_return(plan, parent, children, edges)
            if flow.bodies:
                sources["BodyBinding"] = emitters.emit_body_binding(plan, flow.bodies, children, body_sites)
    return sources
