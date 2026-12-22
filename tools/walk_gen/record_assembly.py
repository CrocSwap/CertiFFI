# SPDX-License-Identifier: Apache-2.0
"""Compose recorded paths using the caller's existing snapshot proofs."""
from .program import program
from dataclasses import dataclass
import re

from .function_entry import _camel_name, require
from .record_source import PARAMS, lift


@dataclass(frozen=True)
class Assembly:
    sources: dict[str, str]
    select: tuple[str, ...]
    # Group proof names by their additional recorded arguments.
    calls: dict[str, tuple[str, ...]]
    children: str
    implicit: str
    # A wrapper that previously instantiated its sites from unrecorded bodies.
    # Bind its underlying proof directly to the corresponding recorded sites.
    wrapper: tuple[str, str]


def _sites(source):
    found = re.findall(r"^structure Sites \(E : Env\) ([^\n]+ : Prop where(?:\n  [^\n]+)+)", source, re.M)
    require(len(found) == 1, "expected one site record")
    fields, n = re.subn(r"\b(\w+Call) E ", r"Recorded\1 plan E P ", found[0])
    require(n > 0 and n == fields.count(" → "), "expected one call per site")
    return f"structure RecordedSites (plan : AccessPlan) (E : Env) (P : BitVec 64 → Prop) {fields}\n\n"


def emit_assembly(plan, spec, frame_base):
    """Pass the same scope, read window and site witnesses along each edge."""
    name = _camel_name(plan.spec.symbol)
    require(spec.sources and spec.select and len(set(spec.select)) == len(spec.select),
            "missing or duplicate composition proof")
    require(all(re.fullmatch(r"[A-Za-z]\w*(?:\.[A-Za-z]\w*)*", m) for m in spec.sources),
            "invalid assembly module")
    table = {}
    for args, names in spec.calls.items():
        require(args in ("ctx", "ctx frame", "ctx children", "ctx frame children"),
                "unknown recorded arguments")
        for fn in names:
            require(fn not in table and re.fullmatch(r"(?:\w+\.)*\w+", fn), "bad composition edge")
            table[fn] = args
    require(set(spec.select) <= table.keys(), "missing composition interface")
    imports = [program().kernel + "." + module for module in spec.sources]
    imports += [f"{program().card}.Standalone.{name}{s}" for s in ("Flow", "Children")]
    text = "/- SPDX-License-Identifier: Apache-2.0 -/\nmodule\n"
    text += "".join(f"public import {m}\n" for m in imports)
    text += "\n@[expose] public noncomputable section\n"
    sites = _sites("\n".join(spec.sources.values()))
    selected, used = [], set()
    before, after = spec.wrapper
    redirected = 0

    def apply_edge(m):
        fn = m[0]
        ns, dot, key = fn.rpartition(".")
        used.add(fn)
        return f"{ns}{dot}recorded_{key} {table[fn]}"

    def compose(key, decl):
        nonlocal redirected
        if key not in spec.select:
            return ""
        sig, sep, body = decl.partition(" :=\n")
        if not sep:
            sig, sep, body = decl.partition(" := by\n")
        require(sep, "missing composition body")
        anchors = set(re.findall(r"\b(?:atSnap|holds) ([\w.₀]+) ", sig))
        require(len(anchors) == 1, "ambiguous snapshot anchor")
        head = f"theorem recorded_{key} "
        args = f"{head}{PARAMS} {spec.implicit}\n    (ctx : Scope plan E P {anchors.pop()} base)"
        if "frame" in table[key].split():
            args += f" (frame : SpanAt P {frame_base} {plan.spec.frame} 16)"
        if "children" in table[key].split():
            args += f"\n    (children : {spec.children})"
        sig = sig.replace(head, args + "\n    ", 1)
        sig = re.sub(r"\b(?:Sites|Bodies) E ", "RecordedSites plan E P ", sig)
        redirected += body.count(before)
        body = body.replace(before, after)
        pattern = r"(?<![\w.])(?:" + "|".join(map(re.escape, table)) + r")(?= )"
        body = re.sub(pattern, apply_edge, body)
        selected.append(key)
        return (sites if len(selected) == 1 else "") + sig + sep + body

    for source in spec.sources.values():
        text += lift(name, source, compose)
    require(tuple(selected) == spec.select and redirected == 1, "incomplete caller assembly")
    require(used == table.keys() - {selected[-1]}, "unused assembly edge")
    require(not re.search(r"\b(?:Contract|Sites|Bodies) E ", text), "unrecorded composition")
    return text + "end\n"
