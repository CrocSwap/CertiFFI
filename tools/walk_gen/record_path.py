# SPDX-License-Identifier: Apache-2.0
"""Carry a read window through tracked snapshot proofs on a single access plan."""
from .program import program
from dataclasses import dataclass
import re

from .function_entry import _camel_name, require
from .record_source import PARAMS, _blocks, lift


@dataclass(frozen=True)
class Path:
    sources: dict[str, str]
    calls: tuple[str, ...]
    # Proof name to (source span, proof of the next span).
    windows: dict[str, tuple[str, str]]
    # Taken and final cursor offsets, with equality from the loop invariant.
    cursors: dict[int, tuple[str, str, str]]


def _calls(source, keys):
    """Preserve the callee's snapshot and postcondition when adding the plan."""
    body = source.split("@[expose] public noncomputable section\n")[-1]
    out = ["section", "open CertiFFI.Card.Entry"]
    found = set()
    for d in re.split(r"(?m)^(?=\S)", body):
        if d.startswith(("namespace ", "open ", "variable ", "set_option ", "end")):
            out.append(d.rstrip())
            continue
        m = re.match(r"def (\w+) \(E : Env\)", d)
        if m and m[1] in keys:
            require(d.count("Contract E ") == 1, "expected one snapshot call contract")
            head = f"def Recorded{m[1]} (plan : AccessPlan) (E : Env) (P : BitVec 64 → Prop)"
            out.append(head + d[m.end():].rstrip().replace("Contract E ", "RecordedContract plan E P "))
            found.add(m[1])
    require(found == set(keys), "missing snapshot call declaration")
    return "\n".join(out) + "\n"


def emit_path(plan, path):
    name = _camel_name(plan.spec.symbol)
    sources = iter(path.sources.values())
    imports = [program().kernel + "." + m for m in path.sources]
    imports += [program().kernel + ".Gen." + name + "RecordedRegion",
                program().card + ".Standalone." + name + "Scope", "CertiFFI.Card.Entry.RecordedJoin"]
    text = "/- SPDX-License-Identifier: Apache-2.0 -/\nmodule\n"
    text += "".join(f"public import {m}\n" for m in imports)
    text += "\n@[expose] public noncomputable section\n"
    text += _calls(next(sources), path.calls)
    seen, used = set(), set()

    def emit(key, decl):
        sig, sep, body = decl.partition(" := by\n")
        require(sep and key in path.windows and key not in seen, "unbound path theorem")
        anchors = set(re.findall(r"\b(?:atSnap|holds) ([\w.₀]+) ", sig))
        require(len(anchors) == 1, "expected one snapshot anchor")
        span, forward = path.windows[key]
        params = f"{PARAMS} (ctx : Scope plan E P {anchors.pop()} base)\n    (window : SpanAt P {span})"
        sig, n = re.subn(r"\((?:im|good) : ", lambda m: params + " " + m[0], sig, count=1)
        require(n == 1, "missing proof context")
        for fn in path.calls:
            sig = re.sub(rf"\b{fn} E(?=[ )])", f"Recorded{fn} plan E P", sig)
        for fn in sorted(seen):
            body = re.sub(rf"(?<=[ (])((?:[A-Z]\w*\.)*){fn}(?= )", rf"\g<1>recorded_{fn} (ctx := ctx) (window := {forward})", body)
        indices = {}
        for i, (taken, last, _) in path.cursors.items():
            if f"(block{i}_taken E " in body:
                require(body.count(f"(block{i}_taken E ") == body.count(f"(block{i}_fall E ") == 1
                        and body.index(f"(block{i}_taken E ") < body.index(f"(block{i}_fall E "),
                        "expected cursor loop followed by its exit")
                indices[i] = [taken, last]
                used.add(i)

        def edge(i):
            if i not in indices:
                return ""
            off = indices[i].pop()  # _blocks rewrites right to left
            return (f" (window.subspan {off} (m := 1) (d := 1) (by omega) "
                    f"{path.cursors[i][2]} (by decide) (Nat.one_dvd _))")

        seen.add(key)
        return sig + sep + _blocks(body, "ctx", edge)

    for source in sources:
        text += lift(name, source, emit)
    require(seen == path.windows.keys() and used == path.cursors.keys(), "unused path binding")
    return {"Accept": text + "end\n"}
