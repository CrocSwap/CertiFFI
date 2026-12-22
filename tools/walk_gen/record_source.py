# SPDX-License-Identifier: Apache-2.0
"""Lift tracked snapshot proofs using the recorded block interfaces."""
from .program import program
import re

from .function_entry import require
from .region_link import _end

PARAMS = "{plan : AccessPlan} {P : BitVec 64 → Prop}"
CTX = "(ctx : Scope plan E P s₀ base)"
BYTE = "(src.subspan i.val (m := 1) (d := 1) i.isLt h.cursor.source (by decide) (Nat.one_dvd _))"


def _common(d, name):
    d = re.sub(r"\bContract E ", "RecordedContract plan E P ", d)
    d = re.sub(r"\bContract\.", "RecordedContract.", d)
    d = re.sub(r"\bRecordedContract\.refl E\b", "RecordedContract.refl plan E P", d)
    d = re.sub(r"(?<!\.)\b(establish|fromHolds)\b", r"RecordedContract.\1", d)
    d = re.sub(rf"Gen\.{name}Region\.(loop\d+_dowhile) E base",
               rf"Gen.{name}RecordedRegion.\1 (plan := plan) (scope := P) E base", d)
    return d.replace("pc₁ :=", "mid :=")


def _edges(d):
    d = d.replace("structure Edges ", "structure RecordedEdges (plan : AccessPlan) (P : BitVec 64 → Prop) ")
    d = d.replace("theorem edges ", f"theorem recorded_edges {PARAMS} (src : SpanAt P init.g[r.src.val] n 1) ")
    d = d.replace("Edges E ", "RecordedEdges plan P E ")
    d = d.replace("∀ t d, ok t d →", "∀ t d, ok t d → SpanAt P t.g[r.src.val] 1 1 →")
    return d.replace("t _ ready (flag.trans", f"t _ ready {BYTE} (flag.trans")


def _copy(d):
    match = re.search(r"Access E s₀ (init.g\[\d+\]) init.g\[\d+\] n\) :", d)
    require(match and d.count("intro t x ok flag") == 2, "copy cursor signature")
    d = d.replace(" (good :", f" {PARAMS} {CTX} (good :", 1)
    d = d.replace(" :\n    Edges E ", f"\n    (src : SpanAt P {match[1]} n 1) :\n    RecordedEdges plan P E ")
    d = d.replace("refine edges positive", "refine recorded_edges src positive")
    d = d.replace("intro t x ok flag", "intro t x ok view flag")
    return re.sub(r"refine (block\d+_\w+ E .* flag)$", r"refine Scope.\1 ctx view", d, flags=re.M)


def _blocks(d, scope, extra):
    for m in reversed(list(re.finditer(r"\((block(\d+)(?:_taken|_fall)?) E ", d))):
        end = _end(d, m.start())
        d = (d[:m.start()+1] + "Scope." + d[m.start()+1:end] + " " + scope +
             extra(int(m[2])) + d[end:])
    require(not re.search(r"(?<!\.)\bblock\d+(?:_taken|_fall)?\b", d), "unlifted block")
    return d


def _mask(d):
    m = re.search(r"Copy.Access E s₀ (\(source \w+ init.g\)) init.g\[\d+\] (\d+)\)", d)
    require(m and d.count(":= update ") == 2, "mask cursor signature")
    d = d.replace(" (im :", f" {PARAMS} {CTX} (src : SpanAt P {m[1]} {m[2]} 1) (im :", 1)
    return _blocks(d, "ctx", lambda _: " " + BYTE)


def lift(name, source, compose=None, *, local_simp=False):
    """Select only contract declarations from a trusted tracked module."""
    require(re.fullmatch(r"[A-Za-z]\w*", name), "invalid recorded family")
    _, sep, body = source.partition("@[expose] public noncomputable section\n")
    require(sep and body.rstrip().endswith("\nend"), "module section")
    out = ["section", "open CertiFFI.Card.Entry CertiFFI.Card.Interrupt",
           f"open {program().kernel}.Gen.{name}RecordedBlocks (Scope)"]
    selected = []
    for decl in re.split(r"(?m)^(?=\S)", body):
        d = decl.rstrip()
        if local_simp and d.startswith("attribute [local simp] "):
            out.append(d)
            continue
        if d.startswith(("namespace ", "open ", "variable ", "set_option ", "section", "end")):
            out.append(d)
            continue
        if d.startswith(("structure Edges ", "theorem edges ")):
            out.append(_edges(_common(d, name)))
            selected.append(d.split()[1])
            continue
        m = re.match(r"theorem (\w+) ", d)
        if not m or not re.search(r" :\n +(?:Contract|Edges) E ", d):
            continue
        require(not any(t in d for t in ('"', "--", "/-", '\x60')), "unexpected syntax in proof")
        selected.append(m[1])
        d = _common(d.replace("theorem ", "theorem recorded_", 1), name)
        if "Edges E " in d:
            d = _copy(d)
        elif "Copy.Access E s₀ (source " in d:
            d = _mask(d)
        else:
            require(compose is not None, "missing composition")
            d = compose(m[1], d)
        out.append(d)
    require(selected and len(selected) == len(set(selected)), "missing or duplicate contracts")
    return "\n".join(out) + "\n"


def cursors(name, sources):
    require(all(re.fullmatch(r"[A-Za-z]\w*(?:\.[A-Za-z]\w*)*", m) for m in sources),
            "invalid source module")
    imports = [*(program().kernel + "." + m for m in sources), program().kernel + ".Gen." + name + "RecordedRegion",
               program().card + ".Standalone." + name + "Scope"]
    return ("/- SPDX-License-Identifier: Apache-2.0 -/\nmodule\n" +
            "".join(f"public import {m}\n" for m in imports) +
            "@[expose] public noncomputable section\n" +
            "".join(lift(name, s) for s in sources.values()) + "end\n")
