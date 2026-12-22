# SPDX-License-Identifier: Apache-2.0
"""Lift the contract tree of a tracked straight-line snapshot caller."""
from .program import program
from collections import Counter
from dataclasses import dataclass, field, replace
import re

from .function_entry import _camel_name, require
from .region_windows import _memory
from .record_source import PARAMS, _common


@dataclass(frozen=True)
class Snapshot:
    sources: dict
    imports: tuple = ()
    contexts: tuple = (("world", "ECDSA.Inner.BodyEnv plan E P s₀ base"),)
    external: tuple = ()
    extras: dict = field(default_factory=dict)
    binders: dict = field(default_factory=dict)
    arguments: dict = field(default_factory=dict)
    aliases: dict = field(default_factory=dict)
    forward: dict = field(default_factory=dict)
    pairs: dict = field(default_factory=dict)
    named: tuple = ()


def _declarations(name, src, aliases):
    _, mark, section = src.partition("@[expose] public noncomputable section\n")
    require(mark and section.rstrip().endswith("\nend"), "expected tracked section")
    pending = ""
    for d in re.split(r"(?m)^(?=\S)", section):
        d = d.rstrip()
        if not d:
            continue
        if d.startswith("open ") and d.endswith(" in"):
            pending = d
            continue
        opener, pending = pending, ""
        if opener.endswith("Blocks in") and not opener.endswith("." + name + "Blocks in"):
            continue
        m = re.match(r"(?:private )?theorem (\w+)(?=\s)", d)
        header = d.partition(" := by")[0]
        if m and (re.search(r"\bContract E ", header) or any(header.endswith(" " + a + " E base c") for a in aliases)):
            yield m[1], opener, d
        elif d.startswith(("namespace ", "open ", "variable ", "set_option ", "section",
                           "end", "private theorem ", "private def ", "attribute [local ")):
            yield "", opener, d


def _needed(section):
    """Keep private helpers referenced by the copied declarations and their dependencies."""
    names, kept = set(), []
    for key, opener, decl in reversed(list(section)):
        helper = re.match(r"private (?:def|theorem) ([\w']+)(?=\s)", decl)
        if not key and helper and helper[1] not in names:
            continue
        kept.append((key, opener, decl))
        names.update(re.findall(r"[\w']+", opener + " " + decl))
    return kept[::-1]


def _lift(name, spec, key, text, names, explicit, used, blocks):
    header, mark, proof = text.partition(" := by")
    match = re.search(r"\(atSnap ([\w.]+) ", header)
    anchor = match[1] if match else None
    for alias, state in spec.aliases.items():
        if header.endswith(" " + alias + " E base c"):
            header = header.replace(" " + alias + " E base c", " Recorded" + alias + " plan E P base c")
            anchor = state
    require(mark and anchor and " :\n" in header, f"expected snapshot anchor in {key}")
    ctx = f"(scope : Scope plan E P {anchor} base)"
    for var, ty in spec.contexts:
        ctx += f" ({var} : {ty.replace('s₀',anchor)})"
    for binder, targets in spec.forward.items():
        if key in targets:
            ctx += " " + binder
    if key in spec.binders:
        ctx += "\n    " + spec.binders[key]
    head, sig = header.split("theorem " + key, 1)
    if key in explicit:
        split = sig.index("(base : BitVec 64)") + len("(base : BitVec 64)")
    else:
        split = re.search(r"\s+\(| :\n", sig).start()
    header = f"{head}theorem recorded_{key} {PARAMS}{sig[:split]}\n    {ctx}{sig[split:]}"
    args = " ".join(["scope", *(v for v,_ in spec.contexts)])

    def call(m):
        callee = m[1]
        pair = (key,callee)
        i = used[pair]
        used[pair] += 1
        params = args
        # Explicit section variables may precede the declaration's own binders.
        # Supply the recording context by name in those declarations.
        named = callee in explicit or callee in spec.named
        if named or (callee not in spec.external and pair not in spec.arguments
                     and not any(callee in group for group in spec.forward.values())):
            params = " ".join(f"({v} := {v})" for v in args.split())
        for binder, targets in spec.forward.items():
            if callee in targets:
                var = binder.split()[0][1:]
                params += f" ({var} := {var})" if named else " " + var
        if pair in spec.arguments:
            values = spec.arguments[pair]
            require(i < len(values), f"missing argument {pair}")
            params += " " + values[i]
        return f"recorded_{callee} {params}"

    def block(m):
        i = int(m[1])
        blocks.add(i)
        extra = (" " + spec.extras[i]) if i in spec.extras else ""
        return f"Scope.block{i} (ctx := scope){extra} E"

    proof = re.sub(r"(?<![\w.])(" + "|".join(map(re.escape,names)) + r")\b(?=\s)", call, proof)
    proof = re.sub(r"\bblock(\d+) E\b", block, proof)
    result = _common(header + mark + proof, name)
    return result.replace("RecordedContract.establish (t :=", "RecordedContract.establish (v :=")


def _pairs(plan, spec, rows):
    """Derive register-relative read spans from the snapshot frame equality."""
    extras = dict(spec.extras)
    for k,(snap,fp,offset,frame) in spec.pairs.items():
        block, = (b for b in plan.blocks if b.idx == k)
        args = []
        for i in range(block.start, block.end):
            if rows[i].tag != "ldp":
                continue
            reg, delta, length = _memory(rows[i])
            if reg == 31:
                continue
            start = offset + delta
            require(start >= 0 and start+length <= plan.spec.frame, "pair outside snapshot frame")
            addr = f"{snap}.g[{reg}] {'-' if delta < 0 else '+'} {abs(delta)}#64"
            args.append(f"""(read{i} := by
      change SpanAt P ({addr}) {length} _
      have loc : {addr} = {snap}.sp + {start}#64 := by rw [{fp}]; bv_omega
      rw [loc]
      exact ({frame}).subspan {start} (by decide) rfl (by decide) (by decide))""")
        require(args, "no register-relative pairs in snapshot block")
        extras[k] = " ".join([extras.get(k, ""), *args]).strip()
    return replace(spec,extras=extras)


def emit_snapshot(plan, spec, rows=()):
    """Retain the original postconditions and existential intermediate states."""
    name = _camel_name(plan.spec.symbol)
    spec = _pairs(plan,spec,rows)
    imports = [program().kernel+"."+m for m in spec.sources] + [program().card+".Standalone."+name+"Scope",
               "CertiFFI.Card.Entry.RecordedContract", *spec.imports]
    require(all(re.fullmatch(r"[A-Za-z]\w*(?:\.[A-Za-z]\w*)*", m) for m in imports),
            "invalid snapshot module")
    sections = [_needed(_declarations(name,s,spec.aliases)) for s in spec.sources.values()]
    selected = {k:d for section in sections for k,_,d in section if k}
    names = [k for section in sections for k,_,_ in section if k] + list(spec.external)
    require(selected and len(set(names)) == len(names) and spec.binders.keys() <= selected.keys(),
            "missing or duplicate snapshot theorem")
    explicit = {k for k,d in selected.items() if "(base : BitVec 64)" in d.partition(" := by")[0]}
    require(all(set(group) <= set(names) for group in spec.forward.values()), "unknown snapshot forward target")
    out = ["/- SPDX-License-Identifier: Apache-2.0 -/", "module",
           *("public import "+m for m in dict.fromkeys(imports)),
           "@[expose] public noncomputable section",
           "open CertiFFI.Card.Entry CertiFFI.Card.Interrupt",
           f"open {program().card} {program().card}.Standalone",
           f"open {program().kernel}.Gen.{name}RecordedBlocks (Scope)"]
    used, blocks = Counter(), set()
    for section in sections:
        out.append("section")
        for key, opener, d in section:
            if opener:
                out.append(opener)
            if key:
                d = _lift(name,spec,key,d,names,explicit,used,blocks)
            out.append(d)
    require(set(spec.named) <= {k for _,k in used}, "unknown named snapshot call")
    require(spec.extras.keys() <= blocks, "unused snapshot span")
    for pair, vals in spec.arguments.items():
        require(used[pair] == len(vals), f"unexpected snapshot call count {pair}: {used[pair]}")
    require(set(spec.external) <= {k for _,k in used}, "unused snapshot child")
    return {"Snapshot": "\n".join(out) + "\nend\n"}
