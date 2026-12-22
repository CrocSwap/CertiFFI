# SPDX-License-Identifier: Apache-2.0
"""Keep snapshot origins distinct at BL joins inside a tracked caller proof."""
import re

from .function_entry import CARD, require
from .record_source import BASE, PARAMS, CTX, lift, _blocks
from .region_link import _end


def _wrapped(d, pattern, fn):
    for m in reversed(list(re.finditer(pattern, d))):
        end = _end(d, m.start())
        d = d[:m.start()] + "(RecordedContract." + fn + " ctx.snap.1 " + d[m.start():end+1] + ")" + d[end+1:]
    return d


def _run(name, source):
    key = "theorem Copy.Edges.run "
    require(source.count(key) == 1, "missing copy run")
    body = source.split(key)[1].split("\n\n", 1)[0]
    body = body.replace("Copy.Edges E ", "Copy.RecordedEdges plan P E ")
    body = body.replace("Contract E ", "RecordedContract plan E P ")
    body = body.replace("Contract.conseq", "RecordedContract.conseq")
    body = body.replace("contract_dowhile E pc next", "RecordedContract.dowhile (plan := plan) (scope := P) (E := E) (pc := pc) (next := next)")
    body = body.replace("(holds s₀ (Copy.Loop r t b n)) (n - 1)", "(Q := holds s₀ (Copy.Loop r t b n)) (n - 1)")
    return f"theorem Copy.RecordedEdges.run{name} {PARAMS} {body}\n"


def _joins(d, key, sites, forwarding):
    if "eng.site.run " in d:
        d = d.replace("(site : CallAt E base i)", "(site : ctx.Site i t)")
        d = d.replace("  obtain ⟨imm,link⟩ := site\n", "")
        d = d.replace("eng.site.run (t := t) link ", "ctx.run (t := t) eng.site site ")
    elif "(site : CallAt E base i)" in d:
        bind = forwarding[key]
        typ = f"∀ {bind.inputs} {{t : StateSnap}}, {bind.invariant} → ctx.Site i t"
        d = d.replace("(site : CallAt E base i)", f"(site : {typ})")
        d = d.replace("i hi site h.", "i hi (site h) h.")
    def call(m):
        idx = int(m[1])
        require(idx in sites, "unexpected child call")
        term = f"ctx.site{idx}"
        if m[2]:
            term = f"({term} h)"
        return f" {idx} (by decide) {term}{m[2]}"
    return re.sub(r" (\d+) \(by decide\) eng\.\w+( h\.|)", call, d)


def nested_body(name, sources, binds, forwarding, cursor, extra, ret, scalar=None):
    keys = set()
    def emit(key, d):
        is_local = "atSnap s₀ init" in d
        ctx = CTX if is_local else "(ctx : World plan E P base c)"
        d = d.replace(f"theorem recorded_{key} ", f"theorem recorded_{key} {PARAMS} {ctx} ", 1)
        if is_local:
            d = _blocks(d, "ctx", lambda _: "")
            d = re.sub(r" _ (\d+) \?_ \?_", r" \1 ?_ ?_", d)
            return re.sub(r"contract_dowhile E \(pcAt base (\d+)\) \(pcAt base (\d+)\)",
                          r"RecordedContract.dowhile (plan := plan) (E := E) (scope := P) (pc := pcAt base \1) (next := pcAt base \2)", d)
        d = _blocks(d, "ctx.scope", lambda k: " " + extra[k] if k in extra else "")
        d = _wrapped(d, r"\(Scope\.block\d+", "recent")
        d = re.sub(r"\b(holds|atSnap) c.s₀ ", r"\1 ctx.parent ", d)
        d = _joins(d, key, binds, forwarding)
        for m in reversed(list(re.finditer(r"\.edges(\d+) E c.s₀ base ", d))):
            end = d.index("\n", d.index("\n", m.end()) + 1)
            d = (d[:m.start()] + f".recorded_edges{m[1]} E c.s₀ base ctx.scope " + d[m.end():end] +
                 " " + cursor[int(m[1])] + d[end:])
        d = _wrapped(d.replace("edges.run ", f"edges.run{name} "), r"\(edges\.run", "recentPost")
        d = _wrapped(d.replace(".contract im ", ".recorded_contract ctx.scope im "),
                     r"\(\w+\.recorded_contract ctx.scope im ", "recentPost")
        if scalar:
            d = scalar(key, d)
        d = re.sub(r"(?<!\.)\b(\w+)(?= im )",
                   lambda m: f"recorded_{m[1]} ctx" if m[1] in keys else m[1], d)
        keys.add(key)
        return d.replace("(returnThroughLR im.good im.det ",
                         f"(RecordedContract.returnThroughLR im.good im.det (ctx.scope.rows {ret} (by decide)) ")
    out = "".join(lift(name, s, emit, local_simp=True) for s in sources)
    require("recorded_returns" in out, "missing return")
    used = sorted(map(int, re.findall(r"ctx\.site(\d+)\b", out)))
    require(used == sorted(binds), "missing or repeated call binding")
    require(not re.search(r"\bContract\b|\bCallAt\b", out), "unlifted caller contract")
    return out
