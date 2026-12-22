# SPDX-License-Identifier: Apache-2.0
"""Thread a single scope through tracked snapshot composition."""
import re

from .record_source import PARAMS, _blocks, lift
from .region_link import _end, require


def _invoke(d, child, window):
    old, sep, tail = d.partition(" :\n    RecordedContract ")
    require(sep and "(site : CallAt E base i)" in old, "expected indexed call")
    old = old.replace("(site : CallAt E base i)", "(site : RecordedSite plan E base i)")
    old += f"\n    (win : {window})"
    tail = tail.replace("obtain ⟨imm,link⟩ := site", "obtain ⟨word,imm,d,link,row,plain⟩ := site")
    m = re.search(r"\(([\w.]+)\.invoke eng.image hr link resume low \(t := t\) rfl\)", tail)
    require(m, "expected child invocation")
    _, cut, value = window.partition(" E P ")
    require(cut and value.startswith("(") and value.endswith(")"), "expected child call value")
    constructor = value[1:].split()[0]
    helper = f"""  have lr : {value}.init.g[30] = pcAt base i + 4#64 := by
    simp [{constructor},linked]
  have returned := {m[1]}.recorded_returns (w := w) eng.image hr
    (by rw [lr]; exact resume) (by rw [lr]; exact low) win ctx.childRows Indexed.positive{child}
  rw [lr] at returned
"""
    tail = tail.replace("  refine RecordedContract.conseq", helper + "  refine RecordedContract.conseq")
    new = "(RecordedContract.snapshotCall im.good im.det link row plain returned)"
    return old + sep + tail.replace(m[0], new)


def _applications(d, fn, prop, calls):
    for m in reversed(list(re.finditer(rf"\({fn} im eng (\d+) \(by decide\) site ", d))):
        i = int(m[1])
        end = _end(d, m.start())
        require(i in calls, "missing child binding")
        arg = calls[i]
        d = (d[:m.start()] + f"(recorded_{fn} ctx im eng {i} (by decide) ctx.site{i} " +
             d[m.end():end] + f"\n      ({prop}{i} _ _ _ _ _ ctx.ready {arg})" + d[end:])
    return d


def composition(name, sources, child, fn, window, calls, loops, masks, frames, ret):
    """Inputs are source declarations and bindings to their local invariant names."""
    names = set()
    results = []
    used_frames, used_masks, used_loops = set(), set(), set()
    for source in sources:
        names.update(re.findall(r"^theorem (\w+) [^\n]*(?:\n [^\n]+)*? :\n +Contract E ", source, re.M))
    def emit(key, d):
        anchor, init = ("c.s₀", "c.init") if "(h : Requirements E base c)" in d else ("s₀", "init")
        ctx = f"{PARAMS} (ctx : World plan E P {anchor} base {init})"
        d = d.replace(f"theorem recorded_{key} ", f"theorem recorded_{key} {ctx} ", 1)
        if key == fn:
            return _invoke(d, child, window)
        def edge(k):
            if k not in frames:
                return ""
            used_frames.add(k)
            return f" (by rw [{frames[k]}]; exact ctx.frame)"
        d = _blocks(d, "ctx.scope", edge)
        if re.search(rf"\({fn} im eng \d+ \(by decide\) site ", d):
            d = d.replace("(site : CallAt ", "(_site : CallAt ")
        d = _applications(d, fn, f"{name}.Incoming.{child}.Windows.atCall", calls)
        for m in reversed(list(re.finditer(r"\.edges(\d+) E s₀ base ", d))):
            require(int(m[1]) in loops, "missing copy window")
            used_loops.add(int(m[1]))
            end = d.index("\n", d.index("\n", m.end()) + 1)
            d = (d[:m.start()] + f".recorded_edges{m[1]} E s₀ base ctx.scope " + d[m.end():end] +
                 " " + loops[int(m[1])] + d[end:])
        for loop, arg in masks.items():
            if f"{loop} im " in d:
                used_masks.add(loop)
            ns, _, local = loop.rpartition(".")
            d = d.replace(f"{loop} im ", f"{ns}.recorded_{local} ctx.scope {arg} im ")
        d = re.sub(r"\b(\w+)(?= (?:\(key := key\) )?im )",
                   lambda m: f"recorded_{m[1]} ctx" if m[1] in names else m[1], d)
        return d.replace("(returnThroughLR im.good im.det ",
                         f"(RecordedContract.returnThroughLR im.good im.det (ctx.scope.rows {ret} (by decide)) ")
    for source in sources:
        results.append(lift(name, source, emit))
    result = "".join(results)
    require(used_frames == frames.keys() and used_loops == loops.keys() and used_masks == masks.keys(),
            "unused caller window")
    sites = re.findall(r"ctx\.site(\d+)\b", result)
    require(sorted(map(int, sites)) == sorted(calls), "call bindings disagree with source")
    require(result.count("theorem recorded_returns ") == 1 and
            result.count("RecordedContract.returnThroughLR ") == 1, "missing return")
    require(not re.search(r"\bContract\b|\.invoke\b", result), "unlifted invocation")
    return result
