# SPDX-License-Identifier: Apache-2.0
"""Lift walk_gen's region composition, retaining its exact cut points and binders.

Only the generated skeleton is consumed. Each edge, including every guard
and each exit, now requires an execution on the same plan and scope.
"""
from .program import program
import re

from .ct0 import _camel_name
from .emit_walk import detect_back_edges, render_region_skeleton
from .encodings import require
from .render import EmitConfig, Span


def render_recorded_region(cfg, span, pc, rows):
    require(rows and len(rows) == span.count, "recorded region length mismatch")
    name = span.name + "Region"
    source = render_region_skeleton(cfg, span, pc, rows)
    before, sep, proof = source.partition("theorem ")
    require(sep and "theorem region_contract " in source, "missing region composition")
    before = before.replace("CertiFFI.Card.Walk.RegionLoop", "CertiFFI.Card.Entry.RecordedJoin")
    before = before.replace("open CertiFFI.Card.Entry.RecordedJoin",
                            "open CertiFFI.Card.Entry\nvariable {plan : AccessPlan} {scope : BitVec 64 → Prop}")
    # Match the explicit PC and predicate arguments of the two RegionLoop
    # lemmas. RecordedJoin infers these arguments from the edge contracts.
    proof = re.sub(r"contract_dowhile E \(pcAt base loop(\d+)Head\) "
                   r"\(pcAt base loop\1Exit\) (Inv\1) (?:Inner)?Post\1 ",
                   r"RecordedContract.dowhile \2 ", proof)
    proof = re.sub(r"contract_guarded_loop E \(pcAt base loop(\d+)Guard\) "
                   r"\(pcAt base loop\1Head\) \(pcAt base loop\1Merge\) GuardPre\1 Post\1 ",
                   "RecordedContract.guarded ", proof)
    proof = re.sub(r"contract_dowhile E \(pcAt base loop(\d+)Head\) "
                   r"\(pcAt base loop\1Exit\) Inv ExitPost N ",
                   "RecordedContract.dowhile Inv N ", proof)
    require("contract_dowhile E" not in proof and "contract_guarded_loop E" not in proof,
            "unrecognized region loop application")
    proof = re.sub(r"\bContract E\b", "RecordedContract plan E scope", proof)
    proof = re.sub(r"\bContract\.", "RecordedContract.", proof)
    text = re.sub(r"/-- .*? -/\n(?=theorem region_contract )",
                  "/-- Compose the recorded paths on one plan, up to the RET site. -/\n",
                  before + sep + proof, flags=re.S)
    require(not re.search(r"\bContract\b|\bcontract_(?:guarded_loop|dowhile)\b", text),
            "unlifted contract in recorded region")
    return text.replace(f"{cfg.ns}.{name}\n", f"{cfg.ns}.{span.name}RecordedRegion\n")


def emit_recorded_region(plan, rows):
    symbol = plan.spec.symbol
    require(sorted(loop.head for loop in plan.spec.loops) ==
            [head for head, _ in detect_back_edges(rows)], "region loop inventory mismatch")
    ns = program().gen
    span = Span(_camel_name(symbol), symbol, 4 * len(rows), len(rows), "", "", "")
    return render_recorded_region(EmitConfig(ns, ns), span, 0, rows)


def counted_region(cfg, span, pc, rows, calls):
    """Keep the existing serial loop skeleton and index its edges by duration.

    A call contributes the caller's BL and the child's run through RET.
    Require a cost for every child. Guarded, early-exit and nested paths
    need other rules, so never assign them the cost of a straight path.
    """
    from .emit_walk import is_serial_loops
    loops = detect_back_edges(rows)
    require(is_serial_loops(loops, len(rows)) and rows[-1].tag == "ret",
            "expected serial loops with final return")
    require(set(calls) == {i for i, r in enumerate(rows) if r.flow == "call"} and
            all(type(t) is int and t > 0 for t in calls.values()), "bad child costs")
    latches = {b: a for a, b in loops}
    costs = [0]
    for i, row in enumerate(rows[:-1]):
        expected = (latches[i], i+1) if i in latches else (i+1,)
        require((row.flow == "call" and row.targets[1:] == expected) or
                (row.flow == ("branch" if i in latches else "next") and row.targets == expected),
                "unexpected control flow in counted loop")
        costs.append(costs[-1] + 1 + calls.get(i, 0))
    terms, edges = [], {}
    cursor = 0
    for j, (head, latch) in enumerate(loops):
        lead = costs[head] - costs[cursor]
        body = costs[latch+1] - costs[head]
        edges["hFront" if not j else f"hGap{j-1}_{j}"] = lead
        edges[f"hBack{j}"] = edges[f"hExit{j}"] = body
        terms.extend((str(lead), f"((N{j}+1)*{body})"))
        cursor = latch + 1
    edges["hTail"] = costs[-1] - costs[cursor]
    total = str(edges["hTail"])
    for term in reversed(terms):
        total = f"({term} + {total})"

    text = render_recorded_region(cfg, span, pc, rows)
    text = text.replace("CertiFFI.Card.Entry.RecordedJoin", "CertiFFI.Card.Entry.RecordedCount")
    token = "RecordedContract plan E scope "
    lines = []
    for line in text.splitlines():
        if token in line:
            arg = re.match(r"    \((h\w+) :", line)
            n = edges.pop(arg[1]) if arg else total
            line = line.replace(token, f"RecordedContractN plan E scope {n} ")
        lines.append(line)
    require(not edges, "missing counted edge")
    text = "\n".join(lines) + "\n"
    for j, (head, latch) in enumerate(loops):
        dw = f"RecordedContract.dowhile Inv{j} N{j} "
        require(text.count(dw) == 1, "missing counted loop")
        text = text.replace(dw, f"RecordedContractN.dowhile Inv{j} N{j} {costs[latch+1] - costs[head]} ")
    text = text.replace("RecordedContract.seq", "RecordedContractN.seq")
    require("RecordedContract." not in text, "uncounted region step")
    return text


def linked_regions(kernel, selected, out):
    """Build the selected fixed-loop regions with the same records as Blocks."""
    from .emit_block import split_basic_blocks
    from .function_schedule import Schedule
    from .function_spec import FunctionSpec
    from .linked_cost import costs
    from .record_block import emit_recorded_blocks
    owner = program()
    totals = costs(owner, kernel)
    for sym, rows in selected.rows.items():
        if sym not in dict(owner.fixed):
            continue
        name = _camel_name(sym)
        pc = kernel.starts[sym]
        links = tuple((i, kernel.edges[sym, i]) for i, r in enumerate(rows) if r.tag == "bl")
        require(all((child, None) in totals for _, child in links), "variable child length")
        frame = kernel.frames[sym]
        plan = Schedule(FunctionSpec(sym, (), frame, ()), frame, links,
                        tuple(split_basic_blocks(rows)), (len(rows)-1,), tuple(rows))
        span = Span(name, sym, 4*len(rows), len(rows), "", "", "")
        cfg = EmitConfig(owner.gen, owner.gen)
        region = counted_region(cfg, span, pc, rows, {i: totals[c, None] for i, c in links})
        records = {p.name: p.read_text(encoding="utf-8") for p in out.glob(name+"Record[0-9]*.lean")}
        files = emit_recorded_blocks(plan, rows, pc, records, counted=True)
        files[name+"RecordedRegion.lean"] = region
        for filename, text in files.items():
            with (out / filename).open("x", encoding="utf-8") as dest:
                dest.write(text)
