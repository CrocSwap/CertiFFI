# SPDX-License-Identifier: Apache-2.0
"""Lift walk_gen's region composition, retaining its exact cut points and binders.

Only the generated skeleton is consumed. Each edge, including every guard
and each exit, now requires an execution on the same plan and scope.
"""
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
    ns = "CertiFFI.Programs.Signer.Function.CTKernel.Gen"
    span = Span(_camel_name(symbol), symbol, 4 * len(rows), len(rows), "", "", "")
    return render_recorded_region(EmitConfig(ns, ns), span, 0, rows)
