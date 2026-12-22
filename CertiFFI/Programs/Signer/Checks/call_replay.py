# SPDX-License-Identifier: Apache-2.0
"""Feed ordinary standalone block definitions to the trial assembly combinators."""
from dataclasses import dataclass

from generate import PROGRAM, require
from walk_gen.ct0 import _camel_name
from walk_gen.emit_block import render_blocks
from walk_gen.render import EmitConfig, Span
from walk_gen.safety import assembly, blocks, saved
from walk_gen.safety.loop import infer_loops
from walk_gen.safety.transfer import trace

from call_start import projections


@dataclass
class Replay:
    plan: object
    roots: dict
    fields: dict
    snapshots: dict
    loops: tuple
    steps: tuple

    def block(self, k, *, address, sp, **kwargs):
        name = _camel_name(self.plan.spec.symbol)
        return blocks.emit_block(
            self.plan.rows, self.plan.blocks[k], self.fields[k], self.steps, self.roots,
            address=address, sp=sp, align=f"Standalone.Indexed.width {PROGRAM.gen}.{name}.listing",
            **kwargs)

    def stores(self, k, address):
        return saved.block_stores(self.snapshots[k], self.steps, address)

    def ready(self, row, *, sp, reg, **kwargs):
        return assembly.emit_segment(
            row="row{caller}_{word}".format(**row), roots=self.roots,
            window_roots=[w["root"] for w in row["windows"]],
            sp_offset=row["sp"], depth=row["depth"], sp=sp,
            args=[reg(a["reg"], a["width"]) for a in row["args"]], **kwargs)


def replay(plan, va, keeps, pages):
    """Capture expressions from the same lowering which defines the Lean snapshots."""
    spec = plan.spec
    rows = plan.rows
    loops = infer_loops(rows, preserves=keeps)
    steps = trace(rows, calls=keeps, loops=loops, pages=pages)
    name = _camel_name(spec.symbol)
    span = Span(name, spec.symbol, len(rows), len(rows), name + "Text", spec.symbol, "")
    fields, snapshots = {}, {}
    config = EmitConfig(ns=PROGRAM.gen, import_prefix=PROGRAM.gen, static_import="", static_open="")
    with PROGRAM.rendering():
        render_blocks(config, span, va, rows, records={}, snapshot_fields=fields,
                      snapshot_steps=snapshots, segment_body=True)
    for b in plan.blocks:
        words = range(b.start, b.end - int(b.kind != "fall"))
        if words:
            require(b.idx in fields and tuple(x[0] for x in snapshots[b.idx]) == tuple(words),
                    f"block snapshot mismatch {spec.symbol}/{b.idx}")
    return Replay(plan, projections(spec, plan.depth), fields, snapshots, loops, steps)
