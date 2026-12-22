# SPDX-License-Identifier: Apache-2.0
"""Render the single-child FE pilot closure from a linked kernel and ABI specs.

Return relative file names under Function/CTKernel/Gen and
Function/Card/CTKernel/Standalone, respectively. The caller owns staging.
"""
from .function_entry import _camel_name, emit_entry, emit_call, emit_binding
from .function_placement import emit_placement
from .function_prefix import fields_for, emit_prefix
from .function_tail import emit_tail
from .function_frame import emit_frame
from .function_spills import emit_spills
from .function_joint import emit_joint, emit_terminal
from .function_schedule import schedules
from .function_deck import emit_deck, emit_dispatch, emit_replay
from .loop_bindings import emit_loop


def render_pilot(kernel, starts, specs, *, include_spills=False):
    """Opt in to spill proofs while preserving the existing pilot inventory."""
    plans = schedules(kernel, starts, specs)
    internal = {child for plan in plans.values() for _, child in plan.calls}
    records = {}
    out = {"Deck.lean": emit_deck(plans), "DeckDispatch.lean": emit_dispatch(plans)}
    for sym, p in plans.items():
        name = _camel_name(sym)
        rows = kernel.rows[sym]
        fields = fields_for(p, rows, starts[sym], records=records)
        out[name+"Entry.lean"] = emit_entry(p.spec, p.depth)
        out[name+"Placement.lean"] = emit_placement(p, plans)
        out[name+"Prefix.lean"] = emit_prefix(p, rows, p.blocks[0], fields)
        if p.calls:
            (pc, child), = p.calls
            target = plans[child]
            args = p.spec, target.spec, rows, pc, target.depth
            out[f"{name}Call{pc}.lean"] = emit_call(*args, caller_depth=p.depth)
            out[f"{name}Bind{pc}.lean"] = emit_binding(*args)
            out[name+"Tail.lean"] = emit_tail(p, rows)
            out[name+"Frame.lean"] = emit_frame(p, rows, fields)
            if include_spills:
                out[name+"Spills.lean"] = emit_spills(p, rows, fields)
        if p.spec.loops:
            out[name+"Loop.lean"] = emit_loop(p, rows)
        out[name+"Joint.lean"] = emit_joint(p, plans, rows, internal=sym in internal)
        out[name+"Replay.lean"] = emit_replay(sym)
        out[name+"Terminal.lean"] = emit_terminal(p)
    return records, out


class PilotKernel:
    """Adapt checked linked listings to the schedule interface for fixed-size frames."""

    def __init__(self, data, specs):
        from ct_kernel.ct_listing_check import analyze_stack_frame
        from .ct0_route import listings
        from .encodings import require

        decoded = listings(data)
        self.frames, self.rows, self.edges = {}, {}, {}
        selected = {spec.symbol for spec in specs}
        for f in data["functions"]:
            name = f["name"]
            if name not in selected:
                continue
            words = f["words"]
            start = f["start_addr"]
            require(words and all(w["addr"] == start + 4*i for i, w in enumerate(words)),
                    f"{name}: noncontiguous listing")
            frame, errors = analyze_stack_frame(f, start, start + 4*len(words))
            require(not errors and frame % 16 == 0, f"{name}: invalid stack {errors}")
            self.frames[name] = frame
            self.rows[name] = decoded[name].rows
            for i, child in decoded[name].children.items():
                require(words[i]["relocs"][0]["addr"] == words[i]["addr"],
                        f"{name}[{i}]: misplaced relocation")
                self.edges[name, i] = child

    def depth(self, name, path=()):
        if name in path or name not in self.frames:
            raise ValueError(f"invalid call chain {path} -> {name}")
        children = (self.depth(child, path + (name,))
                    for (parent, _), child in self.edges.items() if parent == name)
        return self.frames[name] + max(children, default=0)
