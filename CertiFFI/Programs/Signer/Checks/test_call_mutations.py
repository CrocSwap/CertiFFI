# SPDX-License-Identifier: Apache-2.0
"""Exercise rejected candidate substitutions on the same decoded trial blocks.

These are emitter diagnostics. Successful generation alone certifies no run.
The two return-site controls are in test_call_return.py.
"""
import argparse
from dataclasses import replace
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from call_safety import image, inventory, load, require
from call_replay import replay
from call_rows import infer, inputs
from call_start import plans
from test_call_safety import rejects
from walk_gen.safety import saved
from walk_gen.safety.versions import Effect


def check(elf):
    functions, specs = load(elf)
    census = inventory(functions, specs)
    schedules = plans(functions, specs, census)
    addr, _, _ = image(elf).sym("CT_G_TABLE", func=False)
    rows, gaps = infer(functions, specs, census, schedules, addr + 72)
    require(not gaps, "unresolved trial rows")
    keeps, pages = inputs(functions, specs, census, schedules, addr + 72)

    def at(c):
        return replay(schedules[specs[c].symbol], functions[c]["va"], keeps[c], pages[c])

    # A real prologue saves registers and writes a local result immediately
    # below those slots. Keep the original caller and child placement.
    ids = {s.symbol: i for i, s in enumerate(specs)}
    c = ids["ct_fe_inv"]
    d = at(c)
    w = d.plan.blocks[0].end
    row = rows[c, w]
    ready = dict(sp="spEq", reg=lambda j, _: f"arg{j}")
    d.ready(row, **ready)
    excessive = d.plan.depth + row["sp"] + 16
    rejects(lambda: d.ready(dict(row, depth=excessive), **ready), "stack depth outside entry budget")

    # Remove only the store grant. The span, origin and decoded store survive.
    writes = [i for i, step in enumerate(d.steps[:w]) if step.access and step.access.write]
    first = writes[0]
    root = d.steps[first].access.ea.root
    roots = dict(d.roots)
    roots[root] = dict(roots[root], write=None)
    args = dict(address=lambda i: f"ea{i}", sp=lambda i: f"sp{i}")
    d.block(0, **args)
    rejects(lambda: replace(d, roots=roots).block(0, **args),
            f"missing write permission at word {first}")

    # Move the actual output over a saved slot without changing its length.
    plan = saved.analyze(d.plan.rows, d.steps, calls=keeps[c], frame=d.plan.spec.frame,
                         keeps=set(range(30)) - set(d.plan.spec.clobbers))
    slots = [b for b in plan.after[w] if b.off is not None]
    slot = min(slots, key=lambda b: b.off)
    dst, = [x for x in row["windows"] if x["mode"] != "read"]
    require(dst["root"] == 0 and dst["span"]["off"] + dst["span"]["size"] == slot.off,
            "control no longer abuts save area")
    scratch = dict(root=0, span=dict(off=row["sp"] - row["depth"], size=row["depth"], stride=0))

    def project(window):
        return saved.project(plan, w, live="live", child="ret", pc="pc", mask=keeps[c][w],
                             writes=[Effect(w, scratch), Effect(w, window)], frame="frame")

    control = project(dst)
    require(control.term and not control.gaps, "valid save projection failed")
    bad = project(dict(dst, span=dict(dst["span"], off=dst["span"]["off"] + 8)))
    require(bad.term is None and [(g.kind, g.src, g.off) for g in bad.gaps] ==
            [("preserve", slot.src, slot.off)], "overlap did not reject exactly the touched save")

    # Shift the requested cursor to the post-increment value before the call.
    c = ids["ct_table_select"]
    loop, = at(c).loops
    w, = loop.calls
    buf, = [x for x in rows[c, w]["windows"] if x["span"]["stride"]]
    stride = buf["span"]["stride"]
    update, = [x for x in loop.updates if x.step == stride]
    loop.check_cursor(update.reg, w, 0, stride)
    rejects(lambda: loop.check_cursor(update.reg, w, stride, stride), "stale cursor")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--elf", required=True, type=Path)
    check(parser.parse_args().elf)
    print("Trial emitter rejected depth, missing store grant, saved overlap and stale cursor")
