# SPDX-License-Identifier: Apache-2.0
"""Check snapshot coverage and invocation shapes without claiming elaboration."""
import argparse
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import call_safety as trial
from call_replay import replay
from call_rows import inputs, infer
from call_start import plans


def check(elf):
    functions, specs = trial.load(elf)
    census = trial.inventory(functions, specs)
    schedule = plans(functions, specs, census)
    first = trial.image(elf).sym("CT_G_TABLE", func=False)[0] + 72
    keeps, pages = inputs(functions, specs, census, schedule, first)
    rows, _ = infer(functions, specs, census, schedule, first)
    reached = set()
    nblocks = nwrites = 0
    for c in sorted({j for j, _ in census["selected"]}):
        p = schedule[specs[c].symbol]
        data = replay(p, functions[c]["va"], keeps[c], pages[c])
        last = max(i for j, i in census["prefix"] if c == j)
        for b in p.blocks:
            if b.start >= last:
                break
            # Input names check the callbacks and are never staged as evidence.
            def address(i):
                return f"address{i}"
            text = data.block(b.idx, address=address, sp=lambda i: f"sp{i}")
            trial.require(f"seg{b.idx}Body" in text, "missing replay")
            nblocks += 1
            nwrites += len(data.stores(b.idx, address))
            key = c, b.end
            if key not in census["prefix"]:
                continue
            r = rows[key]
            text = data.ready(r, sp="stack", reg=lambda j, width: f"arg{j}_{width}")
            trial.require(text.count("Assembly.window ") == len(r["windows"]) and
                          all("arg{reg}_{width}".format(**a) in text for a in r["args"]),
                          "incomplete call projection")
            reached.add(key)
    trial.require(reached == census["prefix"], "missing caller segment")
    print(f"{len(reached)} candidate calls, {nblocks} segments, {nwrites} writes")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--elf", type=Path, required=True)
    check(cli.parse_args().elf)
