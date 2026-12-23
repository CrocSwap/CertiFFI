# SPDX-License-Identifier: Apache-2.0
"""Extract unbiased listings and the direct call graph of a final linked image."""
from dataclasses import dataclass

from .cli import camel_name
from .decoded import Listings
from .encodings import require


@dataclass(frozen=True)
class Linked:
    source: Listings
    starts: dict
    rows: dict
    edges: dict
    frames: dict


def linked(program, img, bl_target, analyze_stack_frame):
    """Read the final instruction words. No object relocations are inferred.

    Branch destinations must be the starts of registered functions, and each
    symbol must belong to the entry closure. Alignment gaps belong to the
    full image and are not part of either adjacent listing.
    """
    symbols = (*program.roots, program.entry)
    names = {s for s, defs in img.syms.items() if any(t == 2 for _, _, t in defs)}
    require(program.entry and len(set(symbols)) == len(symbols) and set(symbols) == names,
            "linked symbols disagree with registry")
    modules = [camel_name(s) for s in symbols]
    require(all(m and m.isidentifier() for m in modules) and len(set(modules)) == len(modules),
            "invalid or colliding listing names")
    text = img.secs[".text"]
    lo, hi = text["addr"], text["addr"] + text["size"]
    ends = {}
    functions = []
    starts = {}
    for name in symbols:
        addr, size, _ = img.sym(name, func=True)
        require(lo <= addr < addr+size <= hi and not (addr % 4 or size % 4),
                f"invalid linked extent for {name}")
        require(any(load["flags"] & 1 and load["vaddr"] <= addr and
                    addr + size <= load["vaddr"] + load["filesz"] for load in img.loads),
                f"nonexecutable listing {name}")
        start, raw = img.words(name)
        require(start == addr and len(raw)*4 == size, f"incomplete listing {name}")
        starts[name] = addr
        ends[name] = addr + size
        words = [{"addr": addr+4*i, "word": word, "relocs": [], "disasm": hex(word)}
                 for i, word in enumerate(raw)]
        functions.append({"name": name, "start_addr": addr, "words": words})
    require(img.entry == starts[program.entry], "wrong entry address")
    cursor = lo
    for name in sorted(symbols, key=starts.get):
        require(cursor <= starts[name] and not any(img.read(cursor, starts[name]-cursor)),
                f"overlap or unexpected bytes before {name}")
        cursor = ends[name]
    require(cursor == hi or not any(img.read(cursor, hi-cursor)), "unexpected trailing text")
    at = {v: k for k, v in starts.items()}
    source = Listings({"functions": functions})
    rows, edges, frames = {}, {}, {}
    for fn in functions:
        name = fn["name"]
        rows[name] = source.decoded(fn).rows
        for i, row in enumerate(rows[name]):
            target = bl_target(row.word, starts[name] + 4*i)
            require((target is not None) == (row.tag == "bl"), f"{name}[{i}]: inconsistent BL")
            if target is not None:
                require(target in at and starts[name] + 4*row.targets[0] == target and
                        row.targets[1] == i+1 and i+1 < len(rows[name]), f"{name}[{i}]: invalid linked BL")
                edges[name, i] = at[target]
        frames[name], errors = analyze_stack_frame(fn, starts[name], ends[name])
        require(not errors and frames[name] % 16 == 0, f"invalid frame {name}: {errors}")
    kernel = Linked(source, starts, rows, edges, frames)
    program.reachable(kernel)
    return kernel
