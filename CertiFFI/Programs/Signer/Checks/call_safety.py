# SPDX-License-Identifier: Apache-2.0
"""ECDSA inputs for the call-safety trial. Decoded edges carry no proof credit."""
import argparse
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import joint
from factsloc import Img, bl_target
from generate import INPUTS, PROGRAM, read_verified, require, unique

# Trial selectors only. Recover the child and all intervening calls from the image.
TEN = {
    "ct_gej_to_affine": (11, 14, 18),
    "ct_fe_inv": (7, 22, 122),
    "ct_gej_double": (9, 13),
    "ct_ecdsa_verify_key": (19,),
    "ct_table_select": (21,),
}


def load(elf):
    pins = json.loads((INPUTS / "recipe.json").read_text(), object_pairs_hook=unique)
    img = Img(read_verified(elf, pins["sha256"]))
    specs = joint.FIELD_ALL + joint.EC_SPECS + joint.ECDSA + joint.SCALAR + joint.SHA
    require(len(specs) == len({s.symbol for s in specs}) == 40, "invalid ECDSA registry")
    functions = []
    for spec in specs:
        pc, size, _ = img.sym(spec.symbol, func=True)
        start, words = img.words(spec.symbol)
        require(start == pc and pc % 4 == 0 and size == 4 * len(words) > 0,
                f"invalid extent for {spec.symbol}")
        functions.append(dict(va=pc, words=words))
    return functions, specs


def calls(functions):
    """Map (zero-based registry ID, instruction index) to a target registry ID."""
    starts = {f["va"]: i for i, f in enumerate(functions)}
    require(len(starts) == len(functions), "duplicate entry PC")
    ends = sorted((f["va"], f["va"] + 4 * len(f["words"])) for f in functions)
    require(all(a[1] <= b[0] for a, b in zip(ends, ends[1:])), "overlapping symbols")
    edges = {}
    for caller, f in enumerate(functions):
        for i, w in enumerate(f["words"]):
            dst = bl_target(w, f["va"] + 4 * i)
            if dst is not None:
                require(dst in starts, f"unregistered BL target at {caller}/{i}")
                require(i + 1 < len(f["words"]), f"missing resume at {caller}/{i}")
                edges[caller, i] = starts[dst]
    return edges


def closure(edges, roots):
    reached = set(roots)
    pending = list(reached)
    while pending:
        caller = pending.pop()
        for (owner, _), target in edges.items():
            if owner == caller and target not in reached:
                pending.append(target)
                reached.add(target)
    return reached


def inventory(functions, specs, selectors=TEN):
    """Static obligations only. Prefix ranges conservatively include every earlier BL."""
    ids = {spec.symbol: i for i, spec in enumerate(specs)}
    require(len(ids) == len(specs) == len(functions), "registry mismatch")
    edges = calls(functions)
    entry = closure(edges, [ids[PROGRAM.entry]])
    selected = set()
    prefix = set()
    for symbol, sites in selectors.items():
        require(symbol in ids and ids[symbol] in entry, f"missing trial caller {symbol}")
        caller = ids[symbol]
        require(sites and len(set(sites)) == len(sites), f"invalid selector for {symbol}")
        for i in sites:
            require(type(i) is int and (caller, i) in edges, f"not a BL: {symbol}/{i}")
            selected.add((caller, i))
        prefix.update((c, i) for c, i in edges if c == caller and i <= max(sites))
    children = closure(edges, (edges[k] for k in prefix))
    required = prefix | {k for k in edges if k[0] in children}
    return dict(entry=entry, edges=edges, selected=selected, prefix=prefix,
                children=children, required=required)


def main():
    cli = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    cli.add_argument("--elf", required=True, type=Path)
    args = cli.parse_args()
    functions, specs = load(args.elf)
    census = inventory(functions, specs)
    print("caller_id\tcaller\tword\ttarget_id\ttarget\tresume_word\tobligation")
    for key in sorted(census["required"]):
        caller, word = key
        target = census["edges"][key]
        role = "selected" if key in census["selected"] else (
            "prefix" if key in census["prefix"] else "child")
        print(caller, specs[caller].symbol, word, target, specs[target].symbol, word+1, role, sep="\t")


if __name__ == "__main__":
    main()
