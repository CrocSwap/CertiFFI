# SPDX-License-Identifier: Apache-2.0
"""Exercise each selected direct call against the pinned image and layout."""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from call_safety import inventory, load, require
import call_layout as layout
from walk_gen.safety.return_join import probe_rows


def emit(functions, specs, census):
    """Instantiate the two rejection proofs on the same accepted rows."""
    chosen = census["selected"]
    probe_rows(functions, census["edges"], chosen)
    deps = [layout.GENERIC + ".ReturnChecks"]
    pieces = []
    for caller, i in sorted(chosen):
        target = census["edges"][caller, i]
        source = layout._pc(layout._listing(specs[caller]), i)
        text = layout._listing(specs[target])
        deps.append(layout.NS + f".Edge{caller}")
        pieces.append(f"""theorem mutations{caller}_{i} {layout.ARGS} (good : ({layout.ENV}).Safe) :
    Return.Mutations ({layout.PLAN}) ({layout.ENV}) ({source}) (Shared.base {text} + {text}.entry) :=
  (call{caller}_{i} hc a good).1.mutations
""")
    return {layout.NS.replace(".", "/") + "/ReturnChecks.lean":
            layout._module(dict.fromkeys(deps), pieces)}


def check(elf, out=None):
    functions, specs = load(elf)
    census = inventory(functions, specs)
    original = layout.emit(functions, specs, census)
    selected = census["selected"]
    require(len(selected) == 10, "wrong number of selected calls")
    for caller, i in selected:
        name = f"theorem call{caller}_{i} "
        path = layout.NS.replace(".", "/") + f"/Edge{caller}.lean"
        require(original[path].count(name) == 1, f"missing or duplicate {name}")
    proofs = emit(functions, specs, census)
    if out is not None:
        for path, source in proofs.items():
            dest = out / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(source)
    return len(selected)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(allow_abbrev=False)
    cli.add_argument("--elf", type=Path, required=True)
    cli.add_argument("--out-dir", type=Path)
    args = cli.parse_args()
    total = check(args.elf, args.out_dir)
    print(f"{total} emitted controls, {total} target and {total} LR diagnostics passed")
