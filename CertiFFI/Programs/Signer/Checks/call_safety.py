# SPDX-License-Identifier: Apache-2.0
"""ECDSA inputs for the call-safety trial. Decoded edges carry no proof credit."""
import argparse
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import joint
from factsloc import Img, bl_target
from walk_gen.encodings import decode
from walk_gen.kernel_encodings import ALL_ENCODINGS
from generate import INPUTS, PROGRAM, read_verified, require, unique

# Trial selectors only. Recover the child and all intervening calls from the image.
TEN = {
    "ct_gej_to_affine": (11, 14, 18),
    "ct_fe_inv": (7, 22, 122),
    "ct_gej_double": (9, 13),
    "ct_ecdsa_verify_key": (19,),
    "ct_table_select": (21,),
}


def image(elf):
    pins = json.loads((INPUTS / "recipe.json").read_text(), object_pairs_hook=unique)
    return Img(read_verified(elf, pins["sha256"]))


def load(elf):
    return load_image(image(elf))


def load_image(img):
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


def predecessors(symbol, words, sites):
    """Reachable instructions on a path to any selector, including back edges."""
    forward, reverse = {}, {}
    for i, word in enumerate(words):
        row = decode(symbol, i, word, encodings=ALL_ENCODINGS, allow_dit_sys=True)
        if row.flow == "call":
            succ = row.targets[1:]
        elif row.tag == "ret":
            succ = ()
        else:
            require(row.flow in ("next", "jump", "branch"), f"unsupported flow {symbol}/{i}")
            succ = row.targets
        forward[i] = succ
        for j in succ:
            reverse.setdefault(j, []).append(i)

    def traverse(graph, starts):
        pending, seen = list(starts), set()
        while pending:
            i = pending.pop()
            if i not in seen:
                require(0 <= i < len(words), f"bad successor {symbol}/{i}")
                seen.add(i)
                pending.extend(graph.get(i, ()))
        return seen

    live = traverse(forward, [0])
    require(set(sites) <= live, f"unreachable selector in {symbol}")
    return live & traverse(reverse, sites)


def inventory(functions, specs, selectors=TEN):
    """Static obligations only. Include calls from all possible predecessor paths."""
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
        before = predecessors(symbol, functions[caller]["words"], sites)
        prefix.update((caller, i) for i in before if (caller, i) in edges)
    children = closure(edges, (edges[k] for k in prefix))
    required = prefix | {k for k in edges if k[0] in children}
    return dict(entry=entry, edges=edges, selected=selected, prefix=prefix,
                children=children, required=required)


def emit_context(specs):
    """Use the existing verified text objects, never copy addresses from the ELF."""
    from walk_gen.ct0 import _camel_name
    names = [_camel_name(s.symbol) for s in specs]
    require(names and len(set(names)) == len(names), "ambiguous listing")
    namespace = PROGRAM.kernel + ".CallSafety.Gen"
    imports = "".join(f"public import {PROGRAM.gen}.{name}\n" for name in names)
    branches = "".join(f"  | {i} => some {PROGRAM.gen}.{name}.listing\n"
                       for i, name in enumerate(names))
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Assembly
public import {PROGRAM.card}.SharedPlacement
{imports}
@[expose] public noncomputable section
namespace {namespace}
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk
open {PROGRAM.card}
set_option autoImplicit false

def symbol : Nat → Option Listing.Text
{branches}  | _ => none

def locate (j : Nat) : BitVec 64 :=
  match symbol j with
  | some t => Shared.base t + t.entry
  | none => 0

def firstRow := Shared.layout.rodataBase + BitVec.ofNat 64 (Shared.layout.gTableOff + 72)

def context (values : Nat → BitVec 64) (active : Nat → Prop) : Assembly.Context where
  locate := locate
  globals := fun j => if j = 32 then firstRow else 0
  values := values
  active := active

/-- Only registered IDs and the declared table root may occur in this trial. -/
def declared (r : Rows.Row) :=
  (symbol r.caller).isSome ∧ (symbol r.target).isSome ∧
  (∀ a ∈ r.args, a.source = .root → a.root ≤ 32) ∧
  (∀ w ∈ r.windows, w.root ≤ 32)

theorem located {{j : Nat}} {{t : Listing.Text}} (h : symbol j = some t) :
    locate j = Shared.base t + t.entry := by
  simp only [locate, h]

end {namespace}
end
"""


GEN = PROGRAM.kernel.replace(".", "/") + "/CallSafety/Gen/"


def _paths(files):
    paths = []
    seen = set()
    for name, text in sorted(files.items()):
        path = Path(name)
        require(name == str(path) and str(path.parent) + "/" == GEN and
                path.suffix == ".lean" and path.stem.isascii() and path.stem.isidentifier(),
                "invalid generated module")
        require(name.casefold() not in seen, "duplicate generated module")
        seen.add(name.casefold())
        paths.append((path, text.encode("utf-8")))
    return paths


def _write(out, paths):
    for path, body in paths:
        dest = out / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as f:
            f.write(body)


def stage(out, files):
    """Stage only beneath a fresh directory. Return a deterministic digest list."""
    import hashlib
    require(out.absolute() == out.resolve(), "linked output directory")
    paths = _paths(files)
    out.mkdir(parents=True, exist_ok=False)
    _write(out, paths)
    return "".join(f"{hashlib.sha256(body).hexdigest()}  {path}\n" for path, body in paths)


def sources(functions, specs, census, first_row):
    import call_rows
    import call_ready
    import call_loop_ready
    import call_loop_child
    import call_loop
    import call_trial
    import call_visit
    import call_read
    import call_interior
    import call_guard
    from call_replay import replay
    from call_start import emit_start, plans, projections
    from call_layout import emit
    import call_omit
    import call_prologue
    registered = call_prologue.registered()
    files = emit(functions, specs, census)
    omitted = call_omit.emit(functions, specs, census)
    require(files.keys().isdisjoint(omitted), "duplicate placement module")
    files.update(omitted)

    def add(name, source):
        path = GEN + name + ".lean"
        require(path not in files, "duplicate module")
        files[path] = source

    add("Context", emit_context(specs))
    schedules = plans(functions, specs, census)
    initial = sorted({caller for caller, _ in census["selected"]})
    for c in initial:
        spec = specs[c]
        projections(spec, schedules[spec.symbol].depth)
        add(f"Start{c}", emit_start(c, spec))
        if call_prologue.prologue(spec).replace(".", "/") + ".lean" in registered:
            add(f"Prefix{c}", call_prologue.emit(c, schedules[spec.symbol]))
    rows, gaps = call_rows.infer(functions, specs, census, schedules, first_row)
    for (caller, word), gap in sorted(gaps.items()):
        print(f"unresolved candidate {caller}/{word}: {gap}", file=sys.stderr)
    for c in sorted({caller for caller, _ in rows}):
        add(f"Rows{c}", call_rows.emit(rows, c))
    keeps, pages = call_rows.inputs(functions, specs, census, schedules, first_row)
    for (c, word), row in sorted(rows.items()):
        if row["count"] is None:
            plan = schedules[specs[c].symbol]
            data = replay(plan, functions[c]["va"], keeps[c], pages[c])
            add(f"Guard{c}_{word}", call_guard.emit(data, row, registered))
            add(f"Ready{c}", call_loop_ready.emit(c, data, row))
            add(f"LoopChild{c}_{word}", call_loop_child.emit(row, schedules, specs))
            add(f"Loop{c}_{word}", call_loop.emit(data, row, keeps[c], schedules, specs))
    linked = {spec.symbol for spec in joint.FIELD} | joint.FIELD_CHAINS.keys()
    for c in initial:
        plan = schedules[specs[c].symbol]
        data = replay(plan, functions[c]["va"], keeps[c], pages[c])
        word = plan.blocks[0].end
        if GEN + f"Prefix{c}.lean" not in files:
            add(f"Prefix{c}", call_prologue.emit(c, plan, replay=data))
        if (c, word) not in census["prefix"]:
            loop, = [l for l in data.loops if l.head == word]
            call = loop.calls[0]
            add(f"Ready{c}", call_loop_ready.emit(c, data, rows[c, call]))
            add(f"LoopChild{c}_{call}", call_loop_child.emit(rows[c, call], schedules, specs))
            add(f"Loop{c}_{call}", call_loop.emit(data, rows[c, call], keeps[c], schedules, specs))
            continue
        add(f"Ready{c}", call_ready.emit(c, data, rows[c, word]))
        add(f"Visit{c}_{word}", call_visit.emit(rows[c, word], schedules, specs))
        if call_visit.leaf_mode(schedules[specs[rows[c, word]["target"]].symbol]) == "bytes":
            add(f"Read{c}_{word}", call_read.emit(rows[c, word], specs, interior=False))
        regs = call_interior.residuals(data, rows, c)
        for index, block in enumerate(plan.blocks[1:], 1):
            nxt = block.end
            if (c, nxt) not in census["prefix"]:
                break
            row = rows[c, nxt]
            if not call_interior.static_arguments(row):
                print(f"open segment {c}/{nxt}: scalar binding", file=sys.stderr)
                break
            child = schedules[specs[census["edges"][c, word]].symbol]
            add(f"To{c}_{nxt}", call_interior.emit(c, data, row, child, regs=regs, index=index,
                                                   counted=child.spec.symbol in joint.FIELD_CHAINS))
            target = specs[row["target"]]
            if target.symbol not in linked and not call_visit.leaf_mode(schedules[target.symbol]):
                print(f"open visit {c}/{nxt}: needs a different child contract", file=sys.stderr)
                break
            add(f"Visit{c}_{nxt}", call_visit.emit(row, schedules, specs, interior=True))
            if call_visit.leaf_mode(schedules[target.symbol]) == "bytes":
                add(f"Read{c}_{nxt}", call_read.emit(row, specs, interior=True))
            word = nxt
    add("Trial", call_trial.emit(census, specs, schedules, rows))
    return files


def first_row(img):
    addr, size, _ = img.sym("CT_G_TABLE", func=False)
    require(size == 16 * 72, "unexpected table extent")
    return addr + 72


def emit_family(img, out):
    """Install the trial and its controls in the private Signer stage."""
    from call_layout import return_checks
    functions, specs = load_image(img)
    census = inventory(functions, specs)
    files = sources(functions, specs, census, first_row(img))
    controls = return_checks(specs, census)
    require(files.keys().isdisjoint(controls), "duplicate return module")
    paths = _paths({**files, **controls})
    (out / GEN).mkdir(parents=True, exist_ok=False)
    _write(out, paths)


def main():
    cli = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    cli.add_argument("--elf", required=True, type=Path)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--obligations", action="store_true", help="report open trial obligations as JSON lines")
    mode.add_argument("--out-dir", type=Path, help="stage Lean sources and print their SHA-256 manifest")
    args = cli.parse_args()
    img = image(args.elf)
    functions, specs = load_image(img)
    census = inventory(functions, specs)
    if args.out_dir or args.obligations:
        root = first_row(img)
        if args.obligations:
            from call_start import plans
            from call_obligations import obligations
            schedule = plans(functions, specs, census)
            for gap in obligations(functions, specs, census, schedule, root):
                print(json.dumps(gap, sort_keys=True))
            return
        files = sources(functions, specs, census, root)
        print(stage(args.out_dir, files), end="")
        return
    print("caller_id\tcaller\tword\ttarget_id\ttarget\tresume_word\tobligation")
    for key in sorted(census["required"]):
        caller, word = key
        target = census["edges"][key]
        role = "selected" if key in census["selected"] else (
            "prefix" if key in census["prefix"] else "child")
        print(caller, specs[caller].symbol, word, target, specs[target].symbol, word+1, role, sep="\t")


if __name__ == "__main__":
    main()
