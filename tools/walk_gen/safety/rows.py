# SPDX-License-Identifier: Apache-2.0
"""Produce untrusted affine call candidates. A candidate is never a proof."""
if __name__ == "__main__":
    import sys
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    from walk_gen.safety.wire import main
    raise SystemExit(main())

from dataclasses import asdict
import re

from ..encodings import decode, require
from ..kernel_encodings import ALL_ENCODINGS
from .loop import infer_loops
from .transfer import args, trace


def _edges(functions):
    indices = {f["va"]: j for j, f in enumerate(functions)}
    require(len(indices) == len(functions), "ambiguous function address")
    edges = {}
    for caller, f in enumerate(functions):
        for i, w in enumerate(f["words"]):
            if w >> 26 == 0b100101:
                disp = ((w + (1 << 25)) % (1 << 26)) - (1 << 25)
                edges[caller, i] = indices.get(f["va"] + 4 * (i + disp))
    return edges


def _row(caller, word, target, spec, depth, step, loops):
    sp = step.before.sp
    require(sp is not None and sp.source == "root" and sp.root == 0 and
            sp.width == 64 and sp.stride == 0, "unresolved stack origin")
    active = [loop for loop in loops if word in loop.calls]
    require(len(active) <= 1, "nested loop count")
    count = active[0].count if active else 1
    binding = {}
    if count is None:
        loop = active[0]
        require(loop.guard_source is not None and loop.guard is not None, "missing countdown guard")
        binding = dict(countReg=loop.guard_source, countWidth=loop.counter.width,
                       countWord=loop.guard)
    arguments, windows = [], []
    for param in (*spec.buffers, *spec.scalars):
        require(param.reg is not None, "global buffer requires layout binding")
        x, = args(step, [param.reg])
        width = getattr(param, "bits", 64)
        require(width in (32, 64) and x.width >= width, "missing full register value")
        arguments.append(dict(asdict(x), reg=param.reg, width=width))
    for b in spec.buffers:
        x = step.before.regs[b.reg]
        require(x.source == "root", f"no buffer root for register {b.reg}")
        require(b.active == "True" and isinstance(b.size, int), "guarded or symbolic span")
        mode = {"r": "read", "w": "write", "rw": "inoutBuffer"}[b.mode]
        windows.append(dict(root=x.root, span=dict(off=x.off, stride=x.stride, size=b.size),
                            mode=mode, align=b.align, aliasGroup=None, guard=0))
    # Arbitrary alias relations need not form equivalence classes. Retain
    # exact pairs separately for the typed application, never close transitively.
    pos = {b.name: i for i, b in enumerate(spec.buffers)}
    aliases = {kind: [(pos[a], pos[b]) for a, b in getattr(spec, kind)]
               for kind in ("aliases", "exact", "disjoint_or_same")}
    return dict(caller=caller, word=word, target=target, sp=sp.off, depth=depth,
                count=count, **binding, guard=0, windows=windows,
                args=sorted(arguments, key=lambda a: a["reg"]), aliases=aliases)


def candidates(functions, specs, *, required, preserves, pages=None):
    """Return disjoint candidate and gap maps keyed by (caller, word).
    Functions and specs share the caller's registry order. Each preserve mask
    is a proposed child effect that still requires a proof on the same run.
    """
    require(len(functions) == len(specs), "registry length mismatch")
    edges = _edges(functions)
    rows, gaps, depths = {}, {}, {}
    keys = sorted(set(required))

    def depth(j, path=()):
        require(j is not None, "unknown direct target")
        require(j not in path, "recursive depth")
        if j not in depths:
            words = functions[j]["words"]
            require(not any(w & 0xfffffc1f in (0xd61f0000, 0xd63f0000) for w in words),
                    "missing exhaustive indirect targets")
            children = [depth(k, path + (j,)) for (a, _), k in edges.items() if a == j]
            depths[j] = specs[j].frame + max(children, default=0)
        return depths[j]

    for caller in sorted({c for c, _ in keys}):
        group = [k for k in keys if k[0] == caller]
        try:
            require(0 <= caller < len(functions), "unknown caller")
            words = functions[caller]["words"]
            code = [decode(str(caller), i, w, encodings=ALL_ENCODINGS, allow_dit_sys=True)
                    for i, w in enumerate(words)]
            calls = preserves.get(caller, {})
            loops = infer_loops(code, preserves=calls)
            steps = trace(code, calls=calls, loops=loops, pages=(pages or {}).get(caller))
        except ValueError as e:
            gaps.update(dict.fromkeys(group, str(e)))
            continue
        for key in group:
            i = key[1]
            try:
                target = edges.get(key)
                require(target is not None, "missing direct call target")
                require(i + 1 < len(words), "missing resume")
                rows[key] = _row(caller, i, target, specs[target], depth(target), steps[i], loops)
            except ValueError as e:
                gaps[key] = str(e)
    return rows, gaps


def emit_row(row, name=None):
    """Emit one compact data declaration, without any proof tactics."""
    name = name or "row{caller}_{word}".format(**row)
    require(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", name), "invalid row identifier")
    args = ", ".join("⟨{reg},{root},{off},{stride},.{source},.{bits}⟩".format(
        bits="w32" if a["width"] == 32 else "x64", **a) for a in row["args"])
    windows = ", ".join(
        "⟨{root},⟨{off},{stride},{size}⟩,.{mode},{align},none,{guard}⟩".format(**w, **w["span"])
        for w in row["windows"])
    if row["count"] is None:
        name += " (n : Nat)"
        row = dict(row, count="n")
    fields = "{caller}, {word}, {target}, {guard}, {count}, {depth}, {sp}".format(**row)
    return (f"def {name} : CertiFFI.Card.Entry.CallSafety.Rows.Row :=\n"
            f"  ⟨{fields},\n    [{args}],\n    [{windows}]⟩\n")
