# SPDX-License-Identifier: Apache-2.0
"""Project active caller slices onto a serial region's actual windows.

The reached parent supplies spans. A linked subcall retains the original
anchor for writes, which can precede the parent by several stack frames.
No permissions flow backwards and no address is inferred from a BL alone.
"""
from .program import program
from dataclasses import dataclass
import re

from .encodings import require
from .function_binding import indexed_offsets
from .function_entry import lean_header, _camel_name, active, addr, expr, key, pointers


@dataclass(frozen=True)
class Subcall:
    module: str
    opens: str
    binders: str
    call: str
    # For each window, its actual expression in the pre-BL snapshot.
    pointers: dict[str, str]
    unfold: str


def _slice(win, off, size, alignment, indexed):
    require(type(off) is int and off >= 0 and win.alignment > 0 and
            alignment % win.alignment == off % win.alignment == 0,
            "bad window offset or alignment")
    if isinstance(win.length, int):
        require(win.length > 0, "empty access")
        if isinstance(size, int):
            require(off + win.length <= size, "window exceeds source")
    if not indexed and isinstance(size, int) and isinstance(win.length, int):
        return "(by decide)"
    return None


def _project(parent, child, windows, sources, owner, site=None, subcall=None):
    """Emit one implication for each actual BL or for an already bound Ready."""
    current = child if site is None else parent
    name = _camel_name(current.spec.symbol)
    entry = f"{program().card}.Standalone.{name}"
    args = {b.name: b for b in active(child.spec)}
    buffers = {key(b): b for b in active(current.spec)}
    if site is None:
        label, base, regs, indexed = "ofReady", child.depth, {}, {}
    else:
        pc, regs, indexed = site
        label = f"atCall{pc}"
        require(31 in regs and regs[31][0] is None, "unknown stack origin")
        base = regs[31][1]
    require(child.depth <= base <= current.depth and base % 16 == 0,
            "child outside stack budget")
    bind = subcall if site is not None else None
    call = f"({bind.call})" if bind else "c"
    params = ["{E : Env} {P : VA → Prop}", f"{{a : {entry}.Args}}",
              bind.binders if bind else f"(c : {owner}.Call)"]
    if bind:
        params.append("{parentState : State}")
    state = "parentState" if bind else "c.s₀"
    params.append(f"(h : {entry}.Ready E P a {state})")
    terms = []

    def actual(term):
        return re.sub(r"\bc\b", lambda _: call, str(term))

    for field, win in windows.items():
        source = sources[field]
        offset_index = None
        if source is None:
            root, off = None, base - child.spec.frame
            require(isinstance(win.length, int) and win.length <= child.spec.frame,
                    "frame exceeds allocation")
        else:
            require(source in args, "unknown child buffer")
            arg = args[source]
            require(not win.writable or arg.writable, "read-only child")
            if isinstance(arg.size, int) and isinstance(win.length, int):
                require(win.length <= arg.size, "window exceeds child buffer")
            if site is None or arg.reg is None:
                root, off = key(arg), 0
                require(root in buffers and buffers[root].rodata_offset == arg.rodata_offset,
                        "unbound child buffer")
            else:
                require(arg.reg in regs, "unknown register origin")
                root, off = regs[arg.reg]
                require(root is not None or off >= base, "argument below live stack")
                offset_index = indexed.get(arg.reg)
        if root is None:
            pointer, limit, alignment = "a.stack", current.depth, 16
            span, store = "h.frame", "h.budget.write"
        else:
            require(root in buffers, "unknown parent buffer")
            buf = buffers[root]
            require(not win.writable or buf.writable, "read-only parent")
            pointer, limit, alignment = addr(buf), buf.size, buf.align
            span, store = f"h.span{root}", f"h.writeSlice{root}"
        fit = _slice(win, off, limit, alignment, offset_index)
        delta = str(off)
        if offset_index:
            index, delta = offset_index
            params.append(f"({index} : Nat)")
        length = actual(win.length)
        guarded = f"({actual(win.guard)}) → " if win.guard else ""
        intro = "intro live; " if guarded else ""
        live = " live" if guarded else ""
        if fit is None:
            params.append(f"(fit_{field} : {guarded}{delta} + ({length}) ≤ ({expr(limit, current.spec)}))")
            fit = f"(fit_{field}{live})"
        if root is not None:
            if buf.active != "True":
                params.append(f"(active_{field} : {guarded}({expr(buf.active, current.spec)}))")
                span += f" (active_{field}{live})"
                store += f" (active_{field}{live})"
            if isinstance(limit, str):
                if isinstance(win.length, int):
                    pos = f"(by have bound := {fit}; omega)"
                else:
                    params.append(f"(positive_{field} : {guarded}0 < ({expr(limit, current.spec)}))")
                    pos = f"(positive_{field}{live})"
                span += " " + pos
                store += " " + pos
        p = bind.pointers[field] if bind else actual(win.pointer)
        params.append(f"(addr_{field} : {guarded}{p} = {pointer} + BitVec.ofNat 64 {delta})")
        address = f"(addr_{field}{live})"
        if bind:
            address = f"(by simpa [{bind.unfold}] using {address})"
        dvd = "(by omega)" if offset_index else "(by decide)"
        terms.append(f"by {intro}exact ({span}).subspan (m := {length}) (d := {win.alignment}) {delta} {fit} {address} (by decide) {dvd}")
        if win.writable and bind:
            # Ready.sp describes the reached parent. Only use a budget at
            # the original anchor for the subcall's actual write addresses.
            if source is None:
                params.append(f"(budget_{field} : {guarded}ByteBudget E s₀ ({p}) {length})")
                write = f"(budget_{field}{live}).write j k hk"
            else:
                params.append(f"(write_{field} : {guarded}∀ j k, j + k ≤ ({length}) → "
                              f"WriteNormalOK E s₀ (({p}) + BitVec.ofNat 64 j) k)")
                write = f"write_{field}{live} j k hk"
            terms.append(f"by {intro}intro j k hk; simpa [{bind.unfold}] using {write}")
        elif win.writable:
            terms.append(f"""by
      {intro}intro j k hk
      have eq : {actual(win.pointer)} = {pointer} + BitVec.ofNat 64 {delta} := {address}
      rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact {store} ({delta} + j) k (by have bound : {delta} + ({length}) ≤ ({expr(limit, current.spec)}) := {fit}; omega)""")
    return ("\ntheorem " + label + " " + "\n    ".join(params) +
            f" :\n    {owner}.RegionWindows E P {call} := by\n  exact ⟨" +
            ",\n    ".join(terms) + "⟩\n")


def render_grants(parent, child, rows, namespace, windows, sources, *, subcall=None):
    """Use the same Window order, indexed offsets and stack depths as the joint."""
    require(windows and windows.keys() == sources.keys(), "incomplete window sources")
    require(not subcall or subcall.pointers.keys() == windows.keys(), "incomplete call pointers")
    name, target = _camel_name(parent.spec.symbol), _camel_name(child.spec.symbol)
    ns = f"{program().card}.Standalone.{name}.Incoming.{target}.Windows"
    sites = [i for i, c in parent.calls if c == child.spec.symbol]
    require(sites and len(sites) == len(set(sites)), "expected unique incoming sites")
    imports = [f"{program().card}.Standalone.{m}" for m in (name+"Entry", target+"Entry", target+"Windows")]
    if subcall:
        imports.append(subcall.module)
    text = lean_header().replace(f"{program().card}.WindowFacts", "\npublic import ".join(imports))
    text += f"\nnamespace {ns}\n"
    if subcall:
        text += f"open {subcall.opens}\n"
    text += _project(parent, child, windows, sources, namespace)
    for pc in sites:
        regs = pointers(parent.spec, rows, pc, parent.depth)
        offsets = indexed_offsets(parent.spec, child.spec, rows, pc, regs)
        text += _project(parent, child, windows, sources, namespace, (pc, regs, offsets), subcall)
    return text + f"\nend {ns}\nend\n"
