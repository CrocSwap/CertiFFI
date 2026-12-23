# SPDX-License-Identifier: Apache-2.0
"""Assemble Lean proof terms for a reached call. No symbol lookup or defaults
for missing evidence. Argument and window callbacks follow the row's order.
"""


def _term(x):
    if not isinstance(x, str) or not x.strip():
        raise ValueError("missing Lean expression")
    return "(" + x.strip() + ")"


def _members(n, term):
    if not isinstance(n, int) or n < 0:
        raise ValueError("invalid row length")
    lines = []
    for j in range(n):
        lines.append("      refine List.forall_mem_cons.mpr ⟨" + term(j) + ", ?_⟩")
    lines.append("      exact fun _ mem => False.elim (List.not_mem_nil mem)")
    return lines


def emit_ready(*, row, nargs, nwindows, sp, args, windows, aligned, frame,
               context="ctx", index="0", prefix="p", reached="p.cursor",
               guard="Or.inl rfl", bound="by decide", name="ready"):
    """Return one local declaration in a tactic block. The projection proofs
    refer to live registers. For each window pass its local guard to windows.
    A length mismatch leaves an ill-typed List proof, including an omitted tail.
    """
    lines = [
        f"  have {name} : Assembly.Ready {_term(context)} {_term(row)} "
        f"{_term(index)} {_term(prefix)} := by",
        f"    refine ⟨{_term(reached)}, {_term(guard)}, ⟨{_term(bound)}, rfl, "
        f"{_term(sp)}, ?_⟩, {_term(aligned)}, {_term(frame)}, ?_⟩",
        "    ·",
        *_members(nargs, lambda j: "⟨by decide, " + _term(args(j)) + "⟩"),
        "    ·",
        *_members(nwindows, lambda j: "fun enabled => " + _term(windows(j, "enabled"))),
    ]
    return "\n".join(lines) + "\n"

def _window(row, prefix, context, index, bound, memory, roots, j, key, enabled, shape=None):
    if type(key) is not int or key < 0 or key not in roots:
        raise ValueError(f"unbound window root {key!r}")
    src = roots[key]
    bias = src["size"] if key == 0 else 0
    if key >= 32 and src["reg"] is None:
        # The registered placement must reduce to the allocation base.
        root = f"(BitVec.add_zero {_term(src['base'])}).symm"
    else:
        reg = _term(src["reg"])
        root = reg if key == 0 else f"({reg}.trans (BitVec.add_zero _).symm)"
    access = src["write"]
    if access is None:
        grant = "(fun bad => False.elim (bad rfl))"
    else:
        write = _term(access) + (".write" if key == 0 else "")
        grant = f"(fun _ => {write})"
    r = _term(row)
    w = f"({_term(shape) if shape is not None else r}.windows[{j}]'(by decide))"
    fit, align = "(by decide)", "(by decide)"
    if shape is not None:
        fit = "(Range.Slice.fits_constant rfl (by decide))"
        align = "(Range.Slice.aligned_constant rfl (by decide))"
    return (f"Assembly.window (i := {_term(index)}) (count := {r}.count) "
            f"(x := {_term(context)}.root {_term(prefix)}.site.entry {key}) "
            f"{_term(prefix)}.site {w} {bias} {_term(bound)} "
            f"{_term(src['span'])} {root} {fit} {align} (by decide) "
            f"{_term(memory)}.normal (fun _ => {_term(memory)}.present) {grant}")


def emit_segment(*, row, roots, window_roots, sp_offset, depth, sp, args,
                 memory="mem", context="ctx", index="0", prefix="p",
                 reached="p.cursor", guard="Or.inl rfl", bound="by decide", name="ready",
                 dynamic_count=None):
    """Project a snapshot and indexed allocations to live call obligations.

    roots maps each entry root to its span, reg equation, size and optional
    write projection. Root zero has a ByteBudget and points to the top.
    Remaining roots have subwindow permissions and point to the start.
    The kernel checks the slot, permissions, bound and each actual equation.
    With dynamic_count, row is the uninstantiated Nat → Row. All windows
    must be constant and bound must apply at the actual iteration.
    """
    shape = None
    if dynamic_count is not None:
        # Use a closed instance for static fields. Lean checks that they
        # match the actual indexed row and that every stride is zero.
        shape = f"{_term(row)} 1"
        row = f"{_term(row)} {_term(dynamic_count)}"
    stack = roots[0]
    size = stack["size"]
    if (any(type(x) is not int for x in (size, depth, sp_offset))
            or size < 0 or depth < 0 or size + sp_offset > size
            or depth > size + sp_offset):
        raise ValueError("stack depth outside entry budget")
    slot, rem = divmod(size + sp_offset - depth, 16)
    if rem or depth % 16:
        raise ValueError("unaligned stack or frame")
    p = _term(prefix)
    hs, hf = name + "SP", name + "Frame"
    setup = (f"  have {hs} := {p}.snap.2.2.1.trans {_term(sp)}\n"
             f"  have {hf} := Assembly.stack {p}.site {_term(shape or row)} {slot} "
             f"{_term(stack['write'])} {_term(stack['reg'])} {hs} "
             f"(by decide) (by decide) (by decide)\n")
    return setup + emit_ready(
        row=row, nargs=len(args), nwindows=len(window_roots), sp=hs,
        args=lambda j: f"by rw [{p}.snap.2.1]; exact {_term(args[j])}",
        windows=lambda j, enabled: _window(row, prefix, context, index, bound, memory,
                                           roots, j, window_roots[j], enabled, shape),
        aligned=hf + ".1", frame=hf + ".2", context=context, index=index, prefix=prefix,
        reached=reached, guard=guard, bound=bound, name=name)
