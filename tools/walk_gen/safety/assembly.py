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
