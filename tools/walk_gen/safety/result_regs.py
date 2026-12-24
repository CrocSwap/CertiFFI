# SPDX-License-Identifier: Apache-2.0
"""Row 59 (D3949): the part of a result that a pass does not check, in R3's words (4242).

Every pass says it: a line that came only when the code writes X1 would make its own absence misleading, since a
second half can pass through X1 unwritten (R1 3304). Read from the accepted certify lines; nothing here enters a proof."""

import re

_RESULT = re.compile(r"^certify(?:\w+\.)*(\w+)\(.*\)returns(void|(?:\w+[@:])?x(\d+))")


def results(interface):
    """{function: result register, or None for returns void} from the accepted certify lines."""
    found = {}
    for line in interface:
        if m := _RESULT.match(line):
            found[m[1]] = None if m[2] == "void" else int(m[3])
    return found


def _text(kind, who):
    """`who`: "your function", a name in backquotes, or "such a function"."""
    if kind == "x0":
        return ("this pass says nothing about X1. If " + who + " returns a single number or address of up to 8 bytes, "
                "it returns nothing in X1. If it returns a struct, a pair, a 128-bit number, or a Rust `Option`, "
                "`Result` or slice, a part of the result can be in X1, and that part is not checked.")
    return f"this pass says nothing about a return value. If {who} returns one, for example a status, it is not checked."


def lines(report):
    """The lines of row 59 for a pass, or "". With several functions of one kind, the plain line; else one line for
    each kind, naming its functions once."""
    found = results(report["accepted"].get("interface", ()))
    groups = {}
    for fn, reg in found.items():
        if reg in (0, None):
            groups.setdefault("x0" if reg == 0 else "void", []).append(fn)
    if not groups:
        return ""
    if len(groups) == 1 and sum(len(v) for v in groups.values()) == len(found):
        text = _text(next(iter(groups)), "your function")
        return text[0].upper() + text[1:] + "\n"
    out = []
    for kind in ("x0", "void"):
        if kind in groups:
            names = [f"`{fn}`" for fn in groups[kind]]
            who = names[0] if len(names) == 1 else ", ".join(names[:-1]) + " and " + names[-1]
            out.append(f"For {who}: " + _text(kind, names[0] if len(names) == 1 else "such a function"))
    return "".join(line + "\n" for line in out)
