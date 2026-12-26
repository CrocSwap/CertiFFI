# SPDX-License-Identifier: Apache-2.0
"""Row 59 (D3949): the part of a result that a pass does not check, in R3's words (4242).

Every pass says it: a line that came only when the code writes X1 would make its own absence misleading, since a
second half can pass through X1 unwritten (R1 3304). Read from the accepted certify lines; nothing here enters a proof."""

import re

_RESULT = re.compile(r"^certify(?:\w+\.)*(\w+)\(.*\)returns(void|(?:\w+[@:])?x(\d+))")

# Row 61: the ELF does not hold the return type of the source, so the tool can't see that a caller reads fewer bits.
# A scalar function also gets a hint which clause to use. The other forms don't have all of them.
_SCALAR = re.compile(r"^certify(?:\w+\.)*(\w+)\((?!.*:(?:ro|rw|wo)(?:Array|Table)).*\)returns")
_WORD = re.compile(r"^certify(?:\w+\.)*(\w+)\(.*\)returnsx\d+frame")
FEWER = ("the return type in your source has fewer than 64 bits, such as `int` or `uint8_t`, the caller sees only its "
         "low bits: for `uint8_t`, a certified 300 is 44.")
FEWER_USE = " Then use `returns U32`, `returns U16` or `returns U8`."
BYTES = ("If its return type has 8 or 16 bits, such as `uint8_t`, the caller sees only its low bits: "
         "for `uint8_t`, a certified 300 is 44.")
BYTES_USE = " Then use `returns U16` or `returns U8`."
BYTE = ("If its return type has only 8 bits, such as `uint8_t`, the caller sees only the low 8 bits: "
        "a certified 300 is 44. Then use `returns U8`.")


# R3 last-package.txt no. 6.
BOOL = (" If your function returns a C or Rust `bool`, the value must be 0 or 1. The tool does not check that your model "
        "gives only these. Check this yourself.")


def wider(bits, reg):
    """What a caller reads if its return type has more bits than the clause (reader no. 31, R3 633d)."""
    kinds, clauses = {"8": ("`uint16_t` or `int`", "`returns U16`, `returns U32` or "),
                      "16": ("`int` or a pointer", "`returns U32` or "),
                      "32": ("`uint64_t` or a pointer", "")}[bits]
    return (f"If your return type has more than {bits} bits, such as {kinds}, the caller reads bits that this pass has "
            f"not checked. Then use {clauses}`returns x{reg}`.")


def seen(bits, hint):
    """What the caller of a function with `returns U<bits>` sees if its return type is still smaller."""
    return {"32": " " + BYTES + BYTES_USE * hint, "16": " " + BYTE}.get(bits, "")


def scalars(report):
    """The functions of a pass that may say `returns U32`, `U16` or `U8`: all arguments are plain values, there is no
    value loop, and no function of the pass calls them with `bl` (known_return refuses a narrow result there)."""
    if report.get("abi") in ("values", "hand"):
        return set()
    return {m[1] for line in report["accepted"].get("interface", ()) if (m := _SCALAR.match(line))
            } - set(report.get("bl_targets", ()))


def narrower(report):
    """One line for the functions that say `returns x0`; one for each kind if a file has several kinds."""
    lines, plain = report["accepted"].get("interface", ()), scalars(report)
    found = [m[1] for line in lines if (m := _WORD.match(line))]
    out = []
    for hint in (True, False):
        names = [f"`{fn}`" for fn in found if (fn in plain) == hint]
        if names:
            who = names[0] if len(names) == 1 else ", ".join(names[:-1]) + " and " + names[-1]
            out.append(("If " if len(names) == len(lines) else f"For {who}: if ") + FEWER + FEWER_USE * hint + "\n")
    return "".join(out)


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
                "`Result` or slice, a part of the result can be in X1. This tool can't check that part. Check it in another way, "
                "such as a test.")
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
