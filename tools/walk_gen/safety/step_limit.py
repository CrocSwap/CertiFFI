# SPDX-License-Identifier: Apache-2.0
"""The lines of a pass about the number of instructions (D4208).

Acceptance computes one upper limit for each function and proves it for every uninterrupted run (`always` in
accept.lean, `Claim.Always` in StepLimit.lean). The words here say no more than that theorem."""
import re

from ..encodings import require

_NAME = re.compile(r"\((\w+):")
_ARRAY = re.compile(r"\((\w+):(?:ro|rw|wo)Array")
HEAD = "LIMIT ON INSTRUCTIONS"
COUNTED = "The return instruction is counted{}."
# matrix.TIME follows directly: nothing about time, and not constant-time.
NOT = ("In our model this holds for every run without interruption, if the call meets the CONDITIONS below. The limit can be higher than "
       "what the function needs. It counts instructions and is no limit on time or cycles.")
NONE = {"decreases": "none shown. For a proof by hand, and for a loop with a `decreases` line, the tool has no useful limit yet"}
MISSING = "none shown. The tool found none. This is a gap in the tool, not a fault found in your function"


def letter(line):
    """`n`, or another letter if a parameter has that name."""
    taken = set(_NAME.findall(line))
    return next(x for x in ("n", "m", "k", "count", "elements", "number_of_elements") if x not in taken)


def formula(limit, line):
    """The limit in the names of the certify line, which comes without spaces."""
    a, b = limit["constant"], limit["each"]
    if not b:
        return f"at most {a} until the call returns"
    array = _ARRAY.search(line)
    require(array, "a limit for each element needs an array in the certify line")
    n = letter(line)
    return f"at most {a} + {b} * {n} until the call returns, where {n} is the number of elements of `{array[1]}`"


def lines(report):
    """One line for each function, then what the limit is not. "" for a report without limits."""
    limits = report["accepted"].get("limits", ())
    if not limits:
        return ""
    interface = report["accepted"].get("interface", ())
    require(len(limits) == len(interface), "a limit is needed for each certify line")
    several = len(limits) > 1
    require(all(line.partition("(")[0].endswith("." + x["symbol"]) for x, line in zip(limits, interface)),
            "a limit stands at another function")
    said = [NONE.get(x["why"], MISSING) if "why" in x else formula(x, line)
            for x, line in zip(limits, interface, strict=True)]
    body = "".join(f"\n- `{x['symbol']}`: {text}." for x, text in zip(limits, said)) if several else f" {said[0]}."
    if all("why" in x for x in limits):
        return f"{HEAD}:{body}\n"
    calls = ", and so are the instructions of the functions that are called" if report.get("calls") else ""
    return f"{HEAD}:{body}{chr(10) if several else ' '}{COUNTED.format(calls)} {NOT}\n"
