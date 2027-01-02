# SPDX-License-Identifier: Apache-2.0
"""A `brk` of the checked function as an end of the statement (--trap N, `traps` in the header of the joint claim). The claim says that the run ARRIVES AT the brk, for exactly the calls for which `value` says so, and
nothing about what happens from there on. What Lean proves: `ExitsOutside` (a BRK of our own code stands there) and `exact` (for each call the trap or another end, never both). Here: the numbers, and the words."""

CODE = 7            # The exit code of `check` if the function can arrive at a trap. It goes before 4, for a script that lets 4 through doesn't know of traps.


def is_brk(word):
    return word & 0xffe0001f == 0xd4200000


def wanted(numbers, name, code, before=0):
    """What the judge must know of each trap, in the order of --trap, behind `before` exits. `code`: (address, words) of the function of the statement."""
    start, words = code
    for n in numbers:
        if not 0 <= n < len(words):
            raise SystemExit(f"ERROR: --trap {n}: {name} has {len(words)} instructions, counted from 0")
        if not is_brk(words[n]):
            raise SystemExit(f"ERROR: --trap {n}: instruction {n} of {name} is no brk. Its word is {words[n]:#010x}")
    if again := sorted({n for n in numbers if numbers.count(n) > 1}):
        raise SystemExit(f"ERROR: --trap {again[0]} is given twice")
    return [dict(name=f"the brk at instruction {n} of {name}", start=start + 4 * n, trap=True, at=n, imm=words[n] >> 5 & 0xffff, number=before + k) for k, n in enumerate(numbers)]


def verdict(never):
    """Behind the first line of the answer."""
    return "\nNO COVERED CALL RETURNS: each one arrives at a trap or an exit." if never else "\nTHE FUNCTION CAN ARRIVE AT A TRAP."


def last_words(never, conditional):
    """The last line, for people and scripts, behind `VERDICT: `. What is special comes first: `checked` or `conditional` at the start means one of the library's claims, without a trap."""
    return ("no covered call returns" if never else "can arrive at a trap") + (", conditional" if conditional else ", checked")


class Ended(int):
    """The exit code, with the words of the last line."""
    words = ""


def code(never, conditional):
    out = Ended(CODE)
    out.words = last_words(never, conditional)
    return out


def lines(traps, name, untold, limited, assumed=(), may_end=()):
    """One paragraph for each trap. `untold`: the numbers in `exits` at which memory is not told. `limited`: `allowed` leaves calls out. `assumed`: the assumed functions. `may_end`: those that may end the program instead of coming back."""
    out = []
    for x in traps:
        out.append(" ".join(filter(None, [
            f"CAN ARRIVE AT A TRAP: instruction {x['at']} of {name}, brk #{x['imm']}, at {x['start']:#x}, for exactly those calls for which the statement says `.leaves {x['number']}` (number {x['number']} in `exits`).",
            "For every other covered call it does not get there.",
            "This is so if the assumed functions come back." if may_end else "",
            "Of calls that `allowed` leaves out nothing is said: they can arrive there, too." if limited else "",
            "The result ends there, before the brk is carried out. What happens from there on is not part of this result. Linux normally ends the program.",
            "Whether it gets there can hang on what the assumed functions answer." if assumed else "",
            "What stands then in the memory that the statement names is not described." if x["number"] in untold else ""])))
    return out
