# SPDX-License-Identifier: Apache-2.0
"""Write the step proofs for one function of a program file, without a certify line.

    python3 -m tools.open_door.paths --elf F --function NAME [--cut 2 --cut 5] --out DIR

DIR/OpenDoor/NAME/Paths.lean then holds the instruction list and one theorem `pathK.body` for each way through the
code from one cut to the next. The first instruction and each return are cuts. A loop needs one more: give the number
of an instruction that every round passes, counted from 0, as a rule its first. The file says nothing about what the
function should do. The checks of the program file and of the instructions are those of the generator, unchanged.

A function that calls others needs --callee NAME for each function that it reaches, also through other callees. Each
way then also ends just before a BL, and the next way starts just after it. The BL, the called function and its RET
are not in the file: that step is yours, from the claim of the called function (PathCall.call in PathCalls.lean).

This is no pass: the statement and its proof are yours.
"""
import argparse
from dataclasses import replace
import hashlib
import pathlib
import sys

sys.path[:0] = [str(pathlib.Path(__file__).resolve().parents[1]), str(pathlib.Path(__file__).resolve().parents[2])]
from walk_gen.safety import certification, linked  # noqa: E402
from walk_gen.safety.compose import TABLE, Block, Gap, Program, check_rows, step_at  # noqa: E402
from walk_gen.safety.loop_memory import OPEN_FRAME  # noqa: E402
from walk_gen.safety.loop_paths import Path, Segment  # noqa: E402
from walk_gen.safety.transfer import memory  # noqa: E402
from tools.open_door import check, listing  # noqa: E402

LIMIT = 64


def segments(rows, cuts, calls=frozenset()):
    """Every way from a cut to the next cut or to a return. `Path` ends with a return, `Segment` before a cut. The BLs
    in `calls` are cuts at which ways end, but at which none starts."""
    found = []
    for start in (c for c in cuts if c not in calls):
        open_ways = [(start, (), ())]
        while open_ways:
            i, words, edges = open_ways.pop()
            if words and i in cuts:
                found.append(Segment("block", words, edges, i))
            elif not 0 <= i < len(rows):
                raise SystemExit(f"ERROR: instruction {words[-1]} leads out of the function")
            elif i in words:
                raise SystemExit(f"ERROR: instructions {i} to {words[-1]} form a loop without a cut: add --cut {i}")
            elif rows[i].tag == "ret":
                found.append(Path("straight", (*words, i), edges))
            elif rows[i].flow not in ("next", "jump", "branch"):
                raise SystemExit(f"ERROR: instruction {i} ({rows[i].tag}): a call or a jump through a register isn't supported here")
            else:
                for target in reversed(tuple(dict.fromkeys(rows[i].targets))):
                    chosen = edges if rows[i].flow == "next" else (*edges, (i, target))
                    open_ways.append((target, (*words, i), chosen))
            if len(found) + len(open_ways) > LIMIT:
                raise SystemExit(f"ERROR: more than {LIMIT} ways between the cuts: add a cut where ways meet")
    return tuple(found)


def moves_sp(row):
    """`add` or `sub` of a constant with SP as its target, or a load or store that moves SP. Not `sub sp, sp, xN`."""
    if row.tag in ("addImm", "subImm"):
        return row.fields[1] == 31
    return row.tag.endswith(("Pre", "Post")) and memory(row)[0] == 31


def flag_keepers(rows):
    """The branches on a register behind which an instruction still reads the flags of an earlier comparison.

    The step rules of `b` and of `stp` with SP written first forget the flags, and there is no other rule. The path would then ask for
    `none = some ...`, which nobody can prove, so it stops here. This looks past the cuts, too: the state at a cut would say `none`.
    """
    keep = set()
    for i, row in enumerate(rows):
        if row.tag not in ("cbz", "cbnz", "tbz", "tbnz", "jump", "stpPre"):
            continue
        seen, todo = set(), list(row.targets)
        while todo:
            j = todo.pop()
            if j in seen or not 0 <= j < len(rows):
                continue
            seen.add(j)
            entry = TABLE.get(rows[j].tag)
            if entry and entry.flags_in:
                if row.tag in ("jump", "stpPre"):
                    raise SystemExit(f"ERROR: instruction {j} ({rows[j].tag}) reads flags that were set before instruction {i} ({row.tag}). "
                                     "The step rule of that instruction forgets the flags, so nobody could finish the proof: not supported here")
                keep.add(i)
                break
            if rows[j].flow != "call" and not (entry and entry.flags_out):  # A called function may change the flags.
                todo.extend(rows[j].targets)
    return frozenset(keep)


def program(rows, cuts, calls=frozenset()):
    rows = tuple(rows)
    check_rows(rows)
    ways = segments(rows, cuts, calls)
    keep = flag_keepers(rows)
    reached = sorted({i for way in ways for i in way.words})
    # OPEN_FRAME: one register of 32 or 64 bits on the stack, also with write-back. The path then asks for `stackOK`, as for pairs.
    steps = {i: step_at(i, rows[i], (w for w in ways if i in w.words), frame=OPEN_FRAME) for i in reached}
    blocks = tuple(Block(i, (i,), (steps[i],), rows[i].targets) for i in reached)
    return Program(rows, None, blocks, ways, {}, frozenset().union(*(s.writes for s in steps.values())),
                   tuple(i for i in reached if rows[i].tag == "ret"), None, open_frame=True, keep_flags=keep)


def table(rows, ways, calls={}):
    """One line for each theorem: where it starts and ends, its instructions and the branches it takes. `calls` maps
    the number of each BL to the name of the called function."""
    out = []
    for k, way in enumerate(ways):
        end = (f"the call of {calls[way.stop]} at {way.stop}" if isinstance(way, Segment) and way.stop in calls else
               f"cut {way.stop}" if isinstance(way, Segment) else f"return at {way.words[-1]}")
        taken = ", ".join(f"{i} -> {j}" for i, j in way.edges) or "no branch"
        out.append(f"path{k}: from {way.words[0]} to {end}, instructions {' '.join(map(str, way.words))}; {taken}")
    for i, callee in sorted(calls.items()):
        out.append(f"call at {i}: {rows[i].tag} {callee}. Not in the file: prove this step from the claim of {callee}. "
                   f"The next way starts at {i + 1}")
    return out


def reached(elf, name, callees):
    """The functions that `name` reaches, the deepest first, and its BLs {number: name}. Every one of them must be
    named with --callee, and nothing else."""
    order, sites = [], {}

    def visit(fn, path):
        try:
            report, text = listing.describe(elf, fn)
        except ValueError as exc:
            raise SystemExit(f"ERROR: {fn}: {exc}") from None
        if text is None:
            raise SystemExit(f"ERROR: the library has no name for an instruction of {fn}, so there is no listing, "
                             "and its calls can't be read")
        for call in report["calls"]:
            names = call["names"]
            # One address may have several names (memcpy and an alias): the one given with --callee counts.
            given = [n for n in names if n in callees] if len(names) > 1 else names
            if call["tail"] or len(given) != 1:
                raise SystemExit(f"ERROR: {fn}, instruction {call['index']}: " + (
                    "a call by a plain branch at the end (a tail call) isn't supported here" if call["tail"] else
                    f"the call goes to {call['address']:#x}, which has no name" if not names else
                    f"the call goes to {call['address']:#x}, which has the names {', '.join(names)}: give exactly one of them with --callee"))
            callee = given[0]
            if fn == name:
                sites[call["index"]] = callee
            if callee in path:
                raise SystemExit(f"ERROR: {fn} calls {callee}, and {callee} reaches {fn}. Recursion isn't supported")
            if callee not in order:
                visit(callee, (*path, callee))
                order.append(callee)

    visit(name, (name,))
    missing = [c for c in order if c not in callees]
    extra = [c for c in callees if c not in order]
    if missing:
        raise SystemExit(f"ERROR: {name} reaches {missing[0]}: add --callee {missing[0]}")
    if extra:
        raise SystemExit(f"ERROR: --callee {extra[0]}: {name} does not reach it")
    return order, sites


def write(elf, name, cuts, out, loose=(), callees=()):
    if not callees:
        try:
            calls = listing.describe(elf, name)[0]["calls"]
        except (ValueError, KeyError):
            calls = []
        if calls:
            first = calls[0]
            target = first["names"][0] if first["names"] else f"{first['address']:#x}"
            raise SystemExit(f"ERROR: {name} calls {target} at instruction {first['index']}: "
                             + ("a call by a plain branch at the end (a tail call) isn't supported here" if first["tail"] else
                                f"add --callee {target}, or prove only a function without calls" if first["names"] else
                                "that address has no name, so --callee can't name it. Prove only a function without calls"))
    order, sites = reached(elf, name, callees) if callees else ((), {})
    fn = linked.load_image(elf, [*order, name])[name]
    if fn.calls and not callees:
        raise SystemExit("ERROR: this function calls others: not supported here")
    wrong = [c for c in cuts if not 0 < c < len(fn.rows)]
    if wrong:
        raise SystemExit(f"ERROR: --cut {wrong[0]}: the function has instructions 0 to {len(fn.rows) - 1}, and 0 is always a cut")
    if len(fn.rows) - 1 in sites:
        raise SystemExit(f"ERROR: the call at {len(fn.rows) - 1} is the last instruction: nothing comes back to it")
    calls = frozenset(sites)
    cuts = sorted({0, *cuts} | calls | {i + 1 for i in calls})
    loose = listing.any_address(fn.rows, loose)
    # With a new SP in the state, Lean can't compare two states: "maximum recursion depth". So state each step for any earlier state.
    plan = replace(program(fn.rows, cuts, calls), byte_aligned_loads=loose, separate=any(map(moves_sp, fn.rows)))
    fn = replace(fn, widths=tuple(1 if i in loose else w for i, w in enumerate(fn.widths)))
    text = certification._paths(f"OpenDoor.{name}", "Steps", {name: fn}, {name: plan})
    target = pathlib.Path(out) / "OpenDoor" / name / "Paths.lean"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text, encoding="utf-8")
    return table(fn.rows, plan.paths, sites), target


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--elf", required=True, type=pathlib.Path)
    parser.add_argument("--function", required=True)
    parser.add_argument("--cut", action="append", default=[], type=int, metavar="N", help="end the paths at instruction N and start new ones there; needed once in every loop; may be repeated")
    parser.add_argument("--any-address", action="append", default=[], type=int, metavar="N",
                        help="the load at instruction N may start at any address; give listing and check the same numbers")
    parser.add_argument("--callee", action="append", default=[], metavar="NAME",
                        help="a function that this one reaches by BL, also through others; give each one once")
    parser.add_argument("--out", required=True, type=pathlib.Path)
    opts = parser.parse_args()
    check.function(opts.elf.read_bytes(), opts.function)  # A wrong file or name ends here, with a clear line.
    try:
        lines, target = write(opts.elf, opts.function, opts.cut, opts.out, opts.any_address, opts.callee)
    except Gap as gap:
        raise SystemExit(f"ERROR: refused: {gap}") from None
    except ValueError as exc:
        raise SystemExit(f"ERROR: {exc}") from None
    print("\n".join(lines))
    print(f"wrote {target}\nprogram file sha256 {hashlib.sha256(opts.elf.read_bytes()).hexdigest()}\n"
          "These are step proofs, not a pass. What the function should do, and the proof of it, are still to be written.")


if __name__ == "__main__":
    main()
