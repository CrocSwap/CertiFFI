# SPDX-License-Identifier: Apache-2.0
"""Write the step proofs for one function of a program file, without a certify line.

    python3 -m tools.open_door.paths --elf F --function NAME [--cut 2 --cut 5] --out DIR

DIR/OpenDoor/NAME/Paths.lean then holds the instruction list and one theorem `pathK.body` for each way through the
code from one cut to the next. The first instruction and each return are cuts. A loop needs one more: give the number
of an instruction that every round passes, counted from 0, as a rule its first. The file says nothing about what the
function should do. The checks of the program file and of the instructions are those of the generator, unchanged.
This is no pass: the statement and its proof are yours.
"""
import argparse
from dataclasses import replace
import hashlib
import pathlib
import sys

sys.path[:0] = [str(pathlib.Path(__file__).resolve().parents[1]), str(pathlib.Path(__file__).resolve().parents[2])]
from walk_gen.safety import certification, linked  # noqa: E402
from walk_gen.safety.compose import Block, Gap, Program, check_rows, step_at  # noqa: E402
from walk_gen.safety.loop_memory import OPEN_FRAME  # noqa: E402
from walk_gen.safety.loop_paths import Path, Segment  # noqa: E402
from walk_gen.safety.transfer import memory  # noqa: E402
from tools.open_door import check, listing  # noqa: E402

LIMIT = 64


def segments(rows, cuts):
    """Every way from a cut to the next cut or to a return. `Path` ends with a return, `Segment` before a cut."""
    found = []
    for start in cuts:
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


def program(rows, cuts):
    rows = tuple(rows)
    check_rows(rows)
    ways = segments(rows, cuts)
    reached = sorted({i for way in ways for i in way.words})
    # OPEN_FRAME: one register of 32 or 64 bits on the stack, also with write-back. The path then asks for `stackOK`, as for pairs.
    steps = {i: step_at(i, rows[i], (w for w in ways if i in w.words), frame=OPEN_FRAME) for i in reached}
    blocks = tuple(Block(i, (i,), (steps[i],), rows[i].targets) for i in reached)
    return Program(rows, None, blocks, ways, {}, frozenset().union(*(s.writes for s in steps.values())),
                   tuple(i for i in reached if rows[i].tag == "ret"), None, open_frame=True)


def table(rows, ways):
    """One line for each theorem: where it starts and ends, its instructions and the branches it takes."""
    out = []
    for k, way in enumerate(ways):
        end = f"cut {way.stop}" if isinstance(way, Segment) else f"return at {way.words[-1]}"
        taken = ", ".join(f"{i} -> {j}" for i, j in way.edges) or "no branch"
        out.append(f"path{k}: from {way.words[0]} to {end}, instructions {' '.join(map(str, way.words))}; {taken}")
    return out


def write(elf, name, cuts, out, loose=()):
    fn = linked.load_image(elf, [name])[name]
    if fn.calls:
        raise SystemExit("ERROR: this function calls others: not supported here")
    wrong = [c for c in cuts if not 0 < c < len(fn.rows)]
    if wrong:
        raise SystemExit(f"ERROR: --cut {wrong[0]}: the function has instructions 0 to {len(fn.rows) - 1}, and 0 is always a cut")
    cuts = sorted({0, *cuts})
    loose = listing.any_address(fn.rows, loose)
    # With a new SP in the state, Lean can't compare two states: "maximum recursion depth". So state each step for any earlier state.
    plan = replace(program(fn.rows, cuts), byte_aligned_loads=loose, separate=any(map(moves_sp, fn.rows)))
    fn = replace(fn, widths=tuple(1 if i in loose else w for i, w in enumerate(fn.widths)))
    text = certification._paths(f"OpenDoor.{name}", "Steps", {name: fn}, {name: plan})
    target = pathlib.Path(out) / "OpenDoor" / name / "Paths.lean"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text, encoding="utf-8")
    return table(fn.rows, plan.paths), target


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--elf", required=True, type=pathlib.Path)
    parser.add_argument("--function", required=True)
    parser.add_argument("--cut", action="append", default=[], type=int, metavar="N", help="end the paths at instruction N and start new ones there; needed once in every loop; may be repeated")
    parser.add_argument("--any-address", action="append", default=[], type=int, metavar="N",
                        help="the load at instruction N may start at any address; give listing and check the same numbers")
    parser.add_argument("--out", required=True, type=pathlib.Path)
    opts = parser.parse_args()
    check.function(opts.elf.read_bytes(), opts.function)  # A wrong file or name ends here, with a clear line.
    try:
        lines, target = write(opts.elf, opts.function, opts.cut, opts.out, opts.any_address)
    except Gap as gap:
        raise SystemExit(f"ERROR: refused: {gap}") from None
    except ValueError as exc:
        raise SystemExit(f"ERROR: {exc}") from None
    print("\n".join(lines))
    print(f"wrote {target}\nprogram file sha256 {hashlib.sha256(opts.elf.read_bytes()).hexdigest()}\n"
          "These are step proofs, not a pass. What the function should do, and the proof of it, are still to be written.")


if __name__ == "__main__":
    main()
