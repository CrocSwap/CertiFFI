# SPDX-License-Identifier: Apache-2.0
"""Write the step proofs for one function of a program file, without a certify line.

    python3 -m tools.open_door.paths --elf F --function NAME [--cut 2 --cut 5] --out DIR

DIR/OpenDoor/NAME/Paths.lean then holds the instruction list and one theorem `pathK.body` for each way through the
code from one cut to the next. The first instruction and each return are cuts. A loop needs one more: give the number
of an instruction that every round passes, counted from 0, as a rule its first. The file says nothing about what the
function should do. The checks of the program file and of the instructions are those of the generator, unchanged.

A function that calls others: a way that comes to a call is left out, and the first lines of the output name it. The call
stays in the listing, and no theorem is written for the way. So nothing is said about calls that take it: your statement
must exclude them by a condition, or your proof must show that the branch to it is never taken.

If you need the call, give --callee NAME for each function that it reaches, also through other callees. Each
way then also ends just before a BL, and the next way starts just after it. The BL, the called function and its RET
are not in the file: that step is yours, from the claim of the called function (PathCall.call in PathCalls.lean).
A function may also end with a jump (B) into another function, a tail call. The way ends just before the jump, and no way
starts behind it: the called function returns to the caller of this one (PathCall.jumpWorksAll in JointJumpArrays.lean). With
--callee every call must be named: give --never NAME for one whose ways are to be left out (__stack_chk_fail, abort).
Without a proof of the callee, --cut N at the call ends the way there and starts the next behind it.

A `switch` that jumps through a table of the program file: name the table with --constant NAME=ADDRESS:BYTES. The entries are read from the file, and a
way starts at each place to which one of them leads (jump_table.py).

An instruction that uses a vector register is no part of a way: the way ends before it, and the next one starts behind it. Instruction N has the
theorem `vectorN.step`. The same holds for some rare instructions on ordinary registers, such as LDAR or a barrier: `singleN.step`. `SimdRecord.Contract.lift l keeps (fun _ l => pathK.body l ...) v` brings a way into the same form, and
`Contract.seq` joins the two. In a function that signs its return address `keeps` is another check, and `Contract.liftSigned` takes the place of `Contract.lift`.

This is no pass: the statement and its proof are yours.
"""
import argparse
from dataclasses import replace
import hashlib
import pathlib
import shlex
import sys
from types import SimpleNamespace

sys.path[:0] = [str(pathlib.Path(__file__).resolve().parents[1]), str(pathlib.Path(__file__).resolve().parents[2])]
from walk_gen.safety import certification, linked  # noqa: E402
from walk_gen.safety.compose import BY_HAND, SIGNING, TABLE, Block, Gap, Program, check_rows, step_at  # noqa: E402
from walk_gen.safety.loop_memory import OPEN_FRAME, far_store  # noqa: E402
from walk_gen.safety.loop_paths import Path, Segment  # noqa: E402
from walk_gen.safety.transfer import memory  # noqa: E402
from walk_gen.encodings import decode  # noqa: E402
from walk_gen.render import operand  # noqa: E402
from walk_gen.safety.compose import ENCODINGS  # noqa: E402
from tools.open_door import alignment, called_through, check, code_address, constants, cut_long, jump_table, listing, more_forms, naming, outer, own_names, ranges, shifted, stack_guard, stubs, trap_ends, vectors  # noqa: E402

LIMIT = 64
TOTAL_LIMIT = 400
JOINT = ("Linux may load this file at any address, and the code uses a function whose behaviour is only assumed, a variable, the address of a function, an address of the file at a place that the loader writes, a call or jump through a register, or a call of itself. Only the joint claim (CertifiedJoint) has room for that. "
         "Give `check` the same options and --joint.")


def from_the_file(outside, lines):
    """Does the code use an address of the file as a number, or a place that the loader writes (`outside`: the names after --outer)? Only the joint claim takes these."""
    return bool(outside) or any(line.startswith(("LINK:", "ADDRESS ALONE:", "ADDRESS OF A FUNCTION:")) for line in lines)


def trap_line(fn, row, jumps=()):
    """What paths and check say of a BRK to which a way leads. `row`: an instruction of the listing's report. `jumps`: no way leads there if these jumps of a `switch` go only
    where the named entries of their tables lead. The author says how long a table is, and nobody checks that it is the whole one. So the reader gets this line then, too."""
    goes = f"jump at {jumps[0]} goes" if len(jumps) == 1 else f"jumps at {' and '.join(map(str, jumps))} go"
    way = f"A way may lead there: the {goes} through a table, and only the entries named with --constant were looked at" if jumps else "A way leads there"
    return (f"TRAP: instruction {row['index']} of {fn} is BRK #{row['fields'][0]}. {way}. The statement must leave out every call that gets there. "
            f"So this result doesn't say that {fn} never stops at a trap.")


def segments(rows, cuts, calls=frozenset(), never=frozenset(), left=None):
    """Every way from a cut to the next cut or to a return. `Path` ends with a return, `Segment` before a cut. The BLs
    in `calls` are cuts at which ways end, but at which none starts. A way that comes to an instruction in `never` or to a BRK is
    left out and goes into the list `left` with its branches."""
    found, left = [], [] if left is None else left
    for start in (c for c in cuts if c not in calls):
        before = len(found) + len(left)
        open_ways = [(start, (), ())]
        while open_ways:
            i, words, edges = open_ways.pop()
            if i in never:
                left.append(((*words, i), edges))
            elif words and i in cuts:
                found.append(Segment("block", words, edges, i))
            elif not 0 <= i < len(rows):
                raise SystemExit(f"ERROR: instruction {words[-1]} leads out of the function")
            elif i in words:
                raise SystemExit(f"ERROR: instructions {i} to {words[-1]} form a loop without a cut: add --cut {i}")
            elif rows[i].tag == "brk":
                if not words:
                    raise SystemExit(f"ERROR: instruction {i}: BRK #{rows[i].fields[0]} raises a breakpoint exception. There is no step, so no way can start here")
                left.append(((*words, i), edges))       # Left out as at a call in `never`: a proof must show that no covered run comes here.
            elif rows[i].tag == "ret":
                found.append(Path("straight", (*words, i), edges))
            elif rows[i].flow not in ("next", "jump", "branch"):
                raise SystemExit(f"ERROR: instruction {i} ({rows[i].tag}): a call or a jump through a register isn't supported here")
            else:
                for target in reversed(tuple(dict.fromkeys(rows[i].targets))):
                    chosen = edges if rows[i].flow == "next" else (*edges, (i, target))
                    open_ways.append((target, (*words, i), chosen))
            # Each pending branch already costs at least one way. Include ways left out at calls.
            total = len(found) + len(left) + len(open_ways)
            if total - before > LIMIT:
                raise SystemExit(f"ERROR: more than {LIMIT} ways from cut {start}: add a cut behind it where several ways meet")
            if total > TOTAL_LIMIT:
                raise SystemExit(f"ERROR: more than {TOTAL_LIMIT} ways in the function: cut where many ways meet, take out cuts that you don't need, or split the function")
    return tuple(found)


def moves_sp(row):
    """`add` or `sub` of a constant with SP as its target, or a load or store that moves SP. Not `sub sp, sp, xN`."""
    if row.tag in ("addImm", "subImm"):
        return row.fields[1] == 31
    if vectors.is_apart(row):           # It stands in no way.
        return False
    return row.tag.endswith(("Pre", "Post")) and memory(row)[0] == 31


def flag_keepers(rows, used):
    """The branches on a register behind which an instruction still reads the flags of an earlier comparison.

    The step rules of `b` and of `stp` with SP written first forget the flags, and there is no other rule. The path would then ask for
    `none = some ...`, which nobody can prove, so it stops here. This looks past the cuts, too: the state at a cut would say `none`.
    Only the instructions in `used` count: a way that is left out needs no flags.
    """
    keep = set()
    for i in used:
        row = rows[i]
        if row.tag not in ("cbz", "cbnz", "tbz", "tbnz", "jump", "stpPre"):
            continue
        seen, todo = set(), list(row.targets)
        while todo:
            j = todo.pop()
            if j in seen or j not in used:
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


NOP, SETS_FLAGS = 0xD503201F, 0xF10003FF      # the second: cmp sp, #0


def program(rows, cuts, calls=frozenset(), never=frozenset(), left=None):
    """The vector instructions of `rows` and the single ones must be in `calls`, too: no way goes through one, and `vectors.step` writes their steps."""
    apart = frozenset(i for i, row in enumerate(rows) if vectors.is_apart(row))
    if not apart <= frozenset(calls) or any(vectors.decode(i, rows[i].word) != rows[i] for i in apart):
        raise ValueError("a vector instruction or a single one inside a way, or one that was not read from its word")
    # Here another instruction stands in its place, which does the same to the flags: a NOP, or for a comparison one that writes them.
    rows = tuple(decode("paths", i, SETS_FLAGS if vectors.is_compare(row) else NOP, ENCODINGS) if i in apart else row for i, row in enumerate(rows))
    check_rows(rows, extra=listing.extra)
    ways = segments(rows, cuts, calls, never, left)
    if apart:       # The return itself is no step of a way, so nothing is left of a way that has only the return.
        ways = tuple(way for way in ways if isinstance(way, Segment) or len(way.words) > 1 or way.words[0] - 1 not in apart)
    reached = sorted({i for way in ways for i in way.words})
    keep = flag_keepers(rows, sorted({*reached, *apart}))
    # OPEN_FRAME: one register of 32 or 64 bits on the stack, also with write-back. The path then asks for `stackOK`, as for pairs.
    steps = {i: step_at(i, rows[i], (w for w in ways if i in w.words), frame=OPEN_FRAME) for i in reached}
    blocks = tuple(Block(i, (i,), (steps[i],), rows[i].targets) for i in reached)
    return Program(rows, None, blocks, ways, {}, frozenset().union(*(s.writes for s in steps.values())),
                   tuple(i for i in reached if rows[i].tag == "ret"), None, open_frame=True, keep_flags=keep)


def kind(row):
    """How the names of the theorem and the lines for the reader call an instruction that stands in no way."""
    return "vector" if vectors.is_vector(row) else "single"


def table(rows, ways, calls={}, signers=(), signed_self=False, outside={}, leaving={}, switches={}, pc=0, moved=False):
    """One line for each theorem: where it starts and ends, its instructions and the branches it takes. `calls` maps
    the number of each call to the name of the called function. `outside`: {number: stubs.Stub} of those that go to another library. `leaving`: {number: address} of the jumps and calls at which the statement may end.
    `switches`: {number: jump_table.Jump, or the reason why it was not read} of each `br`."""
    out = []
    for k, way in enumerate(ways):
        end = (f"the {'jump into' if rows[way.stop].tag in ('jump', 'br') else 'call of'} {calls[way.stop]} at {way.stop}" if isinstance(way, Segment) and way.stop in calls else
               f"the {kind(rows[way.stop])} instruction {way.stop}" if isinstance(way, Segment) and vectors.is_apart(rows[way.stop]) else
               f"cut {way.stop}" if isinstance(way, Segment) else f"return at {way.words[-1]}")
        taken = ", ".join(f"{i} -> {j}" for i, j in way.edges) or "no branch"
        out.append(f"path{k}: from {way.words[0]} to {end}, instructions {' '.join(map(str, way.words))}; {taken}")
    for i, row in enumerate(rows):
        if vectors.is_apart(row):
            out.append(f"{kind(row)}{i}: from {i} to {i + 1}, instruction {i} ({' '.join([row.form, ', '.join(vectors.registers(row))]).strip()})")
    for i, callee in sorted(calls.items()):
        if i in leaving:
            what, rule = ("a call (BL) of", "Joint.Rest.leaveCall in JointClaimExitCall.lean") if rows[i].tag == "bl" else ("a jump into", "Joint.Rest.leave in JointClaimExits.lean")
            out.append(f"exit at {i}: {what} {callee} at {leaving[i]:#x}, where the statement may end. This step comes from {rule}, "
                       "the first step from Joint.Rest.ends_exit. No way starts behind it, and nothing is claimed about what runs there. The header needs `exits`, with this address first, and `steps` must be `none`"
                       + (f". `{'callOutOK_shift' if rows[i].tag == 'bl' else 'tailOK_shift'}` in JointClaimExitMoved.lean proves that the {'BL' if rows[i].tag == 'bl' else 'jump'} leads there at every load address" if moved else ""))
            continue
        if i in outside:
            stub = outside[i]
            if stub.slot is None:
                how = "the statement must name the library's contract for it (`.library .errnoLocation`)" if stub.name in stubs.OWN else "the statement must describe it (`.described`)"
                out.append(f"call at {i}: {rows[i].tag} {stub.name}, at {stub.at:#x} in the file. What it does is only assumed: {how}, and nobody compares its code. "
                           f"This step comes from that assumption. {'No way starts behind it' if rows[i].tag != 'bl' else f'The next way starts at {i + 1}'}")
                continue
            unread = f"Another file can take over this name, and the code of {callee} is not compared" if getattr(stub, "own", None) is not None else f"The code of {callee} is not in this file"
            out.append(f"call at {i}: {rows[i].tag} {stub}, through the stub at {stub.at:#x}, which reads its address from {stub.slot:#x}. {unread}, so what it does "
                       f"is only assumed: the statement must say it. This step comes from that assumption. " + (f"The next way starts at {i + 1}" if rows[i].tag == "bl" else
                       "No way starts behind it: the function ends with this jump. Its place stands in `jumps` of the assumption. For a function that may make system calls the step is HeapRest.tail in JointHeapTail.lean"))
            continue
        if isinstance(switches.get(i), jump_table.Jump):
            out.append(jump_table.told(i, switches[i], pc, sorted({j for j in switches[i].lands if rows[j].tag == "brk"})))
            continue
        if rows[i].tag in ("br", "blr"):
            out.append(f"{'jump' if rows[i].tag == 'br' else 'call'} at {i}: {rows[i].tag}, to {callee}. No code is known for it, so what it does is only assumed: the statement must say it, "
                       f"and where the address comes from (`Entry.behind`). This step comes from that assumption. {'No way starts behind it' if rows[i].tag == 'br' else f'The next way starts at {i + 1}'}. "
                       + "If it leads into the compared code instead, name the place in `lands` of the joint claim: the rules are in JointClaimLand.lean" + (", and `--cut` at that place starts a way there" if rows[i].tag == "br" else "")
                       + (f". Not read as a jump through a table: {switches[i]}" if i in switches else ""))
            continue
        rule = (f" (SignedCall.{'callWorksSignedKeepKey' if callee in signers else 'callWorksKeepKey'}, using " +
                (f"word_key {i}" if signed_self else "Pac.keyOk_of_check") + " to keep Pac.SameKey)" if signers else "")
        out.append(f"call at {i}: {rows[i].tag} {callee}. Not in the file: prove this step from the claim of {callee}{rule}. "
                   f"The next way starts at {i + 1}" if rows[i].tag == "bl" and i + 1 < len(rows) else
                   f"jump at {i} into {callee}, which returns to the caller of this function. Not in the file: prove this step from the claim of "
                   f"{callee}. Before it x30 must hold the return address again, and the stack of this function must be given back" if rows[i].tag == "jump" else
                   f"call at {i}: {rows[i].tag} {callee}. Not in the file, and no way starts behind it")
    return out


def unfit_stub(file, functions, wanted):
    """Why a call of `wanted` that stands in one of these functions can't be used, or "" if there is none. `file`: a shifted.File."""
    for fn in functions:
        start, words = file.read_one(fn)
        for i, word in enumerate(words):
            if word >> 26 not in (0b100101, 0b000101):
                continue
            to = start + 4 * (i + (word & (1 << 26) - 1) - ((word >> 25 & 1) << 26))
            if stubs.name(file, to) != wanted:
                continue
            try:
                stubs.at(file, to)
            except ValueError as why:
                return f"instruction {i} of {fn} {'calls it' if word >> 31 else 'jumps to it at the end'}, but {why}"
    return ""


def reached(elf, name, callees, never=(), assumed=(), asked=(), *, book=None, edges=None, library=(), outside=None, places=(), allow_never=True, described=(), exits=(), leaving=None, loose=None, again=None, stray=None, foreign=None, traps=None, ends=()):
    """The functions that `name` reaches, the deepest first, and its calls {number: name}, by BL or by a jump at the end. With callees every one of them
    must be named, and nothing else. Without callees every call of `name` is left out. A call of a function in `never` is left out, too. Third result: the calls left out,
    {(function, number): (name, address)}. An address without a name is given as the number that the messages print.
    `assumed`: those of `callees` without a proof. If there is one, no jump at the end may be reached at all, except into one of `never`.
    `book`: {address: name} for the names with `from`, see naming.take. `allow_never`: whether a message may offer --never.
    `edges`: optional dict filled with `{fn: [direct callees]}`. `library`: functions of other libraries, called through a stub, None for any (`listing` has no such option). Their calls are left out,
    too, and `outside`, a dict, gets {(function, number): stubs.Stub}. `places`: variables, by name.
    `described`: functions at a known address that the joint claim assumes by the author's own description, in this file or behind a stub. They go into `outside`, too.
    `exits`: functions at whose first instruction the statement may end. The jumps (B) into them and the calls (BL) of them are left out, too, and `leaving`, a dict, gets {(function, number): (name, address)}.
    `stray`: optional dict. With it a call that no option names is no error, if the file can be loaded at any address and no way through the code leads to it (shifted.strays). It gets {(function, number): (name, address, is it so even if the
    functions of --never and --exit came back?)} of each.
    `loose`: optional list. With it a callee that no such call reaches is taken, too, with all that it reaches, and its name goes into the list: only a pointer can lead there. Without it such a
    callee is refused.
    `again`: optional list. With it a function may call itself, also through others, and each such call goes into the list: (function, number, called function, is it a jump at the end?). Without it that is refused."""
    if book is None and any(isinstance(n, naming.Named) for n in (name, *callees)):
        data = pathlib.Path(elf).read_bytes()
        book = {naming.choose(data, n).address: n for n in (name, *callees) if isinstance(n, naming.Named)}
    order, sites, left, jumps, missing = [], {}, {}, [], []
    if stack_guard.FAIL in callees:
        raise SystemExit(f"ERROR: --callee {stack_guard.FAIL}: {stack_guard.FAIL} cannot be given with --callee; use --never {stack_guard.FAIL}")
    if both := set(callees) & set(never):
        raise SystemExit(f"ERROR: {min(both)} is given with --callee and with --never")
    if both := set(library or ()) & {*callees, *never}:
        raise SystemExit(f"ERROR: {min(both)} is given with --library and with --callee or --never")
    if both := set(exits) & {*callees, *never, *(library or ()), *described}:
        raise SystemExit(f"ERROR: {min(both)} is given with --exit and with --callee, --never, --library or --assumed")
    if stack_guard.FAIL in exits:
        raise SystemExit(f"ERROR: --exit {stack_guard.FAIL}: the stack guard has its own way. Use --never {stack_guard.FAIL}")
    if twice := [n for n in exits if exits.count(n) > 1]:
        raise SystemExit(f"ERROR: --exit {twice[0]} is given twice")
    joint, outside, leaving = outside is not None, {} if outside is None else outside, {} if leaving is None else leaving
    data = pathlib.Path(elf).read_bytes() if library or callees or described or exits else b""
    through = shifted.File(data) if shifted.movable(data) else None
    if through:
        through.late = joint                # Only the joint claim asks for them.
        if joint:
            through.assumed, through.own, through.fronts = described, {}, tuple(n for n in exits if not naming.by_address(n))

    placed, exits_named = {n.target: n for n in exits if naming.by_address(n)}, [n for n in exits if not naming.by_address(n)]
    if both := sorted(placed.keys() & {n.target for n in described if naming.by_address(n)}):
        raise SystemExit(f"ERROR: {both[0]:#x} is given with --exit and with --assumed")
    manual = {n.target: n for n in described if naming.by_address(n)}
    ordinary = [n for n in described if not naming.by_address(n)]
    if both := set(manual.values()) & {name, *callees, *never, *(library or ())}:
        raise SystemExit(f"ERROR: {min(both)} is given with --assumed and once more")

    def visit(fn, path):
        if edges is not None:
            edges.setdefault(fn, [])
        try:
            report, text = listing.describe(elf, fn, asked=asked, selected=(*callees, *manual.values()), **{k: v for k, v in dict(never=never, places=places, exits=exits).items() if v}, outer=foreign)
        except ValueError as exc:
            if not callees and not ((never or exits or described or library) and shifted.movable(pathlib.Path(elf).read_bytes())):
                return      # The loader says more about it.
            raise SystemExit(f"ERROR: {fn}: {exc}") from None
        if text is None and not (callees or never or described):
            return      # The step proofs name the instruction, and why it has none.
        if text is None:
            row = next(r for r in report["instructions"] if r["op"] is None)
            raise SystemExit(f"ERROR: {fn}, instruction {row['index']} ({row['word']}): the library has no name for an instruction of {fn}, "
                             "so there is no listing, and its calls can't be read")
        if manual:
            for entry in manual.values():
                if any(row["address"] == entry.target for row in report["instructions"]):
                    raise SystemExit(f"ERROR: --assumed {naming.spelled(entry)} lies inside the compared code of {fn}")
        by_stub = stubs.called(through, fn) if through else {}
        if (library or described) and not through:
            for call in report["calls"]:
                try:
                    if found := stubs.inside(data, call["address"], (*(library or ()), *ordinary), joint):          # Only the joint claim asks for late ones.
                        by_stub[call["index"]] = found
                except ValueError as why:
                    raise SystemExit(f"ERROR: {fn}, instruction {call['index']}: {why}") from None
        if twice := sorted({by_stub[i].name for i in by_stub} & {*placed.values()}):
            raise SystemExit(f"ERROR: {twice[0]} is also the name of a stub. Choose another name for --exit")
        beyond = frozenset()
        if stray is not None and shifted.movable(pathlib.Path(elf).read_bytes()):
            words, ending = [int(row["word"], 16) for row in report["instructions"]], {*never, *exits}
            own = lambda i, at, names: {*names, hex(at), *([by_stub[i].name] if i in by_stub else []), *([placed[at]] if at in placed else [])}
            beyond = shifted.strays(words, frozenset(c["index"] for c in report["calls"] if own(c["index"], c["address"], c["names"]) & {*ending, stack_guard.FAIL}))
            bare = shifted.strays(words)
            known, start = listing.read(elf, fn, asked, never, places, (*callees, *manual.values()), exits, outer=foreign)[3] if beyond else {}, report["address"]
            for i in sorted(beyond - {c["index"] for c in report["calls"]}):            # `describe` tells only of calls that it can reach.
                to = stack_guard.target(start, i, words[i] | 1 << 31) if words[i] >> 26 in (0b000101, 0b100101) else None
                if to is None or start <= to < start + 4 * len(words) and not words[i] >> 31:
                    continue
                mine = own(i, to, known.get(to, ()))
                if not mine & {*ending, stack_guard.FAIL, name, *callees, *(library or ()), *ordinary} and to not in manual and not naming.called(dict(address=to, names=sorted(mine)), (name, *callees), book or {}):
                    stray[fn, i] = " or ".join(sorted(mine - {hex(to)})) or hex(to), to, i in bare
        for call in report["calls"]:
            names = call["names"]
            if (entry := manual.get(call["address"])) is not None:
                if call["index"] in by_stub or naming.called(call, callees, book or {}) or hex(entry.target) in never or set(names) & {*never, *exits, *ordinary}:
                    raise SystemExit(f"ERROR: --assumed {naming.spelled(entry)} conflicts with a stub or another option for this address")
                if report["instructions"][call["index"]]["op"] not in ("bl", "jump"):
                    raise SystemExit(f"ERROR: --assumed {naming.spelled(entry)}: instruction {call['index']} of {fn} is not a direct call or tail jump")
                by_stub[call["index"]] = stubs.Inside(entry, entry.target, False)
            elif call["index"] in by_stub and by_stub[call["index"]].name in manual.values():
                raise SystemExit(f"ERROR: {by_stub[call['index']].name} is also the name of a stub. Choose another name for --assumed")
            if out := [n for n in exits_named if n in names or call["index"] in by_stub and by_stub[call["index"]].name == n] + [n for at, n in placed.items() if at == call["address"]]:
                if len(out) > 1:
                    raise SystemExit(f"ERROR: {fn}, instruction {call['index']}: {' and '.join(out)} are names of one address. Give one of them with --exit")
                if naming.called(call, callees, book or {}):
                    raise SystemExit(f"ERROR: {fn}, instruction {call['index']}: {' and '.join(names)} are names of one address, given with --callee and with --exit")
                if (op := report["instructions"][call["index"]]["op"]) not in ("jump", "bl"):
                    raise SystemExit(f"ERROR: {fn}, instruction {call['index']}: a branch with a condition leads to {out[0]}. --exit does not support that")
                leaving[fn, call["index"]] = left[fn, call["index"]] = out[0], call["address"]
                continue
            if through and call["index"] not in by_stub and (mine := [n for n in (*ordinary, *(n for n in library or () if n in stubs.OWN)) if n in names]):
                try:
                    if len(mine) > 1:
                        raise ValueError(f"{' and '.join(mine)} are names of one address. Give one of them")
                    if through.read_one(mine[0])[0] != call["address"]:
                        raise ValueError(f"{mine[0]} is not at {call['address']:#x}")
                except ValueError as why:
                    raise SystemExit(f"ERROR: {fn}, instruction {call['index']}: {why}") from None
                by_stub[call["index"]] = stubs.Inside(mine[0], call["address"], False)
            if call["index"] in by_stub and by_stub[call["index"]].name in described and any(n.lstrip("_") == "errno_location" for n in names):       # By the address: musl has two names for it.
                raise SystemExit(f"ERROR: --assumed {by_stub[call['index']].name}: at {call['address']:#x} stands __errno_location. Give --library __errno_location. The library has a contract for it, and only that contract says where `errno` lies")
            if call["index"] in by_stub and (library is None or by_stub[call["index"]].name in (*library, *described)):
                outside[fn, call["index"]] = by_stub[call["index"]]
                left[fn, call["index"]] = by_stub[call["index"]].name, call["address"]
                continue
            if call["index"] in beyond and report["instructions"][call["index"]]["op"] in ("bl", "jump") and not own(call["index"], call["address"], names) & {*never, stack_guard.FAIL} \
                    and not naming.called(call, (name, *callees), book or {}):
                stray[fn, call["index"]] = by_stub[call["index"]].name if call["index"] in by_stub else " or ".join(names) or f"{call['address']:#x}", call["address"], call["index"] in bare
                continue
            if callees and call["index"] in by_stub and by_stub[call["index"]].name not in never:
                raise SystemExit(f"ERROR: {fn}, instruction {call['index']}: a call of {by_stub[call['index']]}. Its code is not in this file: add --library {by_stub[call['index']].name}")
            if (callees or never or exits) and call["tail"] and report["instructions"][call["index"]]["op"] != "jump":
                raise SystemExit(f"ERROR: {fn}, instruction {call['index']}: a branch with a condition leads out of the function, to "
                                 f"{' or '.join(names) or hex(call['address'])}. Neither --callee nor --never supports that")
            if gone := [n for n in never if n in names or n == f"{call['address']:#x}"]:
                if naming.called(call, callees, book or {}):
                    raise SystemExit(f"ERROR: {fn}, instruction {call['index']}: {' and '.join(names)} are names of one address, given with --callee and with --never")
                left[fn, call["index"]] = gone[0], call["address"]
                continue
            if not callees and (again is None or not naming.called(call, (name,), book or {})):
                left[fn, call["index"]] = " or ".join(names) or f"{call['address']:#x}", call["address"]
                continue
            if stack_guard.FAIL in names and shifted.movable(pathlib.Path(elf).read_bytes()):
                raise SystemExit(f"ERROR: {fn}, instruction {call['index']}: a call of {stack_guard.FAIL}, which does not come back. Add --never {stack_guard.FAIL} to leave out the ways to it")
            if call.get("unreached") and not naming.called(call, (name, *callees), book or {}):
                continue        # Code behind a jump through a register that was not followed. Whether a way leads there isn't known here: `shifted` refuses the call and names the options.
            raw = pathlib.Path(elf).read_bytes()
            if constants.with_loader(raw) and (other := stubs.name(constants.Fixed(raw), call["address"])):
                if library is None:
                    left[fn, call["index"]] = other, call["address"]
                    continue
                raise SystemExit(f"ERROR: {fn}, instruction {call['index']}: a call of {other}, a function of another library. Its code is not in this file, so --callee can't take it, "
                                 f"and no claim about such a call is supported yet. Give --never {other} to leave out the ways to it")
            # One address may have several names (memcpy and an alias): the one given with --callee counts.
            given = naming.called(call, (name, *callees), book or {})
            if not given and names:
                chosen, said = naming.ask(pathlib.Path(elf).read_bytes(), name, call, (name, *callees), allow_never)
                given = [chosen]
                missing.append(said)
            if len(given) != 1:
                raise SystemExit(f"ERROR: {fn}, instruction {call['index']}: " + (
                    f"the call goes to {call['address']:#x}, which has no name" if not names else
                    f"the call goes to {call['address']:#x}, which has the names {', '.join(names)}: give exactly one of them with --callee"))
            callee = given[0]
            if edges is not None and callee not in edges[fn]:
                edges[fn].append(callee)
            if call["tail"]:
                jumps.append((fn, call["index"], callee))
            if fn == name:
                sites[call["index"]] = callee
            if callee in path and again is not None:
                again.append((fn, call["index"], callee, call["tail"]))
                continue
            if callee in path:
                raise SystemExit(f"ERROR: {fn} calls {callee}, and {callee} reaches {fn}. Recursion isn't supported")
            if callee not in order:
                visit(callee, (*path, callee))
                order.append(callee)

        if traps is not None and any(r["op"] == "brk" for r in report["instructions"]):
            # A plain omitted call may return. Only explicit --never and --exit sites can hide BRK.
            # Check here before the image loader can report a missing RET instead.
            stops = {i: callee for (caller, i), (callee, _) in left.items()
                     if caller == fn and ((caller, i) in leaving or callee in never and (caller, i) not in outside)}
            words = [int(r["word"], 16) for r in report["instructions"]]
            registers = [i for i, word in enumerate(words) if word & 0xFFFFFC1F == 0xD61F0000]
            lands = {s["index"]: s["lands"] for s in report.get("switches", ())}
            unseen = shifted.strays(words, stops, lands)
            sure = shifted.strays(words, stops)          # Without a word of the author about a table.
            omitted = {i: callee for (caller, i), (callee, _) in left.items() if caller == fn and i not in stops and (caller, i) not in outside}
            behind = shifted.strays(words, {**stops, **omitted}, lands) if omitted else ()
            for r in report["instructions"]:
                if r["op"] != "brk" or fn == name and r["index"] in ends:       # With --trap the brk is an end of the statement, and a way may lead there.
                    continue
                why = (f"{fn}, instruction {r['index']} ({r['word']}): BRK #{r['fields'][0]} raises a breakpoint exception. "
                       "There is no step")
                met = r["index"] not in unseen
                if met:
                    jump = next((i for i in registers if i not in lands), None) if not unseen else None
                    if r["index"] in behind:
                        raise SystemExit(f"ERROR: {why}. A way to it leads through a call that was not given: {', '.join(f'{n} at instruction {i}' for i, n in sorted(omitted.items()))}. "
                                         "Give --never with each of these functions that never comes back, and only with those")
                    if fn != name or jump is not None:
                        raise SystemExit(f"ERROR: {why}. A way to it cannot be ruled out, counting ordinary calls as returning"
                                         + (f". Instruction {jump} jumps through a register, and nobody here knows where to: --never does not help. If it is the jump of a `switch`, give its whole table with --constant" if jump is not None else ""))
                if not any(x["op"] == "ret" for x in report["instructions"]) and not any(c["tail"] for c in report["calls"]) and not any((fn, i) in leaving for i in stops) and not (fn == name and ends):
                    raise SystemExit(f"ERROR: {why}. No return remains for a proof after leaving out " + (f"calls to {', '.join(stops.values())}" if stops else "the ways to it"))
                if met or r["index"] not in sure:
                    traps.append(trap_line(fn, r, () if met else sorted(lands)))
                    continue
                excluded = "; ".join(f"{option}: " + ", ".join(at) for option, at in (
                    ("--never", [f"{n} at {i}" for i, n in sorted(stops.items()) if (fn, i) not in leaving]),
                    ("--exit", [f"{n} at {i}" for i, n in sorted(stops.items()) if (fn, i) in leaving])) if at)
                traps.append(f"OUT: {why}. No way to it is covered" + (f" ({excluded})" if stops else ""))

    visit(name, (name,))
    if loose is not None:
        # First the outermost: one that another of them calls is not loose.
        for c in callees:
            if c not in order and c != name:
                visit(c, (name, c))
                order.append(c)
                loose.append(c)
        called = {d for ds in (edges or {}).values() for d in ds}
        loose[:] = [c for c in loose if c not in called]
    for stub in [c for c in order if through and own_names.compared(through, c)]:       # It jumps through a register to the function whose address stands in its place.
        _, its, goes = own_names.stub(through, stub.at)
        given = [c for c in (name, *callees) if c == its and not isinstance(c, naming.Named) or isinstance(c, naming.Named) and c.at == goes or c == its and through.resolve(c)[0] == goes]
        if not given:
            raise SystemExit(f"ERROR: --callee {naming.spelled(stub) if naming.by_address(stub) else stub}: this is the stub for {naming.shown(its)} of this file, at {goes:#x}. Give --callee {its}, too")
        if given[0] not in order and given[0] != name:
            visit(given[0], (name, stub, given[0]))
            order.append(given[0])
    extra = [c for c in callees if c not in order]
    unused = [n for n in never if n not in {n for n, _ in left.values()}]
    if missing:
        raise SystemExit(missing[0])
    unfit = lambda n: through and unfit_stub(through, [name, *order], n)
    met = {s.name for s in outside.values()}
    useless = [*(f"--callee {naming.spelled(n)}" for n in extra), *(f"--assumed {naming.spelled(n)}" for n in described if n not in met),
               *(f"--library {n}" for n in library or () if n not in met and not unfit(n)), *(f"--never {n}" for n in unused),
               *(f"--exit {n}" for n in exits if n not in {n for n, _ in leaving.values()} and not unfit(n))]

    def others(first):
        """The further options that nothing in the code needs, so that one run names them all."""
        rest = [x for x in useless if x != first]
        return f". The same is true of {', '.join(rest)}: leave out all of them" if rest else ""

    if extra:
        raise SystemExit(f"ERROR: --callee {extra[0]}: {name} does not reach it" + others(f"--callee {naming.spelled(extra[0])}"))
    if idle := [n for n in described if n not in {s.name for s in outside.values()}]:
        raise SystemExit(f"ERROR: --assumed {naming.spelled(idle[0])}: no call of it in {', '.join([name, *order])}" + others(f"--assumed {naming.spelled(idle[0])}"))
    if idle := [n for n in library or () if n not in {s.name for s in outside.values()}]:
        if through and (why := unfit_stub(through, [name, *order], idle[0])):
            raise SystemExit(f"ERROR: --library {idle[0]}: {why}")
        raise SystemExit(f"ERROR: --library {idle[0]}: no call of it {'through a stub ' if through else ''}in {', '.join([name, *order])}" + others(f"--library {idle[0]}"))
    if unused:
        raise SystemExit(f"ERROR: --never {unused[0]}: no call of it in {', '.join([name, *order])}" + others(f"--never {unused[0]}"))
    if idle := [n for n in exits if n not in {n for n, _ in leaving.values()}]:
        if through and (why := unfit_stub(through, [name, *order], idle[0])):
            raise SystemExit(f"ERROR: --exit {idle[0]}: {why}")
        raise SystemExit(f"ERROR: --exit {idle[0]}: no jump to it and no call of it in {', '.join([name, *order])}" + others(f"--exit {idle[0]}"))
    for n in exits:
        if len(found := sorted({at for other, at in leaving.values() if other == n})) > 1:
            raise SystemExit(f"ERROR: --exit {n}: the code goes to two functions of this name, at {' and '.join(map(hex, found))}. This is not supported yet")
        if naming.by_address(n):                # naming.exits has looked at its place already.
            continue
        # Nobody reads the code of an exit. So this is the only place where its pages, or its stub, are looked at. The statement ends in front of the stub, so the loader may fill its slot at the first call.
        if through:
            try:
                if stubs.name(through, found[0]) is None:
                    if through.read_one(n)[0] != found[0]:
                        raise ValueError(f"{n} is not at {found[0]:#x}")
                elif stubs.at(through, found[0], late=True).name != n:
                    raise ValueError(f"at {found[0]:#x} stands the stub of another function")
            except ValueError as why:
                raise SystemExit(f"ERROR: --exit {n}: {why}") from None
        else:
            try:
                there = stubs.inside(pathlib.Path(elf).read_bytes(), found[0], (n,), True)
            except ValueError as why:
                raise SystemExit(f"ERROR: --exit {n}: {why}") from None
            if there is None:
                raise SystemExit(f"ERROR: --exit {n}: at {found[0]:#x} stands the stub of another function")
    if jumps and assumed:
        fn, i, callee = jumps[0]
        raise SystemExit(f"ERROR: {fn}, instruction {i}: a jump into {callee} at the end (a tail call). Together with --assumed that isn't "
                         "supported: every function that is reached needs a proof, given with --callee")
    return order, sites, left


def stray_lines(stray, ending=()):
    """One line for each function with calls that no way through its code reaches. `ending`: the functions behind whose calls nothing is claimed (--never, --exit)."""
    out = []
    for fn in dict.fromkeys(fn for fn, _ in stray):
        calls = [f"{other} at instruction {i}" for (g, i), (other, *_) in sorted(stray.items()) if g == fn]
        needs = ending and not all(x[2] for (g, _), x in stray.items() if g == fn)
        out.append(f"NOT REACHED: {fn} has {'a call' if len(calls) == 1 else 'calls'} of {', '.join(calls)}. No way through the code leads there from the first instruction"
                   + (f", if {' and '.join(map(str, ending))} {'does' if len(ending) == 1 else 'do'} not come back" if needs else "")
                   + ". Nothing here speaks of what happens there. In C++ such code often runs after an exception.")
    return out


def without_end(rows, ends):
    """The first instruction from which no way leads to an end, or None. An end is a return, a jump through a register, a jump to other code, or one of `ends`: calls behind which nothing is claimed. Code that no way reaches doesn't count."""
    count, back, seen, good, todo = len(rows), {}, set(), [], [0]
    while todo:
        if (i := todo.pop()) in seen:
            continue
        seen.add(i)
        row = rows[i]
        after = [] if i in ends or row.tag in ("ret", "br") else [i + 1] if row.tag in ("bl", "blr") else [*row.targets]
        inside = [j for j in after if 0 <= j < count]
        if len(inside) < len(after) or not after:
            good.append(i)
        for j in inside:
            back.setdefault(j, []).append(i)
        todo += inside
    sure = set()
    while good:          # Back from the ends.
        if (i := good.pop()) not in sure:
            sure.add(i)
            good += back.get(i, ())
    return min(seen - sure, default=None)


def endless(image, order, stops):
    """A line for each function with a place from which no way leads to an end. `stops`: (function, instruction) of the calls behind which nothing is claimed."""
    found = [(fn, without_end(image[fn].rows, {i for f, i in stops if f == fn})) for fn in order]
    return [f"NO END: from instruction {i} of {fn} no way leads to a return, a jump to other code or an exit. A run that comes there never ends. This claim says that each covered call comes to an end, so the statement must leave out every call that goes there." for fn, i in found if i is not None]


def only_guard(never):
    """In a file that is loaded at any address only the ways to the call of __stack_chk_fail can be left out."""
    if other := [n for n in never if n != stack_guard.FAIL]:
        raise SystemExit(f"ERROR: --never {other[0]}: for a file that is loaded at any address only --never {stack_guard.FAIL} is supported yet")


def by_register(i, word):
    """The second decoder for the step proofs: vector instructions, and calls and jumps to an address in a register, whose steps nobody writes here."""
    if shifted.through_register(word):
        return decode("paths", i, word, ENCODINGS, allow_dit_sys=True)
    return listing.extra(i, word)


def switch(fn, i, tables):
    """What the `br` at instruction i does with a table of the file, or why it was not read."""
    try:
        return jump_table.read(fn.rows, fn.pc, i, tables, listing.Facts.writes)
    except jump_table.Unread as why:
        return str(why)


def write(elf, name, cuts, out, loose=(), callees=(), never=(), asked=(), *, book={}, library=(), places=(), described=(), exits=(), foreign=(), ends=()):
    outside, links, leaving, stray, taken, told_outer, numbers_outside, traps = {}, {}, {}, {}, {}, [], [], []
    if foreign and not shifted.movable(pathlib.Path(elf).read_bytes()):
        raise ValueError("--outer is only for a file that Linux may load at any address. In this program the linker has fixed the addresses")
    order, sites, gone = reached(elf, name, callees, never, asked=asked, book=book, library=library, outside=outside, places=places, described=described, exits=exits, leaving=leaving, stray=stray, foreign=foreign, traps=traps, ends=ends)
    final = {}
    for fn, i in leaving:
        final.setdefault(fn, []).append(i)
    if shifted.movable(data := pathlib.Path(elf).read_bytes()):
        from tools.open_door import joint
        joint.only_open(True, never, library, places, exits, foreign)
        if asked and callees and "anywhere" not in joint.opened():
            raise SystemExit("ERROR: --constant together with --callee is not supported yet for a file that is loaded at any address")
        without = frozenset(x[1] for x in (*gone.values(), *stray.values()))
        file = shifted.File(data)
        codes = [(fn, at, len(ws)) for fn in (*order, name) for at, ws in [file.read_one(fn)]]
        given = listing.ranges_of(data, asked, places, codes)
        file.assumed, file.again, file.signed, file.late = (*described, *(n for n in library if n in stubs.OWN)), True, True, True
        file.taken, file.outer, file.outside_names, file.numbers, file.own = taken, {}, foreign, True, {}
        found = {fn: file.function(fn, order, given, (*library, *described), never, links, True, exits) for fn in (*order, name)}
        all_told(file, stray)
        outer.distances(file.outer, file.read_one(name)[0], [*foreign])
        told_outer, numbers_outside = outer.lines(file.outer) + own_names.told(file.own), outer.numbers(file.outer)
        words = {fn: tuple(ws) for fn, (_, ws) in found.items()}
        graph = linked._calls(found, words, file.entries(), file.chooser_at, without, by_register)
        # A call or a jump through a register leaves the function, as one of a named function does.
        behind = {fn: (*(SimpleNamespace(word=i, tail=not word & 1 << 21) for i, word in enumerate(ws) if shifted.through_register(word)), *(SimpleNamespace(word=i, tail=True) for i in final.get(fn, ()))) for fn, ws in words.items()}
        image = {fn: replace(linked._function(fn, found[fn][0], words[fn], (*graph[fn], *behind[fn]), True, by_register), calls=tuple(graph[fn])) for fn in found}
    else:
        through = any(shifted.through_register(word) for fn in (*order, name) for word in listing.read(elf, fn, asked, never, places, callees, outer=foreign)[2])
        image = ranges.load_image(linked, elf, [*order, name], frozenset(x[1] for x in (*gone.values(), *stray.values())), by_hand=True, other=by_register if through else listing.extra,
                                  leaves=shifted.through_register if through else None, ends=final, loader_read=constants.with_loader(pathlib.Path(elf).read_bytes()))
    for f in (name, *order):
        naming.agree(data, f, image[f].pc, len(image[f].words))
    fn = image[name]
    apart = frozenset(i for i, row in enumerate(fn.rows) if vectors.is_apart(row))
    signers = [f for f in (name, *order) if any(row.tag in SIGNING for row in image[f].rows)]
    wrong = [c for c in cuts if not 0 < c < len(fn.rows)]
    if wrong:
        raise SystemExit(f"ERROR: --cut {wrong[0]}: the function has instructions 0 to {len(fn.rows) - 1}, and 0 is always a cut")
    if len(fn.rows) - 1 in sites and fn.rows[-1].tag == "bl":
        raise SystemExit(f"ERROR: the call at {len(fn.rows) - 1} is the last instruction: nothing comes back to it")
    asked_cuts = {*cuts}
    no_end = endless(image, (name, *order), {*gone, *leaving, *stray})
    addresses = {i: x[1] for (caller, i), x in (*gone.items(), *stray.items()) if caller == name}
    gone = {i: other for (caller, i), (other, _) in gone.items() if caller == name}
    outside = {i: stub for (caller, i), stub in outside.items() if caller == name}
    leaving = {i: at for (caller, i), (_, at) in leaving.items() if caller == name}
    sites |= {i: gone.pop(i) for i in {*cuts, *outside, *leaving} if i in gone}   # A cut at a call, --library or --exit: the way ends there, the step is the user's.
    behind = {i: f"the function whose address is in x{fn.words[i] >> 5 & 31}" for i, row in enumerate(fn.rows) if row.tag in ("br", "blr") and shifted.through_register(fn.words[i])}
    sites |= behind
    # A brk given with --trap is a place where ways end and none starts, as at a call that is a cut.
    trapped = frozenset(x["at"] for x in trap_ends.wanted(ends, name, (fn.pc, fn.words)))
    traps += [f"THE STATEMENT CAN END AT A TRAP: instruction {i}, BRK #{fn.rows[i].fields[0]}. Name it in the header, in `exits` and in `traps`. `value` must say for exactly which calls {name} arrives there." for i in sorted(trapped)]
    calls, left = frozenset(sites) | apart | trapped, []
    tables = [(c.name, c.at, c.raw) for c in listing.constant_ranges(data, asked, [(f, image[f].pc, len(image[f].words)) for f in (*order, name)])]
    switches = {i: switch(fn, i, tables) for i in behind if fn.rows[i].tag == "br"}
    cuts = sorted({0, *cuts, *(j for s in switches.values() if isinstance(s, jump_table.Jump) for j in s.lands)} | calls | {i + 1 for i in calls if (i in apart or fn.rows[i].tag in ("bl", "blr")) and i + 1 < len(fn.rows)})
    mine = {i: other for (caller, i), (other, *_) in stray.items() if caller == name}
    if mine or leaving and any(row.tag == "brk" for row in fn.rows):
        # No way of a proof starts behind a call that doesn't come back, if it would lead only to code that is not reached. A cut that the user gave stays.
        ends = {i for i, row in enumerate(fn.rows) if row.tag in ("bl", "jump") and (i in gone or i in leaving)}
        beyond = shifted.strays(fn.words, frozenset(ends))
        cuts = [c for c in cuts if c not in beyond or c in asked_cuts or c in calls]
    if gone and not segments(fn.rows, cuts, calls, frozenset({*gone, *mine})):
        bl = [i for i in gone if fn.rows[i].tag == "bl"]
        first = min(bl or gone)
        # A cut cannot stand at 0. Behind a BL one at 1 does the same, but nothing starts behind a jump at the end.
        give = naming.hint(data, addresses[first], (name, *callees))
        ways = ([give] if give else []) + ([f"--cut {first or 1}"] if first or bl else [])
        raise SystemExit(f"ERROR: every way through {name} comes to a call that is left out, so no way is left for a proof: "
                         + ", ".join(f"{other} at instruction {i}" + ("" if i in bl else " (by a jump at the end, a tail call)")
                                     for i, other in sorted(gone.items()))
                         + (". If you need the call, add " + ", or ".join(ways) if ways else ""))
    gone |= mine
    landed = {j for s in switches.values() if isinstance(s, jump_table.Jump) for j in s.lands}
    cuts = [c for c in cuts if fn.rows[c].tag != "brk" or c in asked_cuts or c in trapped or c - 1 not in leaving and c not in landed]      # Behind an exit, and where a `switch` lands, no way starts at a BRK.
    if any(row.tag == "brk" for row in fn.rows) and 0 not in calls and not segments(fn.rows, cuts, calls, frozenset(gone)):
        raise SystemExit(f"ERROR: every way through {name} comes to a BRK or to a call that is left out, so no way is left for a proof")
    loose = listing.any_address(fn.rows, loose)
    # With a new SP in the state, Lean can't compare two states: "maximum recursion depth". So state each step for any earlier state.
    # A store with a negative offset: Lean's kernel compares the addresses of two memories by counting up to 2^64 minus the offset.
    plan = replace(program(fn.rows, cuts, calls, frozenset(gone), left), byte_aligned_loads=loose, edges_together=True, words_in_pieces=True, short_context=True, separate=any(moves_sp(r) or far_store(r) for r in fn.rows), keep_key=bool(name in signers and sites))
    fn = replace(fn, widths=tuple(vectors.width(fn.rows[i]) if i in apart else 1 if i in loose else w for i, w in enumerate(fn.widths)))
    text = certification._paths(f"OpenDoor.{name}", "Steps", {name: fn}, {name: plan})
    if shifted.movable(data):
        text = anywhere(text, name, fn.pc)
    if len(fn.words) > listing.LONG:
        text = as_listed(text, fn.rows, fn.widths)
    if len(fn.words) > listing.IN_PIECES:
        text = in_pieces(text, fn.words)
    below = [c for c in order if any(map(vectors.is_vector, image[c].rows))]
    if apart or below:
        text = with_vectors(text, name, fn.rows, bool(below) or any(map(vectors.is_vector, fn.rows)), frozenset(shifted.SIGNING_WORDS[w] for w in fn.words if w in shifted.SIGNING_WORDS))
    if any(row.tag in BY_HAND for row in fn.rows):
        # Written here and not by the generator, so that no certificate can import these steps.
        text = text.replace("\npublic import ", "\npublic import CertiFFI.Card.Entry.SignRetry\npublic import ", 1)
    target = pathlib.Path(out) / "OpenDoor" / name / "Paths.lean"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text, encoding="utf-8")
    used = frozenset(i for way in plan.paths for i in way.words) | apart
    warns = alignment.warnings(fn.rows, loose, listing.ANY_ADDRESS, used)
    from_where = called_through.lines(fn.rows, fn.words, fn.pc, shifted.File(data) if shifted.movable(data) else None, {i: c for i, c in sites.items() if i not in behind}, {i: s.lands for i, s in switches.items() if isinstance(s, jump_table.Jump)}) if behind else []
    told = no_end + from_where + stray_lines(stray, (*never, *exits)) + told_outer + stack_guard.alone_lines(taken) + code_address.told(data, {f: (image[f].pc, image[f].words) for f in (name, *order)}, (*library, *described), numbers_outside) + [f"LINK: the loader writes an address into {slot:#x}: load address + {goes:#x}. The statement must name both numbers" for slot, goes in sorted(links.items())]
    return traps + told + over_calls(name, {i: c for i, c in sites.items() if i not in outside}, signers) + out_of(fn.rows, name, gone, left, data, addresses, never) + table(fn.rows, plan.paths, sites, signers, name in signers, outside, leaving, switches, fn.pc, shifted.movable(data)) + vector_calls(name, sites, below) + warns, target


def all_told(file, stray):
    """Stop if `shifted.alone` has let a call pass of which the reader is not told."""
    if quiet := sorted(file.skipped - set(stray)):
        fn, i = quiet[0]
        raise SystemExit(f"ERROR: {fn}, instruction {i}: two parts of this script disagree on whether a way leads to this call. Please report it")


def anywhere(text, name, pc):
    """The file for a function whose address Linux chooses: `image` gets the load address. The steps hold for every image already."""
    at = f"image.{name}PC"
    for old, new in (("CertiFFI.Card.Entry.CallSafety.LayoutPlan\n", "CertiFFI.Card.Entry.CallSafety.Anywhere\n"),
                     (f"def image : Image := ⟨{pc:#x}⟩", f"def image (base : BitVec 64) : Image := ⟨base + {pc:#x}⟩"),
                     (f"def accessPlan := Layout.plan (fun _ => {at})", f"def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (image base).{name}PC)"),
                     ("theorem loaded {E : Env}\n    (h : ∀ i < listing.count, E.code (site image i)",
                      "theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)\n"
                      "    (h : ∀ i < listing.count, E.code (site (image base) i)"),
                     ("    Loaded image accessPlan E :=\n", "    Loaded (image base) (accessPlan base) E :=\n"),
                     (f"  Layout.placed (base := fun _ => {at}) (width := fun _ => width)\n    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)\n",
                      f"  Layout.placed_moved (address := {pc:#x}) (by decide +kernel) page low h (by decide +kernel)\n")):
        if text.count(old) != 1:
            raise ValueError(f"the step proofs are not as expected: {text.count(old)} times {old!r}")
        text = text.replace(old, new)
    return text


def as_listed(text, rows, widths):
    """The file for a long function: walk_gen writes an array and a chain of tests, the listing has trees. Here stand the words of the listing."""
    operations, chain = listing.trees(rows, widths)
    begin, end, width = (text.find(s) for s in ("def opsArr : ", "\n\ndef listing : ", "\ndef width "))
    if not 0 < begin < end < width or text.count("opsArr") != 3:
        raise ValueError("the list of instructions is not as expected")
    rest = text[text.index("\n", width + 1):]
    return f"{text[:begin]}{operations}{text[end:width]}\ndef width (i : Nat) : Nat := {chain}1{rest}"


def in_pieces(text, words):
    """The file for a long function: `decoded` and `loaded` are proved for some instructions at a time, as in the listing. The statements stay."""
    theorems, all_words, all_rows, _ = listing.in_pieces(words)
    begin, middle, end = (text.find(s) for s in ("theorem decoded : ", "\ndef width ", "\nabbrev site "))
    proof, rows = " := by\n  decide +kernel\n", " h (by decide +kernel)\n"
    if not 0 < begin < middle < end or not text[:middle].endswith(proof) or text.count(rows) != 1:
        raise ValueError("the listing of the step proofs is not as expected")
    decoded = text[begin:middle].removesuffix(proof)
    text = text[:begin] + text[middle + 1:end] + f"\n\n{theorems}\n\n{decoded} := {all_words}\n" + text[end:].replace(rows, f" h ({all_rows})\n")
    return text.replace("\npublic import ", "\npublic import CertiFFI.Card.Entry.CallSafety.CodePieces\npublic import ", 1)


def with_vectors(text, name, rows, lifted=True, signing=frozenset()):
    """The file with the instructions that stand in no way: their names in the list of instructions, one theorem for each, and for vector
    instructions the check for `Contract.lift`. A function without them that calls one with them needs that check, too.
    `signing`: the names of its instructions that sign or check the return address. With PACIASP or AUTIASP `keepsVectors` is false, and `Contract.liftSigned` wants another check."""
    end = f"\nend OpenDoor.{name}.Steps.{name}\nend\n"
    if not text.endswith(end):
        raise ValueError("the end of the file is not as expected")
    for i, row in enumerate(rows):
        if vectors.is_apart(row) and len(rows) <= listing.LONG:         # In a longer function `as_listed` has written them.
            line = f"\n  | {i} => {operand(row)}\n"
            if text.count(line) != 1:
                raise ValueError(f"the line of instruction {i} is not as expected")
            text = text.replace(line, f"\n  | {i} => {vectors.operand(row)}\n")
    steps = [vectors.step(i, row) for i, row in enumerate(rows) if vectors.is_apart(row)]
    keeps = """/-- No instruction here can switch vector instructions off. For `SimdRecord.Contract.lift`, which carries a `pathK.body` over
to states with vector registers. -/
theorem keeps : ((List.range listing.count).all fun i => SimdRecord.keepsVectors (listing.op i)) = true := by
  decide +kernel
"""
    if signing:
        keeps = """/-- No instruction here can switch vector instructions off, and those that sign or check the return address leave them on. For `SimdRecord.Contract.liftSigned`, which carries a
`pathK.body` over to states with vector registers. It also asks for `VectorKeys.code CODE = true`. That can be false for a function with `SUB SP, SP, #N`. -/
theorem keeps : ((List.range listing.count).all fun i => SimdRecord.keepsSigned (listing.op i)) = true := by
  decide +kernel
""" if signing <= {"paciasp", "autiasp"} else """-- Here is no theorem `keeps`: the library has none for the instructions of this function that sign or check the return address.
"""
    signed = "public import CertiFFI.Card.Walk.OpStepSigned\n"      # It imports SimdCompare.lean and SimdConvert.lean.
    more = vectors.imports(rows).replace("public import CertiFFI.Card.Entry.CallSafety.SimdCompare\n", "" if signed in text else signed)
    first = "public import CertiFFI.Card.Entry.CallSafety.SimdSteps\n" * lifted + "public import CertiFFI.Card.Entry.CallSafety.SimdSigned\n" * (lifted and bool(signing))
    return f"{first}{more}public import ".join(text.split("public import ", 1)).removesuffix(end) + "\n" + "\n".join([keeps] * lifted + steps) + end


def vector_calls(name, sites, below):
    """One line if a function that this one reaches uses vector registers."""
    if not sites or not below:
        return []
    return [f"VECTOR REGISTERS: {name} reaches functions that use them: {', '.join(below)}. So {name} needs WorksVector, too. The step of a call is "
            "PathCall.callWorksVector in WorksVectorCall.lean. Bring each way into the same form with SimdRecord.Contract.lift, see docs/by-hand/vector-registers.md. A finished example of such a caller is in "
            "docs/by-hand/examples/copy4_ok"]


def over_calls(name, sites, signers):
    """The first line of the output if there is a call, and this function or one that it reaches signs its return address."""
    if not sites or not signers:
        return []
    if name not in signers:
        return [f"SIGNED RETURN ADDRESSES: {name} reaches functions that sign or check their return address: {', '.join(signers)}. "
                f'Use Memory.WorksSigned for {name} (and read "Branch protection" in docs/MATRIX.md). '
                "For a call to a signing callee use SignedCall.callWorksSignedKeepKey "
                "(in CertiFFI/Card/Entry/CallSafety/SignedCall.lean), or SignedCall.callWorksKeepKey if the callee does not sign."]
    calls = ", ".join(f"{other} at instruction {i}" for i, other in sorted(sites.items()))
    both = any(other in signers for other in sites.values())
    rule = ("SignedCall.callWorksSignedKeepKey (or SignedCall.callWorksKeepKey if the callee does not sign)"
            if both else "SignedCall.callWorksKeepKey (or SignedCall.callWorksSignedKeepKey if the callee signs)")
    return [f"THE SIGNING KEY: {name} signs or checks its return address and calls {calls}. "
            f"Use Memory.WorksSigned for {name}, and {rule} in CertiFFI/Card/Entry/CallSafety/SignedCall.lean: "
            "it proves that the key is still the same (Pac.SameKey) for the path behind the call. "
            'Read "Branch protection" in docs/MATRIX.md.']


def out_of(rows, name, gone, left, data, addresses, never):
    """The first lines of the output: one for each way that was left out, and what that means."""
    out = []
    for words, edges in left:
        taken = ", ".join(f"{i} -> {j} ({rows[i].tag})" for i, j in edges if rows[i].flow == "branch") or "none"
        end = f"the call of {gone[words[-1]]}" if words[-1] in gone else f"BRK #{rows[words[-1]].fields[0]}"
        out.append(f"LEFT OUT: the way {' '.join(map(str, words))} comes to {end} at instruction {words[-1]}. Branches on it: {taken}")
    if out:
        first = next((words[-1] for words, _ in left if words[-1] in gone), None)
        give = None if never or first is None else naming.hint(data, addresses[first], (name,))
        ways = [] if first is None or gone[first] in never else ([give] if give else []) + ([f"--cut {first}"] if first else [])
        out.append(f"There is no theorem for a run of {name} that takes a way left out. Your statement must exclude such runs by "
                   "a condition, or your proof must show that the branch is not taken."
                   + (f" For the call at {first}, give " + " or ".join(ways) + "." if ways else ""))
    return out


def assumed_calls(elf, name, cuts, callees=(), never=()):
    """The names for `check --library`, if a cut stands at a call. Without a cut the ways to it are left out. Not beside --callee."""
    return [] if callees else [n for n, sites in listing.library(elf, name).items() if n not in never and set(sites) & set(cuts)]


def closest(rows, loose=(), never=(), library=()):
    """The finished example of the handbook whose code is most like this code. The choice looks only at loops and at where
    addresses come from. It knows nothing of the purpose of the function."""
    f = listing.Facts(rows)
    other = [a for a in f.accesses if "sp" not in a["source"]]      # Not the function's own stack.
    stores = [a for a in other if a["store"]]
    if any(vectors.is_vector(row) for row in rows):
        if f.loop:
            return "fill4"
        if any(vectors.is_compare(row) for row in rows):
            return "bigger"
        if any(vectors.is_vector(row) and row.form == "add" for row in rows):
            return "next4"
        return "clear8" if any(vectors.is_constant(row) for row in rows) else "copy4"
    if any(vectors.is_single(row) and row.form in more_forms.ORDERED for row in rows):
        return "publish"
    if any(row.tag in SIGNING for row in rows):                     # Its claim needs two more conditions, whatever else it does.
        return "unset" if other else "room"
    if "__stack_chk_fail" in never:
        return "bytesum"
    if library:
        return "fill" if list(library) == ["memset"] else "put"
    if f.loop:
        last, first = f.loop
        return "sum" if any(first <= a["index"] <= last for a in f.accesses) else "draw"
    if loose:
        return "read32"
    if any("memory" in a["source"] for a in other):                 # The address was itself loaded.
        return "touch" if stores else "ahead"
    if any("program" in a["source"] for a in other) and not stores:  # A table in the program file.
        return "pick"
    if stores:
        return "mark" if len(stores) > 1 else "set_b"
    if f.accesses and not other:
        return "one"
    return "total" if len(other) > 1 else "sum_ab"


def go_on(rows, elf, name, out, loose=(), callees=(), never=(), library=(), tails=(), asked=(), described=(), exits=(), places=(), needs=False, foreign=()):
    """The last line: the files that are still to be written, an example, and the command that checks them, with the same options. `needs`: only the joint claim has room for this code or these options."""
    joint = bool(described or exits or needs)
    same = [str(x) for option, values in (("--any-address", loose), ("--callee", map(naming.spelled, callees)), ("--never", never), ("--library", library), ("--exit", map(naming.spelled, exits)), ("--constant", asked), ("--variable", places), ("--outer", foreign)) for v in values for x in (option, v)]
    command = shlex.join(["python3", "-B", "-m", "tools.open_door.check", "--elf", str(elf), "--function", naming.spelled(name), "--dir", str(out), *same, *(x for n in described for x in ("--assumed", naming.spelled(n))), *(["--joint"] if joint else [])])
    return (f"Go on: write {pathlib.Path(out) / 'OpenDoor' / name / 'Proof.lean'} and Example.lean, see chapters 4{', 6 to 10 and 13' if library else ' and 6 to 10'} of "
            f"docs/by-hand/README.md. The closest finished example is in docs/by-hand/examples/{closest(rows, loose, never, library)}."
            f"{listing.WITH_CALLEE if callees and not joint else ''}{''.join(tails)} Then run: {command}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--elf", required=True, type=pathlib.Path)
    parser.add_argument("--function", required=True)
    parser.add_argument("--cut", action="append", default=[], type=int, metavar="N", help="end the paths at instruction N and start new ones there; needed once in every loop; may be repeated")
    parser.add_argument(cut_long.OPTION, action="store_true", help=cut_long.HELP)
    parser.add_argument("--any-address", action="append", default=[], type=int, metavar="N",
                        help="the load or store at instruction N may start at any byte of normal memory. Repeat for each such instruction. The joint claim refuses it for `ldp`")
    parser.add_argument("--callee", action="append", default=[], metavar="NAME",
                        help="a function that this one reaches by BL, also through others; give each one once")
    parser.add_argument("--never", action="append", default=[], metavar="NAME",
                        help="a called function that does not come back (__stack_chk_fail, abort); the ways to its call are left out; the tool does not check that it never comes back")
    parser.add_argument("--library", action="append", default=[], metavar="NAME",
                        help="only for a file loaded at any address: a function of another library, called through a stub (strlen); what it does is only assumed")
    parser.add_argument("--assumed", action="append", default=[], metavar="NAME",
                        help="only for the joint claim: a called function that your statement describes by NAME, NAME from \"SYMBOL\" or NAME at 0xADDRESS (chapter 'assumed functions'); the ways end at its call, and what it does is only assumed")
    parser.add_argument("--exit", action="append", default=[], metavar="NAME",
                        help="a function that this one jumps into or calls, and at whose first instruction the statement may end, such as abort, or 'NAME at 0xADDRESS' if the file has no name for it; only for the joint claim. Nothing is claimed about what runs there")
    parser.add_argument("--trap", action="append", default=[], metavar="N", type=int, help="a brk of this function, by the number of the instruction, at which the statement may end (`exits` and `traps` in the header of the joint claim)")
    parser.add_argument("--outer", action="append", default=[], metavar="NAME",
                        help="a variable that the loader finds by its name, such as stderr. The code only reads it. Or a function whose address the code loads as a number. For a file that Linux may load at any address")
    parser.add_argument("--variable", action="append", default=[], metavar="NAME",
                        help="only for a file loaded at any address: a variable of the program that the function reads or changes; NAME=ADDRESS if the file has several of that name, NAME=ADDRESS:BYTES if unnamed")
    parser.add_argument("--constant", action="append", default=[], metavar="NAME",
                        help="a constant table or text of the program file (NAME, or NAME=ADDRESS:BYTES); needed for ADR/ADRP in files loaded at any address")
    parser.add_argument("--out", required=True, type=pathlib.Path)
    opts = parser.parse_args()
    data = opts.elf.read_bytes()
    opts.assumed = naming.descriptions(data, opts.assumed, (opts.function, *opts.callee))
    opts.exit = naming.exits(data, opts.exit)
    opts.function, opts.callee, _, book = naming.take(data, opts.function, opts.callee, described=opts.assumed)
    if stack_guard.FAIL in opts.callee:
        raise SystemExit(f"ERROR: --callee {stack_guard.FAIL}: {stack_guard.FAIL} cannot be given with --callee; use --never {stack_guard.FAIL}")
    from tools.open_door import joint
    joint.only_open(shifted.movable(data), opts.never, opts.library, opts.variable, opts.exit)
    joint.refuse_unfit(opts.assumed, delete=True)
    if opts.assumed and "assumed.described" not in joint.opened():
        raise SystemExit("ERROR: --assumed: this check does not support that claim yet")
    if both := {str(x) for x in opts.assumed} & {str(opts.function), *map(str, (*opts.callee, *opts.library, *opts.never))}:
        raise SystemExit(f"ERROR: {min(both)} is given with --assumed and once more")
    if shifted.movable(data):
        try:
            shifted.File(data).read_one(opts.function)       # A wrong file or name ends here, with a clear line.
        except ValueError as why:
            raise SystemExit(f"ERROR: {why}") from None
    elif opts.variable:
        raise SystemExit("ERROR: --variable is only for a file that is loaded at any address")
    elif opts.library:
        raise SystemExit("ERROR: --library is only for a file that is loaded at any address. In a program with fixed addresses give --cut N at the call")
    else:
        check.function(data, opts.function, opts.constant, opts.callee)
    more_cuts = None
    try:
        words = listing.read(opts.elf, opts.function, opts.constant, opts.never, opts.variable, opts.callee, opts.exit, outer=opts.outer)[2]
    except ValueError:
        pass        # `write` reads the same and says why, after it has looked at the options.
    else:
        opts.cut, more_cuts = cut_long.ask(opts.function, words, opts.cut, opts.only_my_cuts)
    try:
        lines, target = write(opts.elf, opts.function, opts.cut, opts.out, opts.any_address, opts.callee, opts.never, opts.constant, book=book, library=opts.library, places=opts.variable, described=opts.assumed, exits=opts.exit, foreign=opts.outer, ends=opts.trap)
    except Gap as gap:
        raise SystemExit(f"ERROR: refused: {gap}") from None
    except ValueError as exc:
        raise SystemExit(f"ERROR: {exc}") from None
    notices = [n.notice() for n in opts.assumed if naming.by_address(n)]
    selected = [*opts.callee, *(n for n in opts.assumed if naming.by_address(n))]
    print("\n".join([*naming.lines(data, [opts.function, *opts.callee]), *notices, *lines, *([more_cuts] if more_cuts else [])]))
    print(f"wrote {target}\nprogram file sha256 {hashlib.sha256(opts.elf.read_bytes()).hexdigest()}\n"
          "These are step proofs, not a pass. What the function should do, and the proof of it, are still to be written.")
    _, at, words, _ = listing.read(opts.elf, opts.function, opts.constant, opts.never, opts.variable, selected, opts.exit, outer=opts.outer)
    through = any(shifted.through_register(word) for fn in (opts.function, *opts.callee) for word in listing.read(opts.elf, fn, opts.constant, opts.never, opts.variable, selected, opts.exit, outer=opts.outer)[2])
    # For a file with fixed addresses there is another way: a statement of one's own that names the code.
    through = through or shifted.movable(data) and any(stack_guard.target(at, i, word) == at for i, word in enumerate(words))
    through = through or from_the_file(opts.outer, lines)
    if shifted.movable(data):
        file = shifted.File(data)
        own_slot = stack_guard.used(file, at, words)
        place = own_slot
        if place is None:
            for c in opts.callee:
                c_at, c_words = file.read_one(c)
                if (place := stack_guard.used(file, c_at, c_words)) is not None:
                    break
        if opts.library or opts.variable or opts.assumed or through:
            print(JOINT + (f" Its guard has the slot {place:#x}." if place is not None else ""))
        elif opts.exit:
            print("Linux may load this file at any address, and the statement may end at an exit. Only the joint claim (CertifiedJoint) has room for that. Give `check` the same options and --joint."
                  + (f" Its guard has the slot {place:#x}." if place is not None else ""))
        else:
            print(stack_guard.how(place, own=own_slot is not None) if place is not None else shifted.HOW)
    rows, _ = listing.rows_of(opts.function, words)
    print(go_on(rows, opts.elf, opts.function, opts.out, opts.any_address, opts.callee, opts.never,
                opts.library or assumed_calls(opts.elf, opts.function, opts.cut, opts.callee, opts.never),
                [listing.tail_call(c["index"], c["names"], c["address"]) for c in listing.describe(opts.elf, opts.function, asked=opts.constant, never=opts.never, places=opts.variable, selected=selected, exits=opts.exit, outer=opts.outer)[0]["calls"]
                 if c["tail"] and c["index"] in opts.cut and not set(c["names"]) & set(opts.exit)],
                asked=opts.constant, described=opts.assumed, exits=opts.exit, places=opts.variable, foreign=opts.outer, needs=through or shifted.movable(data) and joint.needed(argparse.Namespace(**vars(opts), joint=False))))


if __name__ == "__main__":
    main()
