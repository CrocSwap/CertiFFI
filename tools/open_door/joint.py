# SPDX-License-Identifier: Apache-2.0
"""`check` for the joint claim: one statement with everything that a function may need at once, for a file that is loaded at any address or has fixed ones.

The statement is `Claim.Joint.CertifiedJoint` of the library. It has room for the stack guard, tables, variables, called functions with their code, and functions of other
libraries that are called through a stub and assumed to do what the library's contract of the same name says. `facts` reads all this from the program file, judge.lean
(`jointShape`) compares it with the statement, and `answer` says what was compared, what is assumed and what is trusted.
What this version accepts stands in `jointOpen` of judge.lean. The rest is refused.
Here the called functions need no statement of their own: the theorem is about their code, too, and Lean has checked its proof as a whole."""
import hashlib
import json
import pathlib
import re

from tools.open_door import constants, fpcr, listing, shifted, stack_guard, stubs, variables

CLAIM = "CertiFFI.Card.Entry.CallSafety.Claim.Joint.CertifiedJoint"
CONTRACTS = {"strlen": "strlen", "strcmp": "strcmp", "strchr": "strchr", "memcmp": "memcmp", "memmove": "memmove", "memcpy": "memcpy", "memset": "memset",
             "__errno_location": "errnoLocation"}             # The function as the loader looks for it, and its name in `Known`.

READ = ("strlen", "strcmp", "strchr", "memcmp")               # Somebody has read their machine code in one version of the library.


def opened():
    """The names in `jointOpen` of judge.lean: what a statement with the joint claim may use."""
    text = (pathlib.Path(__file__).parent / "judge.lean").read_text(encoding="utf-8")
    return set(re.findall(r"`([A-Za-z_.0-9]+)", re.search(r"^def jointOpen : List Name :=\n(.*?)\]$", text, re.S | re.M)[1]))


def only_open(moved, never, library, variables):
    """For `listing` and `paths`: refuse options for which `check` has no claim in this version, so that nobody starts a proof that can't be checked."""
    from tools.open_door import check
    names, claims = opened(), check.claims_open()
    for used, fits, what in ((variables, "vars" in names or "CertifiedVars" in claims, "--variable"), (moved and library, "anywhere" in names, "--library is not supported yet for a file that is loaded at any address"),
                             (moved and never, {"anywhere", "guard"} <= names or "CertifiedGuarded" in claims, "--never is not supported yet for a file that is loaded at any address")):
        if used and not fits:
            raise SystemExit(f"ERROR: {what}: this check does not support that claim yet")


def refuse_closed(moved, variables, constants, callees, signs, slot, functions):
    """Refuse what the judge would refuse, before Lean starts."""
    names = opened()
    for used, name, what in ((moved, "anywhere", "a program that can be loaded at any address"), (not moved, "fixed", "a program with fixed addresses"), (variables, "vars", "--variable"),
                             (constants, "data", "--constant"), (callees, "reaches", "a called function whose code is compared (--callee)"), (signs, "signs", "a function that signs its return address"),
                             (slot is not None, "guard", "a function with a stack guard"), (any(x["jumps"] for x in functions), "assumed.jumps", "a function that ends with a jump into another library"),
                             (any(x["inner"] for x in functions), "assumed.inner", "a called function that ends with a jump into another library"),
                             *((True, "known." + x["contract"], f"--library {x['name']}") for x in functions)):
        if used and name not in names:
            raise SystemExit(f"ERROR: the joint claim is not opened yet for {what} ({name})")


def last_jumps(codes):
    """{function: what its jumps to foreign code are}: `jumps` if it is reached from the first function by jumps alone, for then x30 is the return address of the first one, and `inner` if a call
    lies on the way. Both if there are both ways, or if no way is seen here. `codes`: {function: (address, words)}, the function itself first."""
    entries, own = {start: fn for fn, (start, _) in codes.items()}, next(iter(codes))
    found, open_ones = {fn: set() for fn in codes}, [(own, "jumps")]
    while open_ones:
        fn, how = open_ones.pop()
        if how in found[fn]:
            continue
        found[fn].add(how)
        start, words = codes[fn]
        for i, word in enumerate(words):
            if word >> 26 in (0b100101, 0b000101) and (to := entries.get(stack_guard.target(start, i, word | 1 << 31))) is not None and (to != fn or word >> 31):
                open_ones.append((to, "inner" if word >> 31 else how))
    return {fn: sorted(ways) or ["inner", "jumps"] for fn, ways in found.items()}


def registers(codes):
    """All instructions that call or jump to an address in a register, as `Sites` of judge.lean. `codes`: {function: (address, words)}, the function itself first."""
    out, ways = {"calls": [], "inner": [], "jumps": []}, last_jumps(codes)
    for fn, (start, words) in codes.items():
        for i, word in enumerate(words):
            if shifted.through_register(word):
                for kind in ["calls"] if word & 1 << 21 else ways[fn]:
                    out[kind].append(start + 4 * i)
    return out


def needed(opts):
    """Why only the joint claim has room for these options, for a file that is loaded at any address. "" if an older claim will do."""
    if opts.joint:
        return "--joint"
    if opts.library or opts.variable:
        return "--library" if opts.library else "--variable"
    if other := [n for n in opts.never if n != stack_guard.FAIL]:
        return f"--never {other[0]}"
    return "--constant together with --callee" if opts.constant and opts.callee else ""


def far(codes, outside):
    """What the judge must know of each function of another library: its stub and all calls. `codes`: {function: (address, words)}, the function itself first.
    `outside`: the stubs that paths.reached has found."""
    ways, found = last_jumps(codes), {}
    for stub in outside.values():
        found.setdefault(stub.at, stub)
    out = []
    for at, stub in sorted(found.items()):
        if stub.name not in CONTRACTS:
            raise SystemExit(f"ERROR: --library {stub.name}: the library has contracts for {', '.join(CONTRACTS)} only")
        if any(stub.name == x["name"] for x in out):
            raise SystemExit(f"ERROR: --library {stub.name}: the compared code calls it at two addresses. This is not supported yet")
        if inside := [fn for fn, (start, words) in codes.items() if start <= at < start + 4 * len(words)]:
            raise SystemExit(f"ERROR: --library {stub.name}: it lies inside {inside[0]}, whose code is compared")
        sites = {"calls": [], "inner": [], "jumps": []}
        for fn, (start, words) in codes.items():
            for i, word in enumerate(words):
                if word >> 26 in (0b100101, 0b000101) and start + 4 * i + 4 * (((word & 0x3ffffff) ^ 0x2000000) - 0x2000000) == at:
                    for kind in ["calls"] if word >> 31 else ways[fn]:
                        sites[kind].append(start + 4 * i)
        out.append(dict(name=stub.name, contract=CONTRACTS[stub.name], start=at, **sites))
    return out


def facts(slot, signs, links, functions, moved=True, places=None):
    """The argument `joint:` of judge.lean."""
    return "joint:" + json.dumps(dict(moved=moved, slot=slot, signs=signs, links=sorted(links.items()), far=functions, registers=places or {"calls": [], "inner": [], "jumps": []}), separators=(",", ":"))


def pointer_lines(pointers, codes, any_choice):
    """What stands in the answer about each function behind a pointer, and about jumps through a register for which the statement assumes nothing."""
    where = lambda at: next(f"instruction {(at - start) // 4} of {fn}" for fn, (start, words) in codes.items() if start <= at < start + 4 * len(words))
    out, told = [], {at for x in pointers for at in x["calls"] + x["inner"] + x["jumps"]}
    for x in pointers:
        places = [*map(where, x["calls"]), *(where(at) + " (by a jump at its end)" for at in sorted({*x["inner"], *x["jumps"]}))]
        out += [f"ASSUMED, NOT PROVED: {x['function']} does what its description in the statement says (`assumed` in the header, `models`), returns to its caller and keeps the registers that the calling convention names. "
                "It makes no system call, and no interrupt comes on the way.",
                f"  Reached at {', '.join(places)}. The kernel has compared these places with the program file: each is a call or jump to an address in a register.",
                "  This is a CONDITION ON THE CALLER: whoever calls the function must put the address of such a function there. This check knows no code for it.",
                f"  It may {'' if x['library'] else 'not '}change memory of the C library. Memory that the description does not name must stay as it is.",
                f"  Bytes below the stack pointer that it may change: {x['room']}. The author chose this number. A small number assumes more."]
    if pointers:
        out += ["  In these lines xN is the register at the call of the function, and [a] are the 8 bytes in memory at the address a.",
                "  A function that calls free or malloc of glibc can break the condition \"no system call\": they sometimes get memory from Linux or give it back.",
                "Shown by the certificate, for each of these functions: there is a call that meets all conditions, in which the assumptions hold and the function is really reached."]
    if any_choice:
        out += ["The statement holds for every choice of the models of the assumed functions (`Choice`): whatever such a function computes, if it does so as described."]
    for at in sorted({at for sites in registers(codes).values() for at in sites if at not in told}):
        out += [f"{where(at).capitalize()} calls or jumps to an address in a register, and the statement assumes nothing about it. So the proof itself has to show that it leads into the compared code, or that no covered run comes there."]
    return out


def far_lines(functions, rooms, outside, codes):
    """What stands in the answer about each function of another library."""
    room, stub = {x["function"]: x["room"] for x in rooms}, {s.name: s for s in outside.values()}
    where = lambda at: next(f"instruction {(at - start) // 4} of {fn}" for fn, (start, words) in codes.items() if start <= at < start + 4 * len(words))
    out = []
    for x in functions:
        places = [*map(where, x["calls"]), *(where(at) + " (by a jump at its end)" for at in sorted({*x["inner"], *x["jumps"]}))]
        one = stub[x["name"]]
        out += [f"ASSUMED, NOT PROVED: {x['name']} does what the contract Claim.Library.C.{x['contract']} in CertiFFI/Card/Entry/CallSafety/LibraryC.lean says, and makes no system call.",
                *(["  That it makes no system call was read in the machine code of glibc 2.39 (Ubuntu 2.39-0ubuntu8.9). For another library or version somebody has to look again."] if x["contract"] in READ else []),
                f"  Called at {', '.join(places)}. The kernel has compared these places and the address {x['start']:#x} with the statement. These are all calls of it in the compared code.",
                (f"  At this address stands a stub: a few instructions of the linker that jump to the address in the slot {one.slot:#x}. The file names there: {one}. The assumption covers stub and function together." if one.slot is not None else
                 "  At this address stands the linker's stub of an IFUNC with this name: the program picks the code when it starts. The name comes from the symbol table of this file. Nobody has compared it with the code. The assumption covers the stub and whatever code is picked." if one.chosen else
                 "  At this address the program file has a function with this name. The name comes from the symbol table of this file. Nobody has compared it with the code."),
                f"  Bytes below the stack pointer that it may change: {room[x['name']]}. The author chose this number. A small number assumes more."]
    if functions:
        out += ["A CONDITION OF EACH CALL: nothing interrupts it, neither in the function nor in the library function: no interrupt, no page fault, no signal. The library's code must be in memory already, too.",
                "If one of these is false in a call of the function, the result says nothing about that call."]
    if any(s.slot is not None for s in stub.values()):
        out += ["TRUSTED FOR THIS, not proved: before the program starts, the loader finds each of these functions in the library that the file names, and writes its address into the slot. The file asks for that (-z now), "
                "and the slot is closed for writing then. If another file takes over such a name (LD_PRELOAD), other code runs, and this result is not about it."]
    return out


def answer(opts, folder, data, name, book):
    """The rest of `check` for the joint claim. Returns the exit code."""
    from tools.open_door import check, paths
    if opts.assumed:
        raise SystemExit("ERROR: --assumed is not supported together with the joint claim. For a function of the C library give --library")
    moved = shifted.movable(data)
    if not moved and stack_guard.FAIL in opts.never:
        raise SystemExit("ERROR: a function with a stack guard in a program with fixed addresses is not supported yet. Build the program so that it can be loaded at any address (-pie)")
    if opts.any_address:
        raise SystemExit("ERROR: --any-address is not supported yet together with the joint claim")
    outside, links, edges = {}, {}, {}
    order, _, gone = paths.reached(opts.elf, name, opts.callee, opts.never, (), opts.constant, book=book, edges=edges, library=opts.library, outside=outside, places=opts.variable)
    if open_calls := [(at, other) for at, (other, _) in sorted(gone.items()) if at not in outside and other not in opts.never]:
        (fn, i), other = open_calls[0]
        raise SystemExit(f"ERROR: {fn}, instruction {i}: a call of {other}. The joint claim speaks of every function that is reached: give --callee, --library or --never {other}")
    try:
        file = shifted.File(data) if moved else constants.Fixed(data)
        spans = [(fn, at, len(words)) for fn in (*order, name) for at, words in [file.read_one(fn) if moved else check.function(data, fn)]]
        given, places = check.constants_of(data, opts.constant, spans), check.variables_of(data, opts.variable, spans)
        ranges = listing.ranges_of(data, opts.constant, opts.variable, spans)
        codes = {fn: file.function(fn, order, ranges, opts.library, opts.never, links if places else None, True) if moved else check.function(data, fn) for fn in (name, *order)}
        for (one, at, count), (other, start, _) in zip(laid := sorted(spans, key=lambda x: x[1]), laid[1:]):
            if at + 4 * count > start:
                raise ValueError(f"the code of {one} and of {other} overlap in the file")
    except ValueError as why:
        raise SystemExit(f"ERROR: {why}") from None
    slot, reading = check.guards(data, edges, {name: codes[name], **{c: codes[c] for c in reversed(order)}})[:2] if moved else (None, [])
    signs = any(word in shifted.SIGNING_WORDS for _, words in codes.values() for word in words)
    functions = far(codes, outside)
    refuse_closed(moved, opts.variable, opts.constant, order, signs, slot, functions)
    for x in functions:
        print(f"ASSUMED, NOT PROVED: what {x['name']} does.", flush=True)
    files, memories, texts = [], {}, {}
    more = {k: v for k, v in dict(never=opts.never, places=opts.variable).items() if v}
    for fn in (*order, name):
        mine = check.sources(folder, fn)
        texts[fn] = check.written(opts.elf, fn, (), opts.constant, **more)
        if mine[0].read_text(encoding="utf-8") != texts[fn][0]:
            raise SystemExit(f"NOT CHECKED: {mine[0].relative_to(folder)} is not what `listing` writes for this program file. Run `listing` again for this file, with the same options")
        memories[fn] = check.described(mine, fn)
        files += mine
    added = {fn: check.further(folder, fn, files) for fn in codes}
    result = check.judged(opts, folder, files, name, *codes[name], texts[name][1], [(c, *codes[c], texts[c][1], True) for c in order], memories, moved=moved, given=given, added=added, places=places,
                          joint=facts(slot, signs, links, functions, moved, registers(codes)))
    found = result.get("joint")
    if result.get("claim") != CLAIM or not found or [x["function"] for x in found["rooms"]] != [x for x in dict.fromkeys(r["function"] for r in found["rooms"])] or \
            {x["function"] for x in found["rooms"]} != {x["name"] for x in functions} or len(result.get("variables", ())) != len(places) or \
            any(set(x[kind]) - set(sites) for x in found["pointers"] for kind, sites in registers(codes).items()):
        raise SystemExit("NOT CHECKED: the judging program did not answer for everything that was asked")
    floating = fpcr.lines(file) if found["vectors"] == "float" else []

    for line in check.landing_lines(data):
        print(f"\n{line}")
    print(f"\nTHE STATEMENT, OpenDoor.{name}.result:\n{result['statement']}\n\nWHAT IT USES FROM THE FILES:\n" + ("\n".join(result["definitions"]) or "none"))
    for fn in codes:
        if added[fn]:
            print(f"\nFURTHER FILES of {fn}, checked like its Proof.lean: {', '.join(added[fn])}")
        for other in check.unread(folder, fn, files):
            print(f"\nNOT CHECKED, because neither Proof nor Example of {fn} imports it: {other if other.isprintable() else ascii(other)}")
    print(f"\nTHE EXAMPLE, {result['example_name']}:\n{result['example']}")
    if result["meanings"]:
        print(f"\nATTENTION: The author has given signs or numbers a meaning of their own: {', '.join(result['meanings'])}. The text above does not show where. "
              "Read these definitions before you trust the statement.")
    print(f"\nAXIOMS: {', '.join(result['axioms']) or 'none'}")
    leaves = check.leave_out_lines(result.get("may_leave_out") or {}, joint=True)
    assumed = [x["name"] for x in functions] + [x["function"] for x in found["pointers"]]
    print((f"\nCHECKED, CONDITIONAL on {check.listed(assumed)}, NOT A PASS{check.nobody_proved(assumed)}" if assumed else "\nCHECKED, NOT A PASS: a new kernel accepts the proof of the statement above.") + leaves)
    if assumed:
        print("A new kernel accepts the proof of the statement above, which rests on what is assumed below. If an assumption is false for this program, Lean can't notice it.")
    print("\n".join(far_lines(functions, found["rooms"], outside, codes)))
    print("\n".join(pointer_lines(found["pointers"], codes, found["any_choice"])))
    shown = {s.name: s for s in outside.values()}
    for x in found["rooms"]:
        if shown[x["function"]].slot is None and not shown[x["function"]].chosen:
            print("\n".join([f"A PLAIN LOOK at the code of {x['function']}, which proves nothing:", *("    " + line for line in check.look(opts.elf, x["function"], x["room"]))]))
    print(f"Nobody has compared the statement with the request.\nThe statement applies {CLAIM} of the library. It holds only under the conditions of that claim. Read \"What a pass means and assumes\" in docs/MATRIX.md.\n"
          f"THE FILE: this result is about {opts.elf.name if opts.elf.name.isprintable() else ascii(opts.elf.name)} with sha256 {hashlib.sha256(data).hexdigest()}, not about another copy, such as an installed one. The kernel has compared the code of these functions with it:")
    for fn, (at, words) in codes.items():
        print(f"  {fn} at {at:#x}" + (f" in the file, base + {at:#x} in memory" if moved else "") + f", {len(words)} instructions")
    guard = [] if slot is None else stack_guard.lines(name, slot, signs, reading)
    linked = [f"PLACES OF THE LOADER. The kernel has compared: at base + {place:#x} stands the address base + {goes:#x}. TRUSTED FOR THIS, not proved: the loader has written it there, as the file asks." for place, goes in sorted(links.items())]
    for line in [*check.constant_lines(given, opts.constant, moved), *guard, *variables.lines(places, result["variables"]), *linked, *check.moved_lines(data, name, codes[name][0], slot, joint=True), *([] if moved else check.loader_lines(data, name)), *floating]:
        print(line)
    for n, x in found_calls(gone, outside):
        print(f"LEFT OUT: {n} calls {x}. The proof shows that no run that the statement covers comes there.")
    if not found["one_answer"]:
        print("SEVERAL ANSWERS: the statement does not say that the function gives exactly one result (`exactly`). It names a set of answers that are allowed. Read `value` above, and say in your answer what it leaves open.")
    if found["unlisted"]:
        print(f"CALLS THAT THE STATEMENT DOES NOT TELL: whether, how often, in which order and with which arguments the function calls {check.listed(found['unlisted'])}. The list `listed` in the header could say it.")
    print(f"STACK: at a call the function and all that it calls may change, below the stack pointer, as many bytes as `stack` says, and the caller must have them there:\n  {found['stack']}\n"
          f"  It is never more than {found['max_stack']} (`maxStack`), and a multiple of 16. The first variable stands for the arguments, the second for the contents of the memory.")
    if not found["counted"]:
        print("The statement does not say how many instructions the function takes.")
    if opts.not_sealed:
        print(check.OPEN)
    if opts.lean:
        print("With --lean, this script can't know whether the compiled library is up to date. If it is not, the result can rest on old parts of it.")
    print(check.not_covered(data))
    print("\n".join(vector_lines(found["vectors"], assumed) + check.limits(CLAIM, assumed, True, signs, [x["name"] for x in functions])))
    return check.CONDITIONAL if assumed else 0


def found_calls(gone, outside):
    """The calls that --never leaves out: (instruction, name)."""
    return [(f"instruction {i} of {fn}", other) for (fn, i), (other, _) in sorted(gone.items()) if (fn, i) not in outside]


def vector_lines(kind, assumed):
    """What the joint claim says about V0 to V31. `kind`: `vectors` in the header."""
    if kind == "kept" and not assumed:
        return []
    who = {"kept": f"The function's own code leaves them alone, but {' or '.join(assumed)} may change them."}.get(
        kind, "The function works with them, so the program must be allowed to run vector instructions. Ordinary Linux programs are, most kernel code is not.")
    return ["VECTOR REGISTERS. Say this in your answer, too:", f"- {who}",
            "- After the call only the lower halves of v8 to v15 (d8 to d15) are sure to be as before. v0 to v7, v16 to v31 and the upper halves of v8 to v15 may hold anything"
            + (", but for the result in v0, if the statement names one (`Vectors.float`)." if kind == "float" else "."),
            "- Copies of the data can stay in these registers after the return, also of secret data.",
            *([] if kind == "float" else ["- The theorem does not say what v0 holds. If the C function returns double, float, a vector or a struct made of these, this result says nothing about it."])]
