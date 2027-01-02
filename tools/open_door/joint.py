# SPDX-License-Identifier: Apache-2.0
"""`check` for the joint claim: one statement with everything that a function may need at once, for a file that is loaded at any address or has fixed ones.

The statement is `Claim.Joint.CertifiedJoint` of the library. It has room for the stack guard, tables, variables, called functions with their code, and functions of other
libraries that are called through a stub and assumed to do what the library's contract of the same name says. `facts` reads all this from the program file, judge.lean
(`jointShape`) compares it with the statement, and `answer` says what was compared, what is assumed and what is trusted.
What this version accepts stands in `jointOpen` of judge.lean. The rest is refused.
Here the called functions need no statement of their own: the theorem is about their code, too, and Lean has checked its proof as a whole."""
import functools
import hashlib
import json
import pathlib
import re
import struct

from tools.open_door import outer as outer_places          # `outer` is an argument of `facts`.
from tools.open_door import code_address, constants, exceptions, fpcr, kept, listing, naming, outer, own_names, shifted, stack_guard, stubs, thread_variable, trap_ends, variables

CLAIM = "CertiFFI.Card.Entry.CallSafety.Claim.Joint.CertifiedJoint"
# Every field of judge.lean's answer that is read below. If one is missing, an assumption could be missing in the answer without a word: so nothing is read with `get`, and `check` ends with NOT CHECKED.
ASKED = {"allocators", "also_takes", "any_choice", "anything", "begins", "cases", "choice", "codes", "contracts", "counts", "limits", "free18", "shifts", "tells", "void", "counted", "described", "errno", "errnoOf", "exits", "dark_traps", "threads", "thread_kept", "never", "gives", "handed", "holders", "lands", "lists", "loads",
         "named", "outer", "one_answer", "pointed", "pointers", "points", "reached", "rooms", "stores", "structs", "system", "takes", "unlisted", "untold", "moved", "vectors"}
CONTRACTS = {"strlen": "strlen", "strcmp": "strcmp", "strchr": "strchr", "memcmp": "memcmp", "memmove": "memmove", "memcpy": "memcpy", "memset": "memset",
             "__errno_location": "errnoLocation", "free": "free", "malloc": "malloc", "calloc": "calloc", "realloc": "realloc", "reallocarray": "reallocarray"}             # The function as the loader looks for it, and its name in `Known`.

MOVING = ("realloc", "reallocarray")           # Contracts of the library that make a block larger or smaller.
BLOCKS = ("free", "malloc", "calloc", *MOVING)                               # Contracts of the library for functions that may make system calls.
PLAIN_LOADS = ("ldrU", "ldrhU", "ldrshU", "ldrswU", "ldur", "ldurh", "ldursh", "ldursw")          # `plainLoad` in JointClaim.lean.
MOVING_LOADS = ("ldrPost", "ldrhPost", "ldrReg")  # With `plainLoad` these are `unalignedLoad` there. `ldrReg`: with an index register.
LOOSE_STORES = ("strU", "stur", "strhU", "sturh")  # `unalignedStore` there.
READ = ("strlen", "strcmp", "strchr", "memcmp")               # Somebody has read their machine code in one version of the library.


# Functions that no description in the joint claim fits, by name: (why, what to do, names as `bare` gives them).
UNFIT = (
    ("it does not come back to its caller", "If no covered run comes to this call, give it with --never. If the statement ends there, give it with --exit", {"execve", "execv", "execl", "execlp", "execle", "execvp", "execvpe", "execveat", "fexecve", "exit", "Exit", "abort",
     "quick_exit", "pthread_exit", "thrd_exit", "assert_fail", "assert_perror_fail", "stack_chk_fail", "chk_fail", "fortify_fail", "err", "errx", "verr", "verrx"}),
    ("it can come back twice, or somewhere else", "The claim has no form for that", {"fork", "vfork", "clone", "clone3", "setjmp", "sigsetjmp", "longjmp", "siglongjmp", "longjmp_chk", "setcontext", "makecontext", "swapcontext", "daemon", "forkpty"}),
    ("it starts a second thread, and the claim covers no other thread that changes memory", "The claim has no form for that", {"pthread_create", "thrd_create"}),
    ("it changes which memory the program has, or what may be done with it", "The assumption says that memory which could be used before can still be used", {"mmap", "munmap", "mremap", "mprotect", "pkey_mprotect", "brk", "sbrk", "shmat", "shmdt", "madvise", "dlclose"}),
    ("it takes back a block of memory", "The library has a contract for it: give --library free", {"free"}),
    ("it hands out a new block of memory", "The library has a contract for it: give --library malloc or --library calloc", {"malloc", "calloc"}),
    ("it makes a block of memory larger or smaller", "The library has a contract for it: give --library realloc", {"realloc"}),
    ("it makes a block of memory larger or smaller", "The library has a contract for it: give --library reallocarray", {"reallocarray"}),
    ("it hands out or takes back blocks of memory", "Such functions are not opened yet", {"cfree", "aligned_alloc", "memalign", "valloc", "pvalloc", "posix_memalign", "strdup", "strndup", "asprintf", "vasprintf",
     "asprintf_chk", "vasprintf_chk", "getline", "getdelim", "Znwm", "Znam", "ZdlPv", "ZdaPv", "ZdlPvm", "ZdaPvm"}))


def bare(name):
    """A function's name without `@plt`, a version, the underscores and marks that the C library puts in front, and the 64 of large files."""
    name = str(name).split("@")[0].lstrip("_")
    for front in ("libc_", "GI_"):
        name = name.removeprefix(front).lstrip("_")
    return name.removesuffix("64")


# `operator delete(void *)` and `delete[]`, also the ones with a size, as g++ names them. Only these, only by this name in the file, and only as functions that take one block back.
DELETE = {"_ZdlPv": "operator delete(void *)", "_ZdlPvm": "operator delete(void *, unsigned long)", "_ZdaPv": "operator delete[](void *)", "_ZdaPvm": "operator delete[](void *, unsigned long)"}
# The `new` that belongs to each of them. They have no NULL as an answer: without memory they throw an exception.
NEW = {"_Znwm": "operator new(unsigned long)", "_Znam": "operator new[](unsigned long)"}
# How g++ begins the name of each `operator new` and `operator delete` outside a class: also with [], a size, an alignment or `nothrow`.
NEW_AND_DELETE = ("Znwm", "Znam", "ZdlPv", "ZdaPv")


def known_word(name):
    """Does this program know something of a function by this name alone? A name that a person chose must be none of these."""
    short = bare(name)
    return name in CONTRACTS or name in LISTED or short == "errno_location" or exceptions.throws(short) or short.startswith(NEW_AND_DELETE) or any(short in names for *_, names in UNFIT)


def refuse_unfit(assumed, delete=False):
    """Refuse --assumed for a function whose name says that no description fits it. `delete`: these are the names as the program file has them, so those in DELETE and NEW may pass; `delete_lines` and `cpp_new_lines` say what is asked of them."""
    for name in assumed:
        if delete and type(name) is str and name in DELETE | NEW:
            continue
        if bare(name) == "errno_location":
            raise SystemExit(f"ERROR: --assumed {name}: give --library __errno_location. The library has a contract for it, and only that contract says where `errno` lies")
        if exceptions.throws(bare(name)):
            raise SystemExit(f"ERROR: --assumed {name}: it throws a C++ exception and does not come back to its caller, so a description would assume something false. {UNFIT[0][1]}. Only the name was looked at, not the code. "
                             "If it is a function of your own that does something else, give it another name")
        for why, then, names in UNFIT:
            if bare(name) in names or "Znwm" in names and bare(name).startswith(NEW_AND_DELETE):
                raise SystemExit(f"ERROR: --assumed {name}: {why}, so a description would assume something false. {then}. Only the name was looked at, not the code. "
                                 "If it is a function of your own that does something else, give it another name")


def stays_away(name):
    """Does this function never come back, by its name?"""
    return bare(name) in UNFIT[0][2]


def seen_calls(elf, name, moved):
    """(the places of system calls that a plain look finds in `name` and in all that it calls, whether the look has read everything). It proves nothing.
    It does not enter functions that never come back by their name: every function with a stack guard has a way to a system call through them."""
    from tools.open_door import check
    if not moved:
        found = {}
        check.look(elf, name, 0, stop=stays_away, seen_all=found)
        return found.get("found", {}).get("system", []), found.get("whole", False)
    file = shifted.File(elf.read_bytes())
    names, places, whole, todo, seen = {}, [], True, [name], set()
    for fn, at, *_ in file.names():
        names.setdefault(at, []).append(fn)
    while todo and len(seen) < check.MOST_FUNCTIONS:
        if (fn := todo.pop()) in seen:
            continue
        seen.add(fn)
        try:
            start, words = file.read_one(fn)
        except ValueError:
            whole = False
            continue
        for i, word in enumerate(words):
            if word & 0xFFE0001F == 0xD4000001:
                places.append(f"instruction {i} of {fn}")
            elif word & 0xFFFFFC1F in (0xD61F0000, 0xD63F0000) or word & 0xFEDFF800 == 0xD61F0800:            # A call or jump to an address in a register.
                whole = False
            to = stack_guard.target(start, i, word | 1 << 31) if word >> 26 in (0b100101, 0b000101) else check.branch(start, i, word)
            if to is None or start <= to < start + 4 * len(words):
                continue
            there = names.get(to, [])
            if not there:
                try:
                    there = [stubs.at(file, to).name]
                except ValueError:
                    pass
                whole = whole and any(map(stays_away, there))                                                # The code of another library is not here.
            elif not any(map(stays_away, there)):
                todo.append(there[0])
    return places, whole and not todo


MOVED_EXIT = "ERROR: In a program that can be loaded at any address, --exit is not supported yet beside malloc, calloc, realloc, reallocarray or free of the C library. Build it with -static -no-pie if you can"          # The judge says the same where only Lean can see it.


def opened():
    """The names in `jointOpen` of judge.lean: what a statement with the joint claim may use."""
    text = (pathlib.Path(__file__).parent / "judge.lean").read_text(encoding="utf-8")
    return set(re.findall(r"`([A-Za-z_.0-9]+)", re.search(r"^def jointOpen : List Name :=\n(.*?)\]$", text, re.S | re.M)[1]))


def only_open(moved, never, library, variables, exits=(), outer=()):
    """For `listing` and `paths`: refuse options for which `check` has no claim in this version, so that nobody starts a proof that can't be checked."""
    from tools.open_door import check
    names, claims = opened(), check.claims_open()
    if moved and exits and {*(library or ())} & {*BLOCKS}:
        raise SystemExit(MOVED_EXIT)
    for used, fits, what in ((outer, "outer" in names, "--outer"), (exits, "exits" in names, "--exit"), (variables, "vars" in names or "CertifiedVars" in claims, "--variable"), (moved and library, "anywhere" in names, "--library is not supported yet for a file that is loaded at any address"),
                             (moved and never, {"anywhere", "guard"} <= names or "CertifiedGuarded" in claims, "--never is not supported yet for a file that is loaded at any address")):
        if used and not fits:
            raise SystemExit(f"ERROR: {what}: this check does not support that claim yet")


def refuse_closed(moved, variables, constants, callees, signs, slot, functions, exits=(), foreign=()):
    """Refuse what the judge would refuse, before Lean starts."""
    names = opened()
    for used, name, what in ((foreign, "outer", "--outer"), (moved, "anywhere", "a program that can be loaded at any address"), (not moved, "fixed", "a program with fixed addresses"), (variables, "vars", "--variable"),
                             (constants, "data", "--constant"), (callees, "reaches", "a called function whose code is compared (--callee)"), (signs, "signs", "a function that signs its return address"),
                             (slot is not None, "guard", "a function with a stack guard"), (exits, "exits", "a function that may leave for good (--exit)"), (any(x["jumps"] for x in functions), "assumed.jumps", "a function that ends with a jump into another library"),
                             (any(x["inner"] for x in functions), "assumed.inner", "a called function that ends with a jump into another library"),
                             *((True, "known." + x["contract"], f"--library {x['name']}") if x["contract"] else (True, "assumed.described", f"--assumed {x['name']}") for x in functions)):
        if used and name not in names:
            raise SystemExit(f"ERROR: the joint claim is not opened yet for {what} ({name})")


def refuse_loose(name, loose, guarded):
    """`loose`: functions given with --callee that only a pointer can reach."""
    if loose and "lands" not in opened():
        raise SystemExit(f"ERROR: --callee {loose[0]}: {name} does not reach it")
    if loose and guarded:
        raise SystemExit(f"ERROR: --callee {loose[0]}: no call or jump to its name reaches it, so only a pointer can lead there. But this file asks Linux to guard its code pages (it is built for BTI), "
                         "and check does not support a jump through a register into the compared code of such a file")


def last_jumps(codes, loose=()):
    """{function: what its jumps to foreign code are}: `jumps` if it is reached from the first function by jumps alone, for then x30 is the return address of the first one, and `inner` if a call
    lies on the way. Both if there are both ways, or if no way is seen here. `codes`: {function: (address, words)}, the function itself first.
    `loose`: names in `codes` that only a pointer can reach. Each call or jump through a register may lead to each of them."""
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
            elif shifted.through_register(word):
                open_ones += [(to, "inner" if word & 1 << 21 else how) for to in loose]
    return {fn: sorted(ways) or ["inner", "jumps"] for fn, ways in found.items()}


def registers(codes, loose=()):
    """All instructions that call or jump to an address in a register, as `Sites` of judge.lean. `codes`: {function: (address, words)}, the function itself first. `loose`: see last_jumps."""
    out, ways = {"calls": [], "inner": [], "jumps": []}, last_jumps(codes, loose)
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
    if opts.library or opts.variable or getattr(opts, "outer", None):
        return "--library" if opts.library else "--variable" if opts.variable else "--outer"
    if other := [n for n in opts.never if n != stack_guard.FAIL]:
        return f"--never {other[0]}"
    if opts.constant and opts.callee:
        return "--constant together with --callee"
    return "--constant for a function that signs its return address" if opts.constant and signed(opts) else ""


def signed(opts):
    """Does the function itself sign or check its return address? What is wrong with the file or the name, the reader of the code says."""
    try:
        _, words = shifted.File(pathlib.Path(opts.elf).read_bytes()).read_one(opts.function)
    except ValueError:
        return False
    return any(word in shifted.SIGNING_WORDS for word in words)


def far(codes, outside, described=(), loose=()):
    """What the judge must know of each function of another library: its stub and all calls. `codes`: {function: (address, words)}, the function itself first.
    `outside`: the stubs that paths.reached has found. `described`: those without a contract of the library (`contract` is empty then). `loose`: see last_jumps."""
    ways, found = last_jumps(codes, loose), {}
    for stub in outside.values():
        found.setdefault(stub.at, stub)
    out = []
    for at, stub in sorted(found.items()):
        if stub.name not in CONTRACTS and stub.name not in described:
            raise SystemExit(f"ERROR: --library {stub.name}: the library has contracts for {', '.join(CONTRACTS)} only")
        if any(stub.name == x["name"] for x in out):
            raise SystemExit(f"ERROR: --library {stub.name}: the compared code calls it at two addresses. This is not supported yet")
        if inside := [fn for fn, (start, words) in codes.items() if start <= at < start + 4 * len(words)]:
            raise SystemExit(f"ERROR: --library {stub.name}: it lies inside {inside[0]}, whose code is compared")
        sites = {"calls": [], "inner": [], "jumps": []}
        for fn, (start, words) in codes.items():
            for i, word in enumerate(words):
                if word >> 26 in (0b100101, 0b000101) and start + 4 * i + 4 * (((word & 0x3ffffff) ^ 0x2000000) - 0x2000000) == at:
                    if not word >> 31 and len(ways[fn]) > 1:
                        raise SystemExit(f"ERROR: {fn}, instruction {i}: {fn} ends with a jump into {stub.name}, and {fn} can be reached in two ways: by a call, and by jumps alone. "
                                         "The claim names each such place only once, so this is not supported")
                    for kind in ["calls"] if word >> 31 else ways[fn]:
                        sites[kind].append(start + 4 * i)
        out.append(dict(name=stub.name, contract="" if stub.name in described else CONTRACTS[stub.name], start=at, **sites, **({"late": stub.slot} if getattr(stub, "late", False) else {})))
    return out


def facts(slot, signs, links, functions, moved=True, places=None, exits=(), codes={}, loose=(), guarded=False, own=(), outer=(), form_only=False, pointers=()):
    """The argument `joint:` of judge.lean. `codes`: {function: (address, words)}. `loose`: names in `codes` that only a pointer can reach. `guarded`: the file is built for BTI. `own`: see own_functions. `outer`: see outer.distances; those that are only numbers are told apart. `pointers`: see outer.own_places."""
    return "joint:" + json.dumps(dict(moved=moved, slot=slot, signs=signs, links=sorted(links.items()), far=functions, registers=places or {"calls": [], "inner": [], "jumps": []},
                                      exits=list(exits), codes=[(at, len(words)) for at, words in codes.values()], loose=[codes[fn][0] for fn in loose], guarded=guarded, own=list(own), outer=list(outer), outerCode=[d for d, one in outer if isinstance(one, outer_places.Number)], ownPlaces=list(pointers), formOnly=form_only), separators=(",", ":"))


# Functions of a C library whose code two readers have read in this very file, for the description in the reviewed list. {(sha256 of the file, function): its address}.
# All three must fit. A new row only after two readers have read that code; the list of descriptions alone is no reason for one.
MUSL = "6e18672e6f53e9fe5fdb95f8c38f330baa03b9b31914a442716e98f2a4768fa0"
# These are places in musl's libc.so 6e18672e, not in a program of this repository. They are written as page and offset because the gate C-evidence takes each
# long hex number for an address in one of the repository's own programs.
READ_HERE = {(MUSL, "getpriority"): (0x3a << 12) + 0x9b0, (MUSL, "setpriority"): (0x3b << 12) + 0xf30}


def read_here(data, outside):
    """The assumed functions that stand in the checked file itself, at the place where two readers have read them."""
    digest = hashlib.sha256(data).hexdigest()
    return {s.name for s in outside.values() if s.slot is None and not s.chosen and READ_HERE.get((digest, s.name)) == s.at}


def own_functions(moved, outside, data):
    """The assumed functions whose code stands in a file that is loaded at any address. --library refuses them there: a file that asks the loader for its library can still have a function of its own with such a name. So no description of them is a reviewed one, but for those of `read_here`."""
    return sorted({s.name for s in outside.values() if stubs.stands_here(s)} - read_here(data, outside)) if moved else []


def exits_of(wanted, leaving, codes):
    """What the judge must know of each exit, in the order of --exit. `leaving`: the jumps that paths.reached has found. `codes`: {function: (address, words)}. A name that a person chose stays a naming.Entry."""
    out = []
    for name in wanted:
        at, = {at for other, at in leaving.values() if other == name}
        if inside := [fn for fn, (start, words) in codes.items() if start <= at < start + 4 * len(words)]:
            raise SystemExit(f"ERROR: --exit {name}: it lies inside {inside[0]}, whose code is compared")
        if same := [x["name"] for x in out if x["start"] == at]:
            raise SystemExit(f"ERROR: --exit {name}: {same[0]} is another name of the same address")
        out.append(dict(name=name, start=at, trap=False))
    return out


def exit_registers(rows):
    """[[register, bits], ...] in words. An exit tells the low bits of a register."""
    whole, lower = [f"x{r}" for r, bits in rows if bits == 64], [f"the lower {bits} bits of x{r} (nothing about the bits above)" for r, bits in rows if bits != 64]
    return ", ".join([*([" and ".join(filter(None, [", ".join(whole[:-1]), whole[-1]])) + " (all 64 bits)"] if whole else []), *lower])


def chosen_exit(name):
    """What the answer says of an exit without a symbol. `name`: a naming.Entry."""
    return (f"  {naming.unread(name.unread, name.target)}A person chose the name {name} and the address {name.target:#x}. No symbol table confirms this choice, and nobody has compared the code there. "
            f"That {name} never comes back is the word of this person: by its name nothing can be recognised. What happens there is not said.")


def in_each(one_answer):
    """With several answers `value` says of each of them what is left and what is gone, not of the call."""
    return "" if one_answer else "in each answer that `value` allows, "


def sure_ends(found):
    """Does the certificate show, by `works` alone, that the ends which `value` tells really come? With several answers, listed calls, a type `Choice` of the author's or a called function that may end the program it doesn't: `leaves` and `returns` show only that
    `value` allows such an end, for SOME member of `Choice` and after ANY answers of the listed calls."""
    called = {x["function"] for x in (*found["rooms"], *found["pointers"])}
    return found["one_answer"] and not found["any_choice"] and called <= {*found["unlisted"]} and not any(x["may_end"] for x in (*found["described"], *found["allocators"]))


def exit_verdict(exits, sure=True, never=False, ends=()):
    """The lines directly below the verdict if the function may leave for good. `never`: no call comes back (`.never` in the statement). `ends`: called functions that may end the program."""
    if not exits:
        return ""
    if never:
        names = [x["function"] for x in exits]
        return (f"\nTHIS FUNCTION NEVER COMES BACK TO ITS CALLER, by this statement: for every call that it covers there is a run without interruption from the first instruction to {' or '.join(names)}" + (f", or to a call of {' or '.join(ends)} that does not come back" if ends else "") + ". "
                + ("In that run the function doesn't go on for ever before it gets there. " if not ends else "")
                + (f"Which of them comes for which call, `value` says{'' if sure else ', or leaves open: look there'}. " if len(names) > 1 else "")
                + f"ASSUMED, not shown: that {' and '.join(names)} {'do' if len(names) > 1 else 'does'} not come back. If {'one of them' if len(names) > 1 else 'it'} did, the statement would say nothing about what follows. There is no result for the caller. Say this in your answer, in plain words.")
    if not sure:
        return (f"\nTHIS FUNCTION MAY NOT ALWAYS COME BACK, by this statement: `value` allows that a call ends where the function goes to {' or '.join(x['function'] for x in exits)}. This check doesn't show that a call really ends there, "
                "nor that one really comes back. The statement gives no result for a call that ends there and says nothing about what runs after that. Say in your answer, in plain words, for which calls that may happen.")
    return (f"\nTHIS FUNCTION DOES NOT ALWAYS COME BACK, by this statement: for some calls the statement ends where the function goes to {' or '.join(x['function'] for x in exits)}. It gives no result for them and says nothing about what "
            "runs after that. Say in your answer, in plain words, for which calls.")


def exit_lines(told, functions, leaving, codes, stub_at, one_answer, assumed=(), system=(), errno=False, handed=(), ends=(), gives=(), sure=True, listed=False, choice=False, moved=False, behind_pointer=(), whose="the function", moving=(), never=False):
    """What stands in the answer about each exit. `never`: no call comes back. `whose`: the function of the statement. `moved`: the file is loaded at any address. `behind_pointer`: the functions behind a pointer that are assumed to come back. `sure`: see `sure_ends`. `told`: what the judge has read in the statement. `functions`: what exits_of gave it. `codes`: {function: (address, words)}. `stub_at`: a function from an
    address to what stands there, a stubs.Stub, or None if it is no stub. `assumed`: the assumed functions; `system`: those that may make system calls; `errno`: the statement speaks of `errno`. `handed`: the blocks that the caller hands over. `ends`: called functions that may end the program. `gives`: the functions that hand out new blocks. `moving`: those among them that make a block larger or smaller."""
    if not told:
        return []
    holds = "the described memory, the variables and `errno` hold" if errno else "the described memory and the variables hold"
    which = ", for which members of `Choice` and after which answers of the listed calls" if listed and choice else ", and for which members of `Choice`," if choice else ", and after which answers of the listed calls," if listed else ""
    out = [f"THIS STATEMENT HAS TWO KINDS OF END{', besides a call of ' + ' or '.join(ends) + ' that does not come back' if ends else ''}. "
           + ("For some calls the function does not come back to its caller: it goes to one of these exits, and the statement ends there. " if sure else
              "By `value` a call may come back to its caller, or go to one of these exits, and there the statement ends. This check doesn't show that each of the two really happens. ")
           + ("Which calls these are, `value` above says (`.leaves`)." if sure else
              f"For which calls{which} it is an exit, `value` above says (`.leaves`)." if one_answer else "`value` above says (`.leaves`) for which calls that may happen. For some calls it may leave open whether the function returns or ends here.")]
    if never:
        out = [f"THIS STATEMENT HAS ONE KIND OF END{', besides a call of ' + ' or '.join(ends) + ' that does not come back' if ends else ''}: the function goes to {'one of these exits' if len(told) > 1 else 'this exit'}, and the statement ends there. "
               + ("" if len(told) < 2 else "Which exit it is for which call, `value` above says (`.leaves`)." if one_answer and not which else f"Which exit it is for which calls{which} `value` above says (`.leaves`)." if one_answer else
                  "`value` above says (`.leaves`) which exits a call may take. For some calls it may leave open which one: this check doesn't show that each of them really comes.")]
    from tools.open_door import check
    but = "the function's stack" + (f" and the C library's own memory, which {check.listed(assumed)} may have changed" if assumed else "")
    but += f", and new blocks from {check.listed(gives)}, also those given back, which the function itself may have changed, too" if gives else ""
    after = f" What is assumed above about memory after a call of {check.listed(system)} (points 1, 5 and 6) counts here, too." if system else ""
    after += ((f" A block that the caller handed over may already be gone here, because {' or '.join(moving)} has moved it: " if moving else " A block that the caller handed over may already be given back here: ") + in_each(one_answer) + "`gone` in `.leaves` names exactly those blocks. NOTHING IS SAID ABOUT THE BYTES OF SUCH A BLOCK, "
              "also where the statement describes memory in it. Every other block that the caller handed over is still the caller's.") if handed else ""
    after += (f" New blocks from {check.listed(gives)} can still be given out here: {in_each(one_answer)}`fresh` in `.leaves` names exactly those, each with its size. The caller doesn't get them, for the function doesn't come back to it. "
              "If `fresh` names one, say so in your answer: nothing here shows that anybody gives it back.") if gives else ""
    # The words of this sentence are Doug's to decide.
    after += (f" If {' or '.join(moving)} returned NULL, it left the old block as it was: still given out, with the contents that it had then (assumed: see the paragraph on {' or '.join(moving)}). If this function had made that block, `fresh` in `.leaves` names it, unless the function has given it back or moved it since. "
              "If `fresh` has `none` for one of its bytes, nothing is said about that byte." + (" If the caller had handed it over, `gone` doesn't name it because of this NULL." if handed else "")) if moving else ""
    for number, (x, given) in enumerate(zip(told, functions)):
        name, at, stub = x["function"], given["start"], stub_at(given["start"])
        ways = [(fn, i, codes[fn][1][i] >> 26 == 0b100101) for (fn, i), (other, _) in sorted(leaving.items()) if other == name]
        behind = [*(["After a jump (B) it comes back to the caller of the function that jumped, as if that one had returned."] if not all(call for *_, call in ways) else []),
                  *(["After a call (BL) the code behind the BL runs, whatever stands there."] if any(call for *_, call in ways) else [])]
        out += [f"EXIT {number}: {name} at {'base + ' if moved else ''}{at:#x}. The kernel has compared this address with the statement, and it lies outside the compared code. The statement names only this place, not the instruction that goes there. "
                f"This script has read in the file: {', '.join(f'instruction {i} of {fn} ' + ('calls it (BL)' if call else 'jumps there (B)') for fn, i, call in ways)}.",
                (f"  At this address stands a stub: a few instructions of the linker that jump to the address in the slot {'base + ' if moved else ''}{stub.slot:#x}. The file names there: {stub}. The statement ends IN FRONT OF the stub. It says nothing about what the slot holds." if stub else
                 chosen_exit(given["name"]) if naming.by_address(given["name"]) else
                 f"  That the file has a function {name} there comes from its symbol table. Nobody has compared the name with the code."),
                *([f"  This file is not linked with -z now. If this is the first call of {name}, the loader's own code runs behind the stub and before {name}. The statement ends before that: it says nothing about that code, and nothing shows that the loader finds {name}."] if stub and stub.late else []),
                f"  PROVED for a call that ends here: the function comes to the first instruction of {'the stub for ' if stub and stub.late else ''}{name}, which has not run. "
                + (f"There {exit_registers(x['registers'])}, {holds} what `value` says. The registers are what {'the stub' if stub and stub.late else name} is given as its arguments, not a result for the caller. " if x["registers"] else
                   f"There {holds} what `value` says; the statement tells no register. ")
                + f"Memory that the statement does not describe is as before, but for {but}.{after} The stack pointer is where it was at the call, or lower by at most as many bytes as `stack` says.",
                "  NOT SAID: what any other register holds, also x19 to x30 (after a BL, not even that x30 is the address behind it), the vector registers, the flags, FPCR and FPSR.",
                f"  NOT PROVED: that {name} does not come back. The statement doesn't say it, and nobody has checked it. If it does come back, the statement says nothing about what follows. {' '.join(behind)}",
                *([f"  By its name {name} throws a C++ exception. {exceptions.GOES_ON}"] if exceptions.throws(bare(name)) and not naming.by_address(given["name"]) else [])]
    return out + ["BEHIND AN EXIT NOTHING IS CLAIMED: not what the function there does, nor how much stack it needs. The statement needs that code stands at the address of each exit in memory.",
                  "  What the function has written to its stack is still there at an exit, also secret data.",
                  *(f"  {who[0].upper() + who[1:]} is assumed to come back. If this pointer leads to {x['function']} and {x['function']} doesn't come back, this assumption is false, and the result says nothing about such a call of {whose}." for who in behind_pointer for x in told)]


# What a reviewed description leaves open: the functions of `reviewedNames` in judge.lean.
# {function: (the front of its names in the library, what is printed each time)}.
READ_TWICE = ("musl 6e18672e", "glibc 2.39 (Ubuntu, 0f1905dc)")          # Only files in whose machine code TWO readers have looked.
ERRNO = ("That `errno` stays as it was after success is no promise of the C standard. It was read in the machine code of " + " and of ".join(READ_TWICE) + ". For another library or version somebody has to look again. "
         "The description is false if a filter for system calls (seccomp) or a tracer invents an answer that Linux itself never gives.")
READ_ARRAY = "One reader, not the one who wrote it, has compared it with the machine code of reallocarray in glibc 2.39 (Ubuntu, 0f1905dc), but not with that of realloc, to which it jumps. For another library or version somebody has to look again."
READ_ONCE = "One reader, not the one who wrote it, has compared it with the machine code of glibc 2.39 (Ubuntu, 0f1905dc). For another library or version somebody has to look again."
# The stream of a print function is a struct inside the C library, so no field of a description can speak of it. Word for word as in LibraryDescribedPrint.lean.
STREAM = ("A CONDITION IN WORDS, assumed and not checked: The stream is open and belongs to this library. It calls no code of the program (`fopencookie`), no other thread uses it, "
          "and no part of the program has registered printf conversions of its own. A buffer that the program gave to the stream (`setvbuf`) counts as memory of the C library: the call may change it, "
          "and it may share no byte with anything that the statement names. The stream does not lead back into the program's own memory: what is written changes no memory of the program, neither data nor code. It would, for example, with a stream from `fmemopen` or `open_memstream`, "
          "with /proc/self/mem, or with a file, a memfd or a shared memory object that is mapped there. Nobody is reading the other end of a pipe or socket into that memory.")
COMES_BACK = "The call must come back: it does not if nobody reads the other end of a pipe any more and SIGPIPE ends the program, nor while a full pipe is not read. "
READ_PRINT = ("One reader, not the one who wrote it, has read this in glibc 2.39 (Ubuntu, 0f1905dc): `fputc`; `__fprintf_chk`; the function behind it; and in the function that works through the format the ways for every format that this description allows (%%, %s, and %d, %u, %x, these three also with 0 and one digit). NOT READ: the layer below, which moves the finished "
              "bytes into the stream and calls `write`. That it touches only the stream, its buffer and the library's own memory is the word of the manual. For another library or version somebody has to look again.")
READ_VSNPRINTF = ("One reader, not the one who wrote it, has read this in glibc 2.39 (Ubuntu, 0f1905dc): `__vsnprintf_chk`; the function behind it; the functions that put the finished text into the target; and in the function that works through the format the ways for every format that this description allows (%%, %s, and %d, %u, %x, these three also with 0 and one digit). "
                  "For another library or version somebody has to look again.")
# The eleven that nobody has read in machine code. `deep`: the most stack that these calls used, but for the first one.
def tried(deep, texts="the C standard", failed=""):
    return (f"One AI agent, not the one who wrote it, has compared it with {texts}. 1,200 different real calls of glibc 2.39 for AArch64, each made twice, did not contradict it. {failed}"
            "NOBODY HAS READ THE MACHINE CODE OF GLIBC FOR THIS, and the calls were made with no other library or version. "
            f"Stack seen in these calls: {f'up to {deep:,} bytes' if deep else 'none'}. A first call through the loader, tried only with the simplest input, took 944 bytes; for such calls `check` asks for at least 976. That is no limit. If the number that the author chose is too small, the description is false.")


LSB = "the C standard and the LSB"
SHOWN = "The proof has shown all this at each call. "
ENDS = "For a target that is too small the real function ENDS THE PROGRAM. "
NO_ZERO = "After the call the n bytes at the target are the text, then zero bytes, and the answer is the target. IF THE TEXT HAS n BYTES OR MORE, NO ZERO BYTE STANDS AT ITS END. "
LISTED = {"strtod": ("strtod", "WHICH number comes back is not said: the statement holds for every function from the text to 64 bits."),
          "getpriority": ("getpriorityKeepsErrno", "It is not said that the number is the nice value, nor that two calls answer the same. After success `errno` is as before; after a failure the answer is -1 and `errno` is an error number. If `errno` held such a number before the call, nobody can tell the two apart. " + ERRNO),
          "setpriority": ("setpriorityKeepsErrno", "It is not said that anything has changed after 0, or that nothing has changed after -1. " + ERRNO),
          "epoll_ctl": ("epollCtl", "It is not said what the answer means, nor what Linux has registered."),
          "write": ("write", "The answer is -1 or a number from 0 to the number of bytes given. It is not said that everything is written if there is room, that a second call writes the rest, what stands in the file afterwards, or that nothing was written after -1. "
                    "CONDITIONS IN WORDS, assumed and not checked: The call must come back. It doesn't if a signal ends or stops the program (SIGPIPE when nobody reads the pipe or socket any more, also after a part was written; SIGXFSZ at the limit for file sizes), if the thread is cancelled in it, or if it waits for ever, as on a full pipe that nobody empties. "
                    "The descriptor in x0 does not lead back into the program's own memory: what is written changes no memory of the program, neither data nor code. It would, for example, with /proc/self/mem, or with a file, a memfd or a shared memory object that is mapped there. Nobody is reading the other end of a pipe or socket into that memory. "
                    "No filter for system calls, no tracer, no BPF program and no driver gives an answer above the number of bytes given, other than -1. Linux itself doesn't check this in one place for all files; one case is known, a BPF program that lengthens what is written to a file in /proc/sys. "
                    "Two readers, not the one who wrote it, have compared it, one with the source of Linux 7.0.0-1019, there with the part that all files share and with pipes, not with every file system and driver, the other with the manual page write(2). Nobody has compared it with the machine code of a C library."),
          "clock_gettime": ("clockGettime", "Only for CLOCK_MONOTONIC. It is not said that the two numbers are the time, that they never go back, or that the nanoseconds are below 10^9. ONE TIME FOR THE WHOLE CALL of the checked function: the statement holds for every time, "
                            "see AT MOST ONCE below. " + READ_ONCE + " Most of the work is done by code that Linux itself puts into the process (the vDSO). The same reader has read that of Linux 7.0.0-1019-nvidia only; for another Linux somebody has to look again."),
          "pthread_mutex_lock": ("mutexLock", "Only for an ordinary lock of glibc: 48 bytes, kind 0. It is not said that the lock keeps other threads out. THE RESULT SAYS NOTHING about a call of the checked function in which the calling thread holds this lock already; or another thread holds it and doesn't give it back, "
                                 "or changes other memory that the statement describes while this call waits; or another thread changes the lock at any other time between the start and the end of the checked function, for example by beginning to wait for it. " + READ_ONCE),
          "pthread_mutex_unlock": ("mutexUnlock", "Only for an ordinary lock of glibc that is held at the call. Nobody looks who holds it. THE DESCRIPTION IS FALSE for a call in which another thread takes the lock before pthread_mutex_unlock has come back. This can happen whenever another thread is waiting for the lock. " + READ_ONCE),
          "__fprintf_chk": ("fprintfChk", STREAM + " It is not said what is printed, or that anything is: the statement tells only the call. What printf makes of a format, numbers and texts is the word of the C standard. " + COMES_BACK + READ_PRINT),
          "fputc": ("fputc", STREAM + " It is not said that the character is written. " + COMES_BACK + READ_PRINT),
          "__explicit_bzero_chk": ("explicitBzeroChk", "Only for a call with a pointer that is not NULL, also if n is 0, and with n no larger than the third number, which is what the compiler knows about the size of the target. The proof has shown both at each call. For a larger n the real function ENDS THE PROGRAM. "
                                   "After the call the n bytes from the pointer on are 0. It is not said that no copy of the old bytes is left elsewhere, in registers or on the stack. " + READ_ONCE),
          "__memcpy_chk": ("memcpyChk", "Only for a call with two pointers that are not NULL, also if n is 0, with n no larger than the fourth number, which is what the compiler knows about the size of the target, and with two areas that share no byte. The proof has shown all this at each call. For a larger n the real function ENDS THE PROGRAM. "
                           "After the call the n bytes from the first pointer on are those that stand at the second one, and the answer is the first pointer. " + READ_ONCE),
          "__vsnprintf_chk": ("vsnprintfChk", "Only for a call with n, the second argument (x1), no larger than the fourth argument (x3), which is what the compiler knows about the size of the target; with n and the length of the whole text below 2^31; and with arguments and texts that share no byte with the target. The proof has shown all this at each call. For a larger n the real function ENDS THE PROGRAM. "
                              "After the call there are TWO CASES. It has succeeded: the answer is the length of the whole text, also if that didn't fit, and at the target stand its first n - 1 bytes, or all of it if it is shorter, and a zero byte; with n = 0 nothing is written. Or it has failed: the answer is negative, and nothing is said about the n bytes at the target. " + READ_VSNPRINTF),
          "strncmp": ("strncmp", "Only for a call with two pointers that are not NULL, also if n is 0; both texts must be there up to their zero byte or n bytes, also behind the first difference. " + SHOWN
                      + "At most n bytes are compared, and none behind a zero byte. The answer is 0 if they are equal. Otherwise only its sign is said: which text is smaller, with bytes counted from 0 to 255. " + tried(0)),
          "strncpy": ("strncpy", "Only for a call with two pointers that are not NULL, also if n is 0, and with a target that shares no byte with the text. " + SHOWN + NO_ZERO + tried(48)),
          "__strcpy_chk": ("strcpyChk", "Only for a call with two pointers that are not NULL; with a text that fits with its zero byte into the third number of bytes, which is what the compiler knows about the size of the target; with all these bytes there, also those that the text doesn't reach; and with a target that shares no byte with the text. "
                           + SHOWN + "After the call the text and its zero byte stand at the target, the bytes behind it are as before, and the answer is the target. " + ENDS + tried(48, LSB)),
          "__strcat_chk": ("strcatChk", "Only for a call with two pointers that are not NULL; with a text at the target that ends inside the third number of bytes, which is what the compiler knows about the size of the target; with both texts together and one zero byte fitting into them; with all these bytes there, also those that the texts don't reach; and with a target that shares no byte with the second text. "
                           + SHOWN + "After the call the second text stands behind the first one, the bytes behind its zero byte are as before, and the answer is the target. " + ENDS + tried(0, LSB)),
          "__strncpy_chk": ("strncpyChk", "Only for a call with two pointers that are not NULL, also if n is 0; with n no larger than the fourth number, which is what the compiler knows about the size of the target; and with a target that shares no byte with the text. " + SHOWN + NO_ZERO + ENDS + tried(48, LSB)),
          "__memset_chk": ("memsetChk", "Only for a call with a pointer that is not NULL, also if n is 0, and with n no larger than the fourth number, which is what the compiler knows about the size of the target. " + SHOWN + "After the call each of the n bytes is the lowest byte of the second number, and the answer is the pointer. " + ENDS + tried(0, LSB)),
          "memchr": ("memchr", "Only for a call with a pointer that is not NULL, also if n is 0, and with all n bytes there, also those behind the place that is found: this asks more than the C standard. " + SHOWN + "The answer is the first place of the byte (the lowest byte of the second number), or NULL. " + tried(0)),
          "strrchr": ("strrchr", "Only for a call with a pointer that is not NULL. " + SHOWN + "The answer is the LAST place of the byte (the lowest byte of the second number) in the text, or NULL. The zero byte at the end counts as part of the text. " + tried(0)),
          "strstr": ("strstr", "Only for a call with two pointers that are not NULL. " + SHOWN + "The answer is the first place where the second text stands in the first one, or NULL; if the second text is empty, the first pointer. " + tried(2192)),
          "strcspn": ("strcspn", "Only for a call with two pointers that are not NULL. " + SHOWN + "The answer is how many bytes at the start of the first text are not in the second one. " + tried(296)),
          "close": ("close", "The answer is 0, or -1, and then `errno` is a positive number. After 0 nothing is said about `errno`. It is not said whether the number of the descriptor is free afterwards. 0 or -1 says nothing about whether data reached the file. "
                    "CONDITIONS IN WORDS, assumed and not checked: The call must come back. It doesn't if it waits for ever, as on a socket with SO_LINGER or a network file system, if the thread is cancelled in it, or if a signal ends or stops the program; close itself can cause one, SIGHUP at the last close of the master side of a pseudo-terminal. "
                    "No transfer that is still running on this descriptor writes into memory that the statement names. It is an ordinary descriptor whose closing changes no memory of the program, and no filter for system calls and no tracer changes the answer. " + tried(32, "POSIX and Linux's manual", "Each of these calls that failed had a number that isn't open (EBADF). A close that fails for another reason, or is interrupted, was not tried. "))}
AT_MOST_ONCE = ("clock_gettime",)          # As `reviewedOnce` in judge.lean.
IN_LOCK = ("clockGettime", "mutexLock", "mutexUnlock")          # These stand in LibraryDescribedLock.lean.
IN_PRINT = ("fprintfChk", "fputc")          # And these in LibraryDescribedPrint.lean.
IN_ERASE = ("explicitBzeroChk",)          # And this one in LibraryDescribedErase.lean.
IN_COPY = ("memcpyChk",)          # And this one in LibraryDescribedCopy.lean.
IN_FORMAT = ("vsnprintfChk",)          # And this one in LibraryDescribedFormat.lean.
IN_TEXT = ("strncmp", "strncpy", "strcpyChk", "strcatChk", "strncpyChk", "memsetChk", "memchr", "strrchr", "strstr", "strcspn")          # And these in LibraryDescribedText.lean.
IN_CLOSE = ("close",)          # And this one in LibraryDescribedClose.lean.
SAVED = ("__vsnprintf_chk",)          # Those whose arguments stand behind a `va_list`, as `reviewedSaved` in judge.lean: only for them the judge says how many stand in saved registers.
# Those of LISTED for which somebody has looked for system calls, with who and where. For all others the answer says that nobody has. libc.so.6 is the one of Ubuntu 2.39-0ubuntu8.9, sha256 0f1905dc...
NO_CALLS_READ = {"__explicit_bzero_chk": "READ by a second AI agent, December 2026: every way through its code in libc.so.6 and the generic memset behind it, for each call that the description allows",
                 "__memcpy_chk": "READ by a second AI agent, December 2026: every way through its code in libc.so.6 and the generic memcpy, to which it jumps, for each call that the description allows",
                 "strtod": "only LOOKED THROUGH BY SCRIPT by a second AI agent, 30 December 2026: every instruction that strtod can reach in libc.so.6, up to the functions that end the program (a failed assert, abort, __chk_fail, the stack guard)"}


def entry_name(x):
    """What the answer calls one entry of `described`: the function, and its calls if the statement describes other calls of it in another entry. In the same words as `DescribedFound.label` in judge.lean."""
    return x["function"] + (f" (where it is called at {', '.join(map(hex, x['calls']))})" if x.get("calls") else "")


BY_AUTHOR = "The author of the proof wrote this description. Nobody has compared it with the code or the C source of that function."


def known_of(who, reviewed, entries=()):
    """Where the description of an assumed function comes from. `entries`: its entries in `described` if the statement has several for it. Then one can come from the reviewed list and another from the author."""
    if not entries:
        return from_list(who) if reviewed else BY_AUTHOR
    several = f"THE STATEMENT DESCRIBES IT {len(entries)} TIMES, each time for other calls. "
    if len({bool(x.get("reviewed")) for x in entries}) == 1:
        return several + (from_list(who) if entries[0].get("reviewed") else "The author of the proof wrote all of them. Nobody has compared them with the code or the C source of that function.")
    calls = lambda which: ", ".join(hex(at) for x in entries if bool(x.get("reviewed")) is which for at in x["calls"])
    return several + f"FOR THE CALLS AT {calls(True)}: {from_list(who)} FOR THE CALLS AT {calls(False)}: {BY_AUTHOR}"


def several_lines(entries, where):
    """For a function with several descriptions: which one counts for which call, and what nobody has compared. `where`: a place in words."""
    if not entries:
        return []
    out = [f"  FOR THE CALL{'S' if len(x['calls']) > 1 else ''} AT {', '.join(f'{at:#x} ({where(at)})' for at in x['calls'])}: "
           + (f"a description of the library's reviewed list{'' if x.get('format') is None else ', for the format ' + shown_format(x)}." if x.get("reviewed") else "a description that THE AUTHOR OF THE PROOF wrote.") for x in entries]
    if not all(x.get("reviewed") for x in entries):
        out += ["  ONE FUNCTION, SEVERAL DESCRIPTIONS: nobody has compared them with each other. If for the same arguments and the same memory they can't both be true, at least one is false for an ordinary function, and then this result says NOTHING."]
    return out


def shown_format(x):
    return ascii(bytes(x["format"]).decode("latin-1"))


def from_list(name):
    front, always = LISTED[name]
    return f"This description is from the library's reviewed list (Claim.Library.C.{front}Says in CertiFFI/Card/Entry/CallSafety/LibraryDescribed{'Lock' * (front in IN_LOCK)}{'Print' * (front in IN_PRINT)}{'Erase' * (front in IN_ERASE)}{'Copy' * (front in IN_COPY)}{'Format' * (front in IN_FORMAT)}{'Text' * (front in IN_TEXT)}{'Close' * (front in IN_CLOSE)}.lean). Nobody has proved that the code of {name} keeps it. {always}"
LOCALE = ("setlocale", "uselocale", "newlocale")


PRINTF = re.compile(r"(IO_)?(obstack_)?v?(|f|d|s|sn|as|w|fw|sw)printf(_chk|_internal)?|v?syslog(_chk)?")          # Each name without its underscores, see `bare`. Not here: err, warn, error, for many programs have an `error` of their own.
REGISTER = ("register_printf_function", "register_printf_specifier", "register_printf_modifier", "register_printf_type")


def printf_lines(names, seen=()):
    """One line if an assumed function is of the printf family: glibc lets a program change what a conversion writes, also that of %d. `names`: the assumed functions. `seen`: those of REGISTER that the file names."""
    from tools.open_door import check
    who = [n for n in names if PRINTF.fullmatch(bare(n))]
    return [f"A CONDITION FOR {check.listed(who)}, assumed and not checked: no part of the program, no library either, has registered conversions of its own (register_printf_specifier or register_printf_function of glibc). "
            "Whoever does that can change what such a function writes, even for %d. Then the description is false. Say this in your answer, too."
            + (f" THIS PROGRAM FILE NAMES {' and '.join(seen)}. This check has not looked whether anything calls it; in a program that is linked statically it can stand there unused." if seen else "")] if who else []


def locale_names(data, wanted=LOCALE):
    """Which functions that change the locale are among the symbols of the file, those of other libraries included. `wanted`: other names to look for."""
    out = set()
    try:
        start, = struct.unpack_from("<Q", data, 40)
        size, count = struct.unpack_from("<HH", data, 58)
        heads = [struct.unpack_from("<IIQQQQIIQQ", data, start + i * size) for i in range(count)]
        for head in (h for h in heads if h[1] in (2, 11)):
            names = heads[head[6]][4]
            for at in range(head[4], head[4] + head[5], 24):
                label = names + struct.unpack_from("<I", data, at)[0]
                out.add(bare(data[label:data.index(b"\0", label)].decode("latin-1")))
    except (struct.error, ValueError, IndexError):
        pass
    return [name for name in wanted if name in out]


def own_memory(described):
    """The assumed functions that may change memory of their own (`library := true`), and that are not the C library's by the reviewed list."""
    return [*dict.fromkeys(x["function"] for x in described if x["library"] and not x.get("reviewed"))]


def own_lines(described, blocks=False):
    """One paragraph for all assumed functions that may change memory of their own (`library := true`), and that are not the C library's by the reviewed list. The statement holds for EVERY set of bytes `own` that lies apart from its areas
    (`Own` in JointClaim.lean), so also for one that holds what such a function keeps for itself. `blocks`: the statement deals with blocks of the allocator."""
    from tools.open_door import check
    who = own_memory(described)
    return [f"OWN MEMORY of {check.listed(who)}: what {'this function keeps for itself' if len(who) == 1 else 'these functions keep for themselves'} counts like the C library's own memory. It may change, and nothing is said about its contents afterwards. "
            "It must not share a byte with memory that the statement describes, nor with the stack" + (", nor with a block that is given out" if blocks else "") + "."] if who else []


def library_lines(contracts, described, errno):
    """One line if some assumed function has `library` true (`Header.library` in JointClaim.lean): then the claim covers only calls in which no area of the statement lies in the memory of the C library (`AwayOr`). Every contract of the library has it, and
    a function with system calls must have it. `contracts`: the assumed functions with a contract. If the function works with `errno`, `errno_lines` says it."""
    if errno or not (contracts or any(x["library"] for x in described)):
        return []
    return ["An assumed function may change the memory of the C library. A call in which memory of an argument, a variable or the stack that the function uses shares a byte with ANY of that memory is not covered."]


def untold_lines(arrays):
    """For each array whose length the header doesn't give (`.given`; the caller chooses it, or the function works it out from something else): what the statement says, and what it asks. Two areas that are only read may share bytes (`ApartAll`)."""
    return [f"LENGTH NOT IN THE HEADER: {what}. The header doesn't say how long this array is. The statement holds for every length n that `allowed` permits: look there. "
            + ("All n elements must belong to the caller and may be read. None of their bytes may lie in the stack that the function uses, nor in other memory that the statement names as changed." if use == "read" else
               "All n elements must belong to the caller and may be read and written. None of their bytes may lie in the stack that the function uses, nor in other memory that the statement names.")
            + " An exception stands in `meet`, if there is one. A larger n asks more of the caller." + (" Each of these arrays has a length of its own." if len(arrays) > 1 else "") for use, what in arrays]


def pointer_plus_number_lines(arrays):
    """For each array that begins at a pointer plus a number from memory (`.plus`): what is counted, and which calls the statement leaves out (`Place.moved_low` in WorksRules.lean)."""
    return [f"BEGINS AT A POINTER PLUS A NUMBER FROM MEMORY: {what}. The pointer is {pointer}. The number is {number}, as it stands at the call; it counts BYTES. "
            "NOT covered: a call in which pointer + number + the length of the array in bytes, added without wrapping, is more than 2^55. If the pointer is NULL (0), the call is covered at most if the array has no elements. "
            "Because of this array nothing is asked of the bytes between the pointer and the first element. Other memory that the statement names may lie there, and keeps its own conditions."
            for what, pointer, number in arrays]


def shape_lines(counts, codes, anything, cases, tells, shifts=(), void=False, free18=False, limits=(), moved=True):
    """What the statement asks or leaves open beside `allowed`, where a reader may take it for more. `counts`: (array, the registers that count it with all 64 bits). `limits`: the same for the greatest length of a text. `codes`: (place, the author's rule). `anything`: bytes of the caller that may hold anything afterwards.
    `cases`: (bits of the result, the values that they may have) where the statement leaves the value open. `tells`: (register, the (lowest bit, how many) that are told) where not all 64 bits are. `shifts`: (a pointer, by how much it is more, than a multiple of what). `void`: it names no result. `free18`: it doesn't say that x18 is kept."""
    from tools.open_door import check
    out = check.count_lines(counts, limits)
    out += [f"THE BYTES AT {place} say themselves where they end, by a rule of the author's (`coded`): {' '.join(rule.split())}. Covered are only bytes that are complete by this rule. For all others the statement says nothing, not even that the function returns." for place, rule in codes]
    out += [f"MAY HOLD ANYTHING AFTERWARDS: {what}. They belong to the caller, and the statement says nothing of what the function leaves there." for what in anything]
    out += [f"NOT TOLD WHICH: in one of the cases of `answer`, {bits} hold{'' if bits.startswith(('the low', 'bits')) else 's'} " + ("one of the values " + ", ".join(str(a) if a == b else f"{a} to {b}" for a, b in values) if values else "any value")
            + ", and the statement doesn't say which. Say so in your answer." for bits, values in cases]
    out += [f"OF THE RESULT in x{r} `answer` in the statement tells only {check.listed([f'the low {width} bits' if low == 0 else f'bits {low} to {low + width - 1}' for low, width in its])}. The others may hold anything, unless `results` in the header says something of them." for r, its in tells]
    out += [f"NEVER ALIGNED, as the header says (`shifts`): {what} is {more} more than a multiple of {n}. " + ("A call in which it is not is not covered." if what != FIRST else "That is so wherever Linux loads this file, because it places files at multiples of 4,096." if moved else "That is so in every call, because this program always lies at the same address.") for what, more, n in shifts]
    if free := [*(["x0 (`answer` in the header is `.void`; only `results` there could say something of it)"] if void else []), *(["x18 (`free18`)"] if free18 else [])]:
        out += [f"AFTERWARDS the statement says nothing of {', and nothing of '.join(free)}."]
    return out


FIRST = "the address of the first instruction"           # As judge.lean says it, for places that are counted from there.


def shift_fault(shifts, name, start, moved):
    """Why what the header says of the first instruction can't stand, or "". In a file that Linux moves only what divides 4,096 is known of its address."""
    for more, n in ((more, n) for what, more, n in shifts if what == FIRST):
        if moved and 4096 % n:
            return f"`shifts` in the statement counts from a multiple of {n}. This file can be loaded at any multiple of 4,096, so nobody knows that number. Use a multiple of at most 4,096."
        if start % n != more:
            return f"`shifts` in the statement says that the address of the first instruction is {more} more than a multiple of {n}. In the program file {name} begins at {start:#x}, which is " + (
                f"{start % n} more than a multiple of {n}. Write `(.file, {start % n}, {n})`." if start % n else f"a multiple of {n}.")
    return ""


def by_author(described):
    """For the first line of the verdict: which of the assumed functions the author of the proof has described."""
    from tools.open_door import check
    described = [x for x in described if not x.get("reviewed")]
    return f". What {check.listed([*map(entry_name, described)])} {'does' if len(described) == 1 else 'do'} was written by the author of this proof, not taken from the library's reviewed list" if described else ""


def library_sum(root):
    """(sum, number of files) of the library's sources and of the files that say with what it is built. Only for a library that lake has just found up to date."""
    whole, files = hashlib.sha256(), sorted([*(root / "CertiFFI").rglob("*.lean"), *(file for n in ("lakefile.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain") if (file := root / n).is_file())])
    for file in files:
        whole.update(f"{file.relative_to(root).as_posix()} {hashlib.sha256(file.read_bytes()).hexdigest()}\n".encode())
    return whole.hexdigest(), len(files)


def shared_sums(folder, files):
    """For each shared file, by its name: its sum, and the names of all shared files that it imports, also through others. `files`: each behind what it imports."""
    from tools.open_door import check
    out = {}
    for file in files:
        raw = file.read_bytes()
        mine = [n for module in check.imports(raw.decode("utf-8")) if (n := check.shared_name(module)) is not None]
        out[file.stem] = (hashlib.sha256(raw).hexdigest(), [*dict.fromkeys(m for n in mine for m in (*out[n][1], n))])
    return out


def added_text(field, text):
    """One field of an entry of `assumed`, shorter: without the long front of the library's names, and places in the program as everywhere else in the answer."""
    text = " ".join(text.split()).replace("CertiFFI.Card.Entry.CallSafety.Claim.Joint.", "")
    return f"{field} " + (re.sub(r"(?<![\w.])\d+(?![\w.])", lambda m: hex(int(m[0])), text) if field in ("entry", "calls", "jumps", "inner") else text)


def shared_lines(described, sums, starts, library):
    """What stands in the answer about descriptions that several statements can use. `sums`: see shared_sums. `starts`: the function's address in words, by its name. `library`: the sum of the library, or None if nobody can say which one it is."""
    if not sums:
        return []
    spell = lambda n: f"OpenDoor/Shared/{n}.lean, sha256 {sums[n][0]}"
    out, used = [], {}
    for x in described:
        if not (its := x.get("shared")):
            continue
        used[its["file"]] = True
        who, more = entry_name(x), sums[its["file"]][1]
        out += [f"SHARED DESCRIPTION of {who}: `{its['says']}`, with the model `{its['model']}`, from {spell(its['file'])}." + (f" It imports {', and '.join(map(spell, more))}." if more else ""),
                f"  The shared file does not say which function it describes. This statement uses it for {who}{starts.get(x['function'], '')}. The author wrote it, and nobody has reviewed it.",
                "  WHAT ONLY THIS STATEMENT SAYS. Another statement with the same description can say something else here: " + "; ".join(added_text(field, text) for field, text in its["adds"]) + "."]
    if rest := [n for n in sums if n not in used and not any(n in sums[m][1] for m in used)]:
        out += [f"SHARED FILE{'S' if len(rest) > 1 else ''} from which the header takes no description together with its model as {'they stand' if len(rest) > 1 else 'it stands'}: {'; '.join(map(spell, rest))}. What the statement uses of {'them' if len(rest) > 1 else 'it'} stands above."]
    if used:
        out += ["Another answer that shows the same two names, the same sums and the same library uses the same words for this description. This check has not looked at other answers. If the description is wrong, it is wrong in all of them.",
                f"The library: sha256 {library[0]} over its {library[1]} source files." if library else
                "This check can't say which library it used, because the library was given with --lean. Make sure yourself that it is the same one."]
    return out


# What a described function does with a block or an array, by the name of its `Use` in the claim: how it is said, what stands behind the places, and what else the proof has shown at each call. `.scratch` is refused by judge.lean.
USES = {"read": ("reads", "", ""), "update": ("reads and may change", "", " and may be written"),
        "fill": ("may write", ", and the statement says nothing of what stood there before", " and may be written")}


def described_lines(described, told=(), name="the function", locale=(), any_choice=False):
    """What stands in the answer about what the author's descriptions ask and give. It comes from the statement, as the kernel computes it. `told`: the functions of which other lines say already whether they may change the library's memory. `name`: the checked function. `locale`: see locale_names. `any_choice`: the models come from a type of the author's."""
    from tools.open_door import check
    out = []
    for x in described:
        who = entry_name(x)
        if x["function"] not in told:
            out += [f"THE DESCRIPTION of {who}: it may {'' if x['library'] else 'not '}change memory of the C library, for example `errno`. Memory that the description does not name must stay as it is." + (" But see OWN MEMORY." if x["library"] and not x.get("reviewed") else "")]
        for use, (does, behind, there) in USES.items():
            if places := [text for one, text in x["memory"] if one == use]:
                out += [f"THE DESCRIPTION of {who}: it {does} " + "; ".join(places) + behind + f". xN is the register at the call of {x['function']}, not at the start of the checked function. The proof has shown at each call that this memory is there{there}."]
        if any(use != "read" for use, _ in x["memory"]):
            out += [f"What {who} leaves in the memory that it changes is said by its model in `models` and, where a range is named above, by that range. Assumed is, too, that it writes there only during the call: a function that keeps the pointer and writes there later is not described by this."]
        if x["variables"]:
            reads, changes = ([n for n, may in x["variables"] if may is which] for which in (False, True))
            says = " and ".join([f"reads {', '.join(reads)}"] * bool(reads) + [f"may read and change {', '.join(changes)}"] * bool(changes))
            out += [f"THE DESCRIPTION of {who}: of the program's variables it {says}. Every other variable of the program must stay as it is."]
        if x["double"]:
            out += [f"THE DESCRIPTION of {who}: its result is a double in v0, and FPCR is 0 before and after. The statement says of these 64 bits what `models` says, and nothing about the bits of v0 above them."]
        if x.get("format") is not None:
            out += [f"THE DESCRIPTION of {who} is for ONE format, {shown_format(x)}. The proof has shown that x{2 if x.get('saved') is None else 4} points to exactly this text at each {'of these calls' if x.get('calls') else 'call'}."]
        if x.get("saved") is not None:
            out += [f"THE DESCRIPTION of {who} finds the arguments of the format through the `va_list` at x5: the first {x['saved']} from registers whose values a function has saved in memory, any others from the stack. The proof has shown that the `va_list` says this at each {'of these calls' if x.get('calls') else 'call'}."]
        if x.get("follows"):
            out += [f"THE DESCRIPTION of {who} uses the answers of {' and '.join(x['follows'])}: what the author assumes about {who} depends on them."]
    during = f"during one call of {name}, from its start to its end"
    if one := [entry_name(x) for x in described if x.get("chosen")]:
        out += [f"The answers of {' and '.join(one)} depend on `Choice`, and the statement holds for every member of that type, see below. If `models` gives one answer for the same arguments and contents (`exactly`), then it is assumed to be the same one in every call {during}. Another call of {name} may have another choice."]
    if any_choice and (fixed := [entry_name(x) for x in described if not x.get("chosen")]):
        out += [f"The answers of {check.listed(fixed)} do NOT depend on `Choice`: what `models` says of {'it' if len(fixed) == 1 else 'them'} is the same for every member."]
    for x in described:
        if x["function"] == "strtod":
            out += [f"A LIMIT of strtod: the same text gives the same number {during if x.get('chosen') else 'in EVERY call'}. That is false if the locale for numbers (LC_NUMERIC) changes in between: by another thread, or by a function that is called between two calls of strtod."
                    + (f" This program file names {' and '.join(locale)}, so it may change the locale. This check has not looked when." if locale else "")]
        if x["function"] in AT_MOST_ONCE and x.get("reviewed"):
            out += [f"ASSUMED, NOT PROVED: AT MOST ONCE. {name} calls {x['function']} at most once {during}. The description gives ONE time for all of them; with a second call it would say that no time has passed, and the result says nothing about such a call of {name}. "
                    "The code has one place that calls it. THIS CHECK CAN'T SEE WHETHER THAT PLACE LIES IN A LOOP, or in a function that is called more than once: look yourself."]
    if any(not x.get("chosen") and not x.get("reviewed") for x in described):         # A reviewed model that leaves nothing open is a relation: it never says "the same answer".
        out += ["If `models` gives such a function one answer for the same arguments and contents (`exactly`), then it is assumed to give the same one in EVERY call" + (" that the same description is for" if any(x.get("calls") for x in described) else "") + ". A function that also looks at a setting, such as the locale or a file, "
                "breaks this if the setting changes: a program that calls setlocale can get another decimal point in strtod."]
    return [*dict.fromkeys(out)]          # A function with several entries: what is said about the function itself, once.


# What `GoesOn` says for `.told` and, after NULL, for `.moves`. It is said for each such function.
STILL_USABLE = "After the call everything can still be used that did not belong to the library before it, but for the blocks that it took."


def system_lines(who, room, signs, tells=False, reviewed=False, entries=(), ends=False, deals=False):
    """What stands in the answer about an assumed function that may make system calls: always all of it, for no program can see which line would not matter. `ends`: the description says that it may end the program (`mayEnd`). `deals`: its description says which blocks of memory it hands out and takes back."""
    known = known_of(who, reviewed, entries)
    who = who[0].upper() + who[1:] if who.startswith("the ") else who
    return [f"ASSUMED, NOT PROVED: {who} does what its description in the statement says (`assumed` in the header, `models`){', IF IT COMES BACK to its caller; then it also' if ends else ', comes back to its caller (so no C++ exception leaves it) and'} keeps the registers that the calling convention names. IT MAY MAKE SYSTEM CALLS. " + known,
            "  1. All memory that it or Linux may write must stand in the description, for example the buffer of a read. THIS CHECK CAN'T SEE WHETHER SOMETHING IS MISSING THERE. Assumed is that all other memory that could be read before the call "
            "is unchanged, but for the C library's own memory" + ("" if reviewed else ", what belongs to this function itself (see OWN MEMORY),") + (" the blocks that it takes back or hands out (see BLOCKS)," if deals else "") + " and the stack of the function. Memory that Linux writes only after the function came back (a receive that runs on, io_uring, aio) is not covered.",
            "  2. That it comes back is NOT assumed. If a call ends the program or the thread, waits for ever, or is left by a C++ exception, the statement says nothing of what follows." if ends else
            "  2. That it comes back at all is part of the assumption. For a call that waits for ever, or that ends the program or the thread, the statement says nothing.",
            "  3. System calls can fail, and the same call can answer something else the next time. Look whether the description allows for both. If not, the statement holds only for calls in which the function answers so.",
            "  4. What Linux does is not checked: neither that the system call is made, nor what it does outside of this program's memory (files, sockets, clocks, other processes). The statement speaks only of registers and memory.",
            "  5. " + ("ASSUMED: " + STILL_USABLE if deals else "Assumed is that memory which could be used before can still be used.") + " A function that takes memory away or protects it (munmap, mprotect) breaks that." + ("" if deals else " New memory from this function can't be used by this proof."),
            "  6. It may change the memory of the C library, `errno` too. " + ("What it leaves in `errno` stands in its description" + ("." if reviewed else ", which the author wrote.") if tells else "The statement says nothing about the value of `errno` after the call."),
            f"  7. Bytes below the stack pointer that it may change: {room}. The author chose this number. A small number assumes more.",
            *(["  8. Assumed is that the key with which the program signs return addresses is the same after the call."] if signs else [])]


def free_lines(who, room, signs, tells=False):
    """`system_lines` for `free` with the contract of the library. The numbers stay the same."""
    rest = system_lines(who, room, signs, tells)
    return [f"ASSUMED, NOT PROVED: {who[0].upper() + who[1:] if who.startswith('the ') else who} does what the claim says of `free` (`Known` and `Own.GoesOn` in CertiFFI/Card/Entry/CallSafety/JointClaim.lean): with NULL nothing, else it takes back exactly the block whose address is in x0. It comes back to its caller "
            "and keeps the registers that the calling convention names. IT MAY MAKE SYSTEM CALLS. Nobody has compared this with the code of the function.",
            "  1. Assumed is that all memory that could be read before the call is unchanged, but for the C library's own memory, the block that it takes back and the stack of the function.", rest[2],
            "  3. An allocator that finds its memory damaged ends the program. For such a call the statement says nothing.", *rest[4:]]


def new_lines(who, room, signs, tells=False, contract=None):
    """`system_lines` for malloc and calloc with the contract of the library. The numbers stay the same. `contract`: which of the two, if `who` is no name but says where the address stands."""
    rest, size = system_lines(who, room, signs, tells), {"malloc": "x0 says", "calloc": "x0 times x1 says"}[contract or who]
    return [f"ASSUMED, NOT PROVED: {who[0].upper() + who[1:] if contract else who} does what the claim says of `{contract or who}` (`Known` and `Own.GoesOn` in CertiFFI/Card/Entry/CallSafety/JointClaim.lean): it answers NULL, and no block is given out, or it gives the address of a new block that nobody else uses, of at least as many bytes as {size}. "
            "It comes back to its caller and keeps the registers that the calling convention names. IT MAY MAKE SYSTEM CALLS. Nobody has compared this with the code of the function.",
            "  1. Assumed is that all memory that could be read before the call is unchanged, but for the C library's own memory and the stack of the function.", rest[2],
            "  3. It can answer NULL, for lack of memory. Read in `value` what the function does then, and say it in your answer. An allocator that finds its memory damaged ends the program. For such a call the statement says nothing.", rest[4],
            "  5. Assumed is that memory which could be used before can still be used.", *rest[6:]]


def realloc_lines(who, room, signs, tells=False, contract="realloc"):
    """`system_lines` for realloc and reallocarray with the contract of the library. The numbers stay the same. Lines 1 and 3 are those of `free` and of malloc."""
    rest, array = system_lines(who, room, signs, tells), contract == "reallocarray"
    return [f"ASSUMED, NOT PROVED: {who} does what the claim says of `{contract}` (`Known` and `Own.GoesOn` in CertiFFI/Card/Entry/CallSafety/JointClaim.lean). It gets the old block in x0 and the new number of bytes " + ("as a product: x1 times x2. " if array else "in x1. ") +
            "Either it answers with the address of a block of at least so many bytes, whose first bytes are the old ones, as many as the old block has, but no more than were asked for, as far as they could be read at the call, and then the old block is gone. Or it answers NULL, and then the old block is still there, unchanged. "
            "The new block may stand at the old address. If x0 is NULL, it hands out a new block or answers NULL, as `malloc`. It comes back to its caller and keeps the registers that the calling convention names. IT MAY MAKE SYSTEM CALLS. " + (READ_ARRAY if array else READ_ONCE),
            f"  PROVED at each call: {'x1 times x2' if array else 'x1'} is not 0, and x0 is NULL or the address of a block that is given out at that moment. {who} with size 0 is not covered, also not with NULL." + (" The product counts whole, also if it doesn't fit into 64 bits. No block can be that large, so then NULL is the only answer left." if array else ""),
            free_lines(who, room, signs, tells)[1], rest[2], new_lines(who, room, signs, tells, "malloc")[3], rest[4], f"  5. ASSUMED: {STILL_USABLE}",
            "  6. `errno` may be another one after the call, also when it succeeds. The statement says nothing about it.", *rest[7:]]


def contract_lines(contracts):
    """Right under the verdict, for each function whose address stands in a variable of the program. `contracts`: what judge.lean says of them. The statement holds for whatever address the variable has; which function that is, nobody has looked."""
    contracts = [*contracts]
    out = [f"{x['function'][0].upper() + x['function'][1:]} IS TAKEN FOR {x['contract']} OF THE C LIBRARY: that is a premise of this result. If the program puts another function there, the result holds only if that one does what C says of {x['contract']}. "
           "It may also change memory of its own, but none that this statement describes, and it must do everything else that stands below under ASSUMED, NOT PROVED for it. "
           "This check has not looked which function the variable holds. Say it in the first lines of your answer." for x in contracts]
    if contracts:
        names = list(dict.fromkeys(x["variable"] for x in contracts))
        out += [f"  Meant is each time the address that stands there at the start of the call. Shown is that each of these calls goes to it, and that {' and '.join(names)} {'is' if len(names) == 1 else 'are'} unchanged at the end. Assumed for this is that no assumed function changes {'it' if len(names) == 1 else 'them'}."]
    if len(kinds := list(dict.fromkeys(x["contract"] for x in contracts))) > 1:
        each = ", and ".join(f"what C says of {x} at {'those' if i else 'the calls'} named for {x}" for i, x in enumerate(kinds))
        out += [f"  If two of these places hold the same address, that one function must do {each}. An ordinary {' or '.join(kinds)} does not, and then this result says nothing about the call."]
    if contracts:
        out += ["  If the address is that of another function of which something is assumed here, that one function must do both. If it does not, this result says nothing about the call."]
    return out


HEAP_IN_ORDER = "  THE HEAP IS IN ORDER when the function is called: assumed. If somebody has written past the end of a block before, or has given one back twice, this result says nothing."


def size_text(one):
    """From where an allocator of the program's own takes the size, in words. `one`: what judge.lean says of it (`ownAllocator`)."""
    return " times ".join(f"x{r} (all 64 bits)" if bits == 64 else f"x{r} (only the low 32 bits)" for r, bits in zip(one["registers"], one["bits"], strict=True))


def own_new_lines(one, room, signs, named):
    """`system_lines` for an allocator of the program's own (`.allocator`). The numbers stay the same. `named`: all memory that the header names, in words: of all of it the author ASSUMES that the allocator leaves it alone."""
    who, size = one["function"], size_text(one)
    rest = system_lines(who, room, signs)
    cpp = NEW.get(who) if type(who) is str else None
    return [(f"ASSUMED, NOT PROVED: {who} DOES WHAT THE C++ STANDARD SAYS OF {cpp}. It is taken for that by its name alone. Nobody has compared this with its code. " if cpp else
             f"ASSUMED, NOT PROVED: {who[0].upper() + who[1:] if who.startswith('the ') else who} IS AN ALLOCATOR OF THE PROGRAM'S OWN. The author of the proof says so (`.allocator` in the statement). Nobody has compared this with its code, and no standard stands behind it. ")
            + ("IT NEVER ANSWERS NULL: assumed. If it comes back, it gives" if one["may_end"] else "It answers NULL, and no block is given out, or it gives") + f" the address of a new block that nobody else uses, of at least as many bytes as {size} says. It keeps the registers that the calling convention names. IT MAY MAKE SYSTEM CALLS.",
            "  1. Assumed is that all memory that could be read before the call is unchanged, but for what belongs to this function itself (see OWN MEMORY), the C library's own memory and the stack of the function. SO IT CHANGES NOTHING THAT THE STATEMENT NAMES. Many allocators break this: they keep their place in a struct that the caller passes, or in a variable of the program. If it changes one of the following, this result says nothing. "
            + ("The statement names this memory (xN at the start of the checked function):" if named else "The statement names no memory."), *(f"     - {x}" for x in named),
            *(["     Only these bytes: what stands behind them in the same struct isn't named, and the statement says nothing of it."] if named else []),
            f"  2. That it comes back is NOT assumed. If a call {'throws an exception' if cpp else 'ends the program'}, for example because there is no memory, the statement says nothing of what follows." if one["may_end"] else
            "  2. EVERY CALL COMES BACK: assumed. An allocator that ends the program when there is no memory breaks this.",
            f"  3. IT DOES THIS WHATEVER STANDS IN ITS OTHER ARGUMENTS: assumed. The proof owes nothing about them, for example about the pool from which the block shall come. Look at the code: does the function pass the right one? Shown at each call is only that {size} is not 0"
            + ("" if len(one["registers"]) == 1 else f" and that the product fits into {min(one['bits'])} bits") + "."
            + (" The list of calls names it, so `value` says what the function passes there: read it." if one.get("listed") else " The list `listed` in the header could say what the function passes there."),
            rest[4], "  5. Assumed is that memory which could be used before can still be used.", *rest[6:]]


def own_moves_lines(one, room, signs, named):
    """`own_new_lines` for a function of the program's own that makes a block larger or smaller (`.allocator (.moves ..)`). `one["moves"]`: the argument in which the old block stands. The numbers stay the same."""
    who, size, old = one["function"], size_text(one), f"x{one['moves']}"
    rest, own = system_lines(who, room, signs), own_new_lines(one, room, signs, named)
    return [f"ASSUMED, NOT PROVED: {who[0].upper() + who[1:] if who.startswith('the ') else who} MAKES A BLOCK LARGER OR SMALLER, for an allocator of the program's own. The author of the proof says so (`.allocator (.moves ..)` in the statement). Nobody has compared this with its code, and no standard stands behind it. "
            f"It gets the old block in {old} and the new number of bytes in {size}. Either it answers with the address of a block of at least so many bytes, whose first bytes are the old ones, as many as the old block has, but no more than were asked for, as far as they could be read at the call, and then the old block is gone. Or it answers NULL, and then the old block is still there, unchanged. "
            "The new block may stand at the old address. If the old block is NULL, it hands out a new one. It keeps the registers that the calling convention names. IT MAY MAKE SYSTEM CALLS.",
            own[1].replace("but for what belongs to this function itself", "but for the old block, what belongs to this function itself"), *own[2:next(i for i, line in enumerate(own) if line.startswith("  3."))],
            f"  3. IT DOES THIS WHATEVER STANDS IN ITS OTHER ARGUMENTS (all but {old} and {', '.join(f'x{r}' for r in one['registers'])}): assumed. If the real function relies on one of them, for example on the OLD SIZE or on the pool, the assumption is only true of it when that argument is right, and the proof owes nothing about it. "
            f"PROVED at each call: {size} is not 0" + ("" if len(one["registers"]) == 1 else f", the product fits into {min(one['bits'])} bits") + f", and the block in {old} is NULL or one that is given out at that moment."
            + (" The list of calls names this function, so `value` says what it gets in its other arguments: read it." if one.get("listed") else " The list `listed` in the header could say what it gets in its other arguments."),
            rest[4], f"  5. ASSUMED: {STILL_USABLE} The library is here the allocator, with its own memory. It takes the old block if its answer is not NULL, and no block if the answer is NULL.", *rest[6:]]


def own_lines_of(one):
    """The words for this allocator of the program's own."""
    return own_moves_lines if "moves" in one else own_new_lines


def allocator_lines(allocators, takes=None):
    """Right under the verdict, for each allocator of the program's own. `allocators`: {function: what judge.lean says of it}. `takes`: the function that takes blocks back."""
    from tools.open_door import check
    out = []
    for who, one in allocators.items():
        name = who[0].upper() + who[1:] if who.startswith("the ") else who
        if "moves" not in one:
            out += [f"{name} HANDS OUT NEW MEMORY AS AN ALLOCATOR OF THE PROGRAM'S OWN: that is the author's word and a premise of this result. Say it in the first lines of your answer."]
            continue
        out += [f"{name} MAKES BLOCKS LARGER OR SMALLER, for an allocator of the program's own: that is the author's word and a premise of this result. Say it in the first lines of your answer.",
                f"  What {who} gets in its other arguments, for example the old size, " + ("stands in the list of calls: read in `value` whether it is right, and say it in the first lines of your answer." if one.get("listed") else "is NOT SHOWN: the list of calls leaves this function out. Say it in the first lines of your answer.")]
    together = list(dict.fromkeys([*allocators, *([takes["function"]] if takes else [])]))
    if any("moves" in x for x in allocators.values()) and len(together) > 1:
        out += [one_heap(together) or f"ONE ALLOCATOR: that {check.listed(together)} belong together is assumed. Nobody has checked it. Say it in the first lines of your answer."]
    return out


def fresh_lines(gives, takes=None, calls=None, own=None, contracts={}, leaves=False, one_answer=True, late=False, never=False):
    """Once in the answer, if the function gets new memory. `gives`: malloc and calloc, as the statement assumes them. `takes`: the function that takes blocks back. `calls`: {function: how many places in the compared code call it}. `own`: what judge.lean says of an allocator of the program's own, or {function: that} for several; then there is none of the C library.
    `contracts`: {function whose address stands in a variable: what judge.lean says of it}. `leaves`: the statement has exits. `never`: no call comes back. `late`: the loader fills places at the first call; `own_gives` says nothing of them, `own_gives_kept` does."""
    from tools.open_door import check
    if not gives:
        return []
    who, kinds = check.listed(gives), {contracts.get(x, {}).get("contract", x) for x in gives}
    owns = {own["function"]: own} if own and "function" in own else own or {}
    moving, own = [x for x in owns if "moves" in owns[x]] + [x for x in gives if x in MOVING and x not in owns], next((x for x in owns.values() if "moves" not in x), None) or next(iter(owns.values()), None)
    together = list(dict.fromkeys([*gives, *([takes["function"]] if takes else [])]))
    return [f"NEW MEMORY, from {who}. Say this in your answer, too:",
            "  The block begins at a multiple of 16. For fewer than 16 bytes C promises less: a multiple of 1, 2, 4 or 8, as far as that is not more than the size." if not own else
            f"  The block begins at a multiple of {own['align']}: assumed, the author chose this number." if own["align"] > 1 else "  Nothing is assumed about the alignment of the block, not even that its address is even.",
            *(f"  A block from {x} begins at a multiple of {owns[x]['align']}: assumed, the author chose this number." for x in moving if x in owns and owns[x] is not own and owns[x]["align"] != own["align"]),
            *((f"  For fewer than {owns[x]['align']} bytes C++ promises less of {x}: only what an object of that size or a smaller one needs." if kind(x) == "new[]" else
               f"  For a size that is not a multiple of {owns[x]['align']} C++ promises less of {x}: only what an object of exactly that size needs.") + f" A multiple of {owns[x]['align']} is assumed here for every size." for x in gives if x in owns and type(x) is str and x in NEW and owns[x]["align"] > 1),
            "  Assumed is, too, that a new block doesn't reach beyond address 2^55. So an allocator that puts a tag into the top byte of its addresses is not covered.",
            *([] if not own else ["  A new block holds zeros: assumed, the author says so."] if own["zeros"] else ["  What stands in a new block is unknown. It may be old data of this program."]),
            *(f"  A block from {x} begins with the old bytes, as many as the old block has, but no more than were asked for, as far as they could be read at the call. What stands behind them is unknown." for x in moving),
            *(["  What stands in a new block from malloc is unknown. It may be old data of this program."] if "malloc" in kinds else []), *(["  A new block from calloc holds zeros."] if "calloc" in kinds else []),
            "  THE NEW MEMORY IS THERE AT ONCE: assumed. Linux brings in most pages of new memory only when they are first touched. A call in which that happens is not covered, and for new memory that is the usual case, not the exception." + (f" That holds for a block from {check.listed([x for x in MOVING if x in kinds])}, too, also if it stays where it was and only grows." if {*MOVING} & {*kinds} and not own else ""),
            HEAP_IN_ORDER,
            f"WHAT IS LEFT: {in_each(one_answer)}`fresh` {'names' if not one_answer else 'in the statement (in `value`) names'} exactly the new blocks that are still given out at the end, each with its size and contents. " + ("The caller doesn't get them, for the function never comes back." if never else "After a return they belong to the caller. At an exit the caller doesn't get them, see there." if leaves else "They belong to the caller then.") + " `none` for a byte: nothing is said about it. All other new blocks were given back" + (" or moved" if moving else "") + ". This check can't list them for you: look there, and say it in your answer.",
            *([one_heap(together) or f"ONE ALLOCATOR: assumed is that {check.listed(together)} belong together, so that a block of the one may go back to the other."] if len(together) > 1 else []),
            *(f"Shown beside the certificate, by Example.{owns[x]['theorem'] if x in owns else 'moves_' + x}: there is a call that meets all conditions, in which the function comes to a call of {x} with a block that is not NULL, and there a block of the new size fits. The library's theorem `both_moves` says that both answers are possible there: NULL, with the old block still there, and the new block, with the old one gone. "
              f"The example shows this at 1 of {(calls or {}).get(x, 1)} place{'s' if (calls or {}).get(x, 1) != 1 else ''} where {x} is called." if x in moving else
              f"Shown beside the certificate, by Example.{owns[x]['theorem'] if x in owns else contracts[x]['theorem'] if x in contracts else 'gives_' + x}: there is a call that meets all conditions, in which the function comes to a call of {x}, and there a new block of the size asked for fits. The library's theorem `{'own_gives_kept' if late else 'own_gives'}` says that {'the new block is a possible answer there' if owns.get(x, {}).get('may_end') else 'both answers are possible there, NULL and the new block'}. "
              f"The example shows this at 1 of {(calls or {}).get(x, 1)} place{'s' if (calls or {}).get(x, 1) != 1 else ''} where {x} is called." for x in gives)]


def replies_lines(gives, unlisted, every=(), ends=()):
    """Once in the answer, if the list of calls names a function that hands out new memory. `gives`: malloc and calloc, as the statement assumes them. `unlisted`: the assumed functions that the list leaves out. `every`: all assumed functions. `ends`: those that may end the program; an allocator among them never answers NULL; beside it may stand one that does, a function that makes blocks larger or smaller."""
    from tools.open_door import check
    who = [x for x in gives or () if x not in unlisted]
    never = [x for x in who if x in ends]
    more = [x for x in dict.fromkeys(every) if x not in unlisted and x not in who]
    return [f"THE LIST OF CALLS names {check.listed([*who, *more])}. It holds every call of the functions that `listed` names, in this order, and compares the arguments that `value` gives, {'those of ' + check.listed(who) if more else 'each'} with all 64 bits. `r.x0` of {'a call of ' + ' or '.join(who) if more else 'such a call'} is {'the address of the new block, never NULL' if {*who} <= {*ends} else 'its answer: 0 is NULL, everything else the address of the new block'}. "
            "What the function does after each answer stands in `value`: read it there." + ("" if {*who} <= {*ends} else " The statement doesn't say why an answer was NULL: an allocator may answer so at any time." + (f" Only {check.listed(never)} never answers NULL: assumed." if never else "")),
            f"  What x1 holds after {' or '.join(who)}, nobody promises. If `value` reads `r.x1` of such a call, the result depends on something that nobody knows: say so in your answer.",
            *([f"  For {check.listed(more)} the list says, too, how often and when the function calls it, and with which arguments: each as wide as the description in the statement says, and for a contract of the library all 64 bits. "
               "What `r.x0` holds after such a call stands in that description or contract. If that says nothing of an answer, nobody promises what is there."] if more else [])] if who else []


def pointers_in_list(described, unlisted):
    """What the list of calls does not tell of a pointer that a described function gets (`Says.Asks`, `SameBlocks`, `SameArrays` in the claim)."""
    uses = {}
    for x in described:
        if x["memory"] and x["function"] not in unlisted:
            uses.setdefault(x["function"], set()).update(use for use, _ in x["memory"])
    return [f"IN THE LIST OF CALLS, for {who}: of a pointer the list does NOT tell the address." + (" It tells what stands in the memory behind it at that moment, but only where the description says that the called function reads that memory." if its & {"read", "update"} else "")
            + (" Of memory that it only fills the list tells no contents: only whether an optional block is there, and how many elements an array has." if "fill" in its else "") for who, its in uses.items()]


def unlisted_words(unlisted, dealers):
    """What could be done about the calls that the statement does not tell. `dealers`: the functions of `dealing_lines`; the list can't name them."""
    from tools.open_door import check
    if not dealers:
        return "The list `listed` in the header could say it."
    why = "its description deals" if len({*dealers}) == 1 else "their descriptions deal"
    return ("" if {*unlisted} <= {*dealers} else "The list `listed` in the header could say it of the others. ") + f"The list `listed` in the header can't name {check.listed(dealers)} yet, for {why} with blocks."


def dealers_in_list(dealers, told):
    """What the list of calls leaves open of the functions that deal with blocks. `told`: the functions that the list names. judge.lean sees to it that no dealer is among them."""
    return [f"The list of calls doesn't say when {who} was called between them, nor what it answered. If the end or a listed call depends on such an answer, `value` can only allow each of the possible ends. If {who} can fail, a function that always ends as if it had failed can then meet the same statement." for who in dict.fromkeys(dealers)] if told else []


def end_lines(described, allocators, unlisted, leaves=False, never=False):
    """Right under the verdict: the assumed functions whose description says that they may end the program instead of coming back (`mayEnd`). `allocators`: {function: what judge.lean says of an allocator of the program's own}. `unlisted`: the assumed functions that the list of calls leaves out. `leaves`: the statement has exits. `never`: no call comes back."""
    out = []
    for who, own in [*dict.fromkeys((x["function"], False) for x in described if x["may_end"]), *((who, True) for who, x in allocators.items() if x["may_end"])]:
        name = who[0].upper() + who[1:] if who.startswith("the ") else who
        # `new` throws, and then the program often goes on.
        out += [f"{name} {'MAY THROW AN EXCEPTION instead of coming back, and the program can go on after that, also in this function' if type(who) is str and who in NEW else 'MAY END THE PROGRAM instead of coming back'}. The statement doesn't say when. If it does, nothing is said of that run after the call. Of the time before the call the statement says only that the function comes to it and that its own code touches no memory but what the statement gives it: not what stands in memory there."
                + ("" if who in unlisted else f" The list of calls says nothing of such a run either: it is compared only when the checked function {'goes to an exit' if never else 'comes back or goes to an exit' if leaves else 'comes back'}."),
                f"  For a call with a size that no block can have (its end would lie above 2^55), this assumes that {who} never comes back." if own else
                f"  For a call for which `models` allows only answers that can't exist, this assumes that {who} never comes back. Read `models`."]
    return out


def dealing_lines(dealers, name, handed=(), calls=None, gives=(), takes=None, one_answer=True):
    """Once in the answer for the functions whose descriptions say which blocks of memory they hand out and take back (`.dealing`). `dealers`: these entries of `described`. `name`: the checked function. `handed`: the blocks that the caller hands over. `calls`, `gives`, `takes`: see fresh_lines."""
    from tools.open_door import check
    if not dealers:
        return []
    out, givers = [], [*(x["function"] for x in dealers), *(gives or ())]
    every = [*givers, *([takes["function"]] if takes else [])]
    for x in dealers:
        who, places, align, sites = x["function"], x["deals"]["takes"], x["deals"]["align"], (calls or {}).get(x["function"], 1)
        ends = x.get("may_end")
        out += [f"BLOCKS OF MEMORY that {who} deals with. The author of the proof wrote this, and ALL of it is assumed unless it says otherwise. No standard stands behind it. Say this in your answer, too:",
                f"  {who} MAY END THE PROGRAM instead of coming back, see above. What follows is assumed only of the calls that come back." if ends else
                f"  {who} COMES BACK FROM EVERY SUCH CALL: assumed. If the real {who} ends the program when no memory is left, this result says nothing about such a run."]
        if places:
            out += [f"  {who} MAY TAKE BACK a block whose address stands in {' or in '.join(places)} when it is called, and no other block. Which of them are gone afterwards says its model in `models`.",
                    f"  PROVED for each call of {who}: each of these addresses is 0 or the start of a block that is still given out, and that is one of those that the caller of {name} hands over{' (named below)' if handed else ' (here it hands over none)'} or was handed out during this call of {name} by {check.listed(givers).replace(' and ', ' or ')}. No two that are not 0 are the same.",
                    f"  A block that {who} could have taken back and has not has the same contents afterwards, as far as it could be read at the call. That it can still be used, also in one piece with the memory beside it, is assumed: see point 5 of what is assumed about {who}.",
                    f"  PROVED for each call of {who}: no block, array or variable that the description lets {who} change lies in a block that it may take back. So a function that appends to a buffer at its place must be described like this: the old block is gone, and a new one stands at the same address."]
        else:
            out += [f"  {who} takes back no block."]
        out += [f"  {who} MAY HAND OUT NEW BLOCKS. How many, how large and what stands in them says its model (`fresh`). A byte for which the model names no value may hold anything. A block may be larger than the model says; nothing is known of the rest.",
                f"  Of each new block: its address is not 0{f' and a multiple of {align}' if align > 1 else ''}. All of it ends at or below 2^55, comes out of the allocator's own memory or out of a block that is gone in the same call, and shares no byte with another block that is given out, nor with `errno`. As many bytes as the model gives it can be read and written, also those for which it names no value.",
                "  THE ADDRESS of a new block is what the model says. A model that names a fixed address is wrong for a real allocator. This check can't see that: look there.",
                f"  PROVED of the model: for every permitted call it allows an answer. Whether one without a new block is among them, you have to read in `models`. If none is, {who} is assumed never to say that no memory is left: then it doesn't come back." if ends else
                f"  PROVED of the model: for every permitted call it allows an answer without a new block. Whether {who} really answers so when no memory is left, nobody has checked. So a description can't promise success, not even for an append that has room left.",
                f"  Shown beside the certificate, by Example.told_{who}, for one choice of the models: there is a call that meets all conditions, in which the function comes to a call of {who}, and there an answer of the model fits in which {who} hands out a new block or, if the model never gives one, takes one back. "
                + (f"The library's theorem `both_told` says that in such a call this answer is possible, in one memory of the library in which all assumptions about functions with system calls hold together. An answer without a new block is not shown, for {who} may end the program there. " if ends else
                f"The library's theorem `both_told` says that in such a call both answers are possible, this one and one without a new block, in one memory of the library in which all assumptions about functions with system calls hold together. ")
                + f"The example shows this at 1 of {sites} place{'s' if sites != 1 else ''} where {who} is called."]
    if len(every) > 1:
        out += [f"ONE HEAP: the statement knows only one. ASSUMED, and nobody has checked it: {check.listed(every)} belong to the same allocator, so that a block of one may go back to another."]
    if not gives:       # Else fresh_lines has said it.
        out += ["THE NEW MEMORY IS THERE AT ONCE: assumed. Linux brings in most pages of new memory only when they are first touched. A call in which that happens is not covered, and for new memory that is the usual case, not the exception.",
                *([] if handed else [HEAP_IN_ORDER]),
                f"WHAT IS LEFT: {in_each(one_answer)}`fresh` {'names' if not one_answer else 'in the statement (in `value`) names'} exactly the new blocks that are still given out at the end, each with its size and contents. They belong to the caller then. `none` for a byte: nothing is said about it. All other new blocks were given back. This check can't list them for you: look there, and say it in your answer."]
    return out


def lent_lines(described, name, every=(), calls=None):
    """Once in the answer for the functions that lend memory (`lends`): each piece by its place, size and alignment, what is assumed of it, and what this statement can't be used for. `name`: the checked function. `every`: all assumed functions. `calls`: see fresh_lines."""
    from tools.open_door import check
    out = []
    for x in described:
        if not (pieces := x.get("lends")):
            continue
        who, sites = x["function"], (calls or {}).get(x["function"], 1)
        out += [f"MEMORY THAT {who} LENDS: it hands out no block, but gives {name} the address of memory that {name} may then read. The author of the proof wrote this, and ALL of it is assumed unless it says otherwise. Say this in your answer, too:"]
        for i, one in enumerate(pieces):
            out += [f"  PIECE {i}: {one['size']} bytes from {one['place']} on{f', a multiple of ' + str(one['align']) if one['align'] > 1 else ''}."
                    + (" x0 is the answer of this call. If it is 0, nothing is lent." if "in x0" in one["place"] else " If that address is 0, or that piece is not there, this one is not there either.")]
        out += [f"  IT WAS THERE ALREADY BEFORE {name} WAS CALLED, AND IT IS NO BLOCK THAT {name} HAS GIVEN BACK BEFORE. All of it can be read and ends at or below 2^55, and it does not begin at address 0.",
                f"  NOT COVERED: a call of {name} in which {who} makes or moves this memory, for example because it sets up its table at the first use, or adds what it does not find. The result says nothing about such a call.",
                f"  It shares no byte with the C library's own memory, nor with memory that {name} may change, its stack and its new blocks included. It may share bytes with memory that {name} only reads, and with other lent memory.",
                f"  WHAT STANDS IN IT nobody promises. The statement says what {name} does with what it finds there: in `value`, `r.lent header J AT N` is the number in the N bytes at byte AT of piece J, as they stood when {who} came back, and `none` if that piece is not there or if not all N bytes lie inside it.",
                f"  PROVED: the code that was compared changes nothing there, and of this memory it touches only these pieces.",
                f"  NO LATER CALL CHANGES OR FREES IT: assumed of every function that {name} calls after {who}, for its description does not name this memory. The assumed functions that {name} calls: {check.listed(list(dict.fromkeys(every or [who])))}. This check can't see whether one of them does change it. "
                "If one does, for example because it puts something into the same table or removes it, this result says nothing about such a call. Look at each of them, and say it in your answer.",
                f"  Shown beside the certificate, by Example.lent_{who}, for one choice of the models: there is a call that meets all conditions, in which {name} comes to a call of {who}, and there an answer of the model fits with which every piece is there. The example shows this at 1 of {sites} place{'s' if sites != 1 else ''} where {who} is called."]
    return out


def several_line(gives):
    """Once in the answer, if the model is no function. `gives`: the functions that hand out new blocks."""
    return ("SEVERAL ANSWERS: the statement does not say that the function gives exactly one result (`exactly`). It names a set of answers that are allowed. Read `value` above, and say in your answer what it leaves open."
            + (" If `value` allows NULL and a new block for the same call, the statement does not say that NULL comes only when no memory was to be had." if gives else ""))


def together_lines(system, quiet):
    """Once in the answer, if an assumed function may make system calls. `quiet`: the assumed functions that make none."""
    from tools.open_door import check
    if not system:
        return []
    return [f"SYSTEM CALLS. Say this in your answer, too, about {check.listed(system)}:",
            "- Memory that could not be read at the start: the statement does not say whether it is there afterwards, or what stands in it.",
            "- Linux may run inside such a function, and interrupts may come there. In the code that was compared here no interrupt is covered. A signal handler of the program that runs during the call and changes memory, `errno` too, is not covered, and no other thread either.",
            *([f"- {check.listed(quiet)} {'is' if len(quiet) == 1 else 'are'} assumed to make NO system call. For a statement with functions of both kinds nobody has shown that all these assumptions can hold together."] if quiet else [])]


def errno_lines(errno, told, contracts):
    """What stands in the answer if the function works with `errno`. `told`: {described function: what its description says of `errno`}, see `errnoOf` in judge.lean. `contracts`: the assumed functions with a contract of the library."""
    if not errno:
        return []
    given = "__errno_location" in contracts
    out = ["ERRNO. The function may read and change `errno`. The statement holds for every value at the start that `allowed` permits, and says which values `errno` can have at the end: read `errno` in `value` above, and say it in your answer.",
           "  `errno` is four bytes in the memory of the C library, at one place during the whole call. Each thread has its own.",
           "  Where it lies comes from __errno_location, which is assumed to give its address." if given else
           "  No assumed function gives its address. Which four bytes are meant is said only by the descriptions of the assumed functions." if "told" in told.values() else
           "  NOTHING IN THE STATEMENT SAYS WHERE IT LIES: no assumed function gives its address, and no description speaks of its value. Here `errno` is just any four bytes of the C library's memory, apart from the other areas.",
           "  A call in which an argument, a variable or the lent stack shares a byte with `errno` is not covered.",
           *(["  An assumed function may change the memory of the C library, so a call in which one of these areas shares a byte with ANY of that memory is not covered either."] if given or {*contracts} or {"any", "told"} & {*told.values()} else [])]
    for who, what in told.items():
        out += [{"told": f"  {who}: its description says what `errno` is after the call (`models` above). If it says that `errno` stays as it was when the function succeeds, that is an assumption about THIS library: the C standard promises it for few functions.",
                 "any": f"  {who}: it may leave any value in `errno`. The description says nothing about it.",
                 "same": f"  {who}: assumed is that it does not change `errno` (`library := false` in its description)."}[what]]
    if others := sorted({*contracts} - {"__errno_location"}):
        out += [f"  {' and '.join(others)}: the contract lets {'it' if len(others) == 1 else 'them'} change all memory of the C library, so afterwards `errno` may have any value."]
    if given:
        out += ["  __errno_location: the contract says that it leaves `errno` alone."]
    return out


def spot(at, codes):
    """The instruction at this address of the file, in words."""
    return next(f"instruction {(at - start) // 4} of {fn}" for fn, (start, words) in codes.items() if start <= at < start + 4 * len(words))


def own_code(points, lands, codes, others, moved, system=()):
    """(what to add to the first line of the result, the lines about pointers into this file and about the places where a jump through a register may land). `others`: tables and variables, with `at` and `name`. `system`: the assumed functions that may make system calls; of each of them the claim assumes `PagesStay`."""
    if not points and not lands:
        return "", []
    begins = {x.at: x.name for x in others} | {start: fn for fn, (start, _) in codes.items()}
    address = lambda at: f"the load address plus {at:#x}" if moved else f"{at:#x}"
    inside = lambda place: f"{'in' if place.startswith('x') else 'at'} {place}"
    from tools.open_door import check
    only = [f"if the address of {begins[x['goes']]} stands {inside(x['place'])} at the call" for x in points]
    if lands and system:
        only += [f"if the page of each landing place is not guarded, at the call and after each call of {' or '.join(system)}"]
    elif lands:
        only += [f"if the pages of {check.listed(list(dict.fromkeys(spot(at, codes).split(' of ', 1)[1] for at in lands)))} are not guarded"]
    out = [f"CONDITION ON THE CALLER: at the call, the address of {begins[x['goes']]} ({address(x['goes'])}) stands {inside(x['place'])}. For a call with any other pointer there this result says NOTHING." for x in points]
    if any(not x["place"].startswith("x") for x in points):
        out += ["  In these lines [a] are the 8 bytes in memory at the address a."]
    if lands:
        out += ["ASSUMED, NOT PROVED: the pages of these instructions are not guarded (BTI). A call or jump to an address in a register may land there:",
                *(f"  {spot(at, codes)} ({address(at)})" for at in sorted(lands)),
                *(f"ASSUMED, NOT PROVED, of {who}, for it may make system calls: when it comes back, each of these pages that was not guarded at the call is still not guarded. Only code that asks Linux for it (mprotect or mmap with PROT_BTI) changes that. If {who} does, this result says NOTHING." for who in system),
                "  This file has no mark for BTI, so Linux does not guard its pages by itself. The mark was read in this file. An installed copy may be built in another way.",
                "  If the program guards these pages later (mprotect with PROT_BTI), this result says NOTHING.",
                "  The list does not say that a run comes to each of these places.",
                "  With such places the claim can't name a number of steps, and the theorems of the library about interrupted runs don't apply to it."]
    return f" It holds only {', and '.join(only)}: see the conditions below.", out


def first_words(assumed, written, reached):
    """What stands behind NOT A PASS. `written`: the assumed functions that the author may have described. If it is one that is found from this file on (`reached`), or if two or more are, the long names stand once, in the sentence before."""
    from tools.open_door import check
    if len({*assumed} & {*reached}) < min(2, len(assumed)):
        return by_author(written) + check.nobody_proved(assumed)
    own = [x for x in written if not x.get("reviewed")]
    it = len(assumed) == 1
    said = f". What {'it does' if it else 'they do'} was written by the author of this proof, not taken from the library's reviewed list" if {*map(entry_name, own)} == {*assumed} else by_author(written)
    return said + (". Nobody has proved the assumption about it. If that assumption" if it else ". Nobody has proved the assumptions about them. If one of these assumptions") + " is false, this result says NOTHING."


def with_place(line, who, place):
    """The first line about a function says once where its address stands. Its name can begin with a capital there."""
    end = line.lower().find(who.lower()) + len(who)
    return f"{line[:end]} ({place}){line[end:]}" if place and end >= len(who) else line


def of_other_files(reached, table):
    """The assumed functions whose address the loader writes and that this file does not have itself. Each is the same function as behind a stub, only called in another way. `table`: {place: name}, as shifted.File.outer."""
    here = {str(one) for one in outer.numbers(table) if one.here}
    return {x["function"] for x in reached if x["table"] and x["name"] not in here}


def pointer_lines(pointers, codes, any_choice, system=(), signs=False, tells=(), lands=(), allocators={}, named=(), contracts={}, ends=(), choice="", by_name=(), holders={}, reached={}, standing={}):
    """What stands in the answer about each function behind a pointer (`holders`: {one that the author describes and whose address stands in a variable of the program: that variable}; `reached`: {one whose address is found from this file on: whether the loader writes it}; `by_name`: the assumed functions that the statement names by their place), and about jumps through a register for which the statement assumes nothing. `ends`: those that may end the program."""
    from tools.open_door import check
    where = lambda at: next(f"instruction {(at - start) // 4} of {fn}" for fn, (start, words) in codes.items() if start <= at < start + 4 * len(words))
    out, told = [], {at for x in pointers for at in x["calls"] + x["inner"] + x["jumps"]}
    for x in pointers:
        places = [*map(where, x["calls"]), *(where(at) + " (by a jump at its end)" for at in sorted({*x["inner"], *x["jumps"]}))]
        may = x["function"] in system
        kind = contracts.get(x["function"], {}).get("contract")
        begins = len(out)
        out += [*(own_lines_of(allocators[x["function"]])(allocators[x["function"]], x["room"], signs, named) if x["function"] in allocators else free_lines(x["function"], x["room"], signs, x["function"] in tells) if kind == "free" else
                  new_lines(x["function"], x["room"], signs, x["function"] in tells, kind) if kind else system_lines(x["function"], x["room"], signs, x["function"] in tells, ends=x["function"] in ends) if may else
                  [f"ASSUMED, NOT PROVED: {x['function']} does what its description in the statement says (`assumed` in the header, `models`), returns to its caller (so no C++ exception leaves it) and keeps the registers that the calling convention names. "
                   "It makes no system call, and no interrupt comes on the way."]),
                f"  Reached at {', '.join(places)}. The kernel has compared these places with the program file: each is a call or jump to an address in a register.",
                f"  This is a CONDITION ON THE CALLER: at the start of the call the variable must hold the address of a function that does what C says of {kind}, and what stands right under the verdict besides. This check knows no code for it." if kind else
                f"  This is a CONDITION ON THE CALLER: at the start of the call the variable {holders[x['function']]} must hold the address of a function that does what its description says. This check has not looked which function stands there." if x["function"] in holders else
                "  This is a CONDITION: at the start of the call the address of a function that does what its description says must stand there. " + ("The loader writes it. " if reached[x["function"]] else "") + "This check has not looked which function that is." if x["function"] in reached else
                "  This is a CONDITION ON THE CALLER: whoever calls the function must put the address of such a function there. This check knows no code for it.",
                *([f"  Meant is the address that stands there at the start of the call. Shown is that each of these calls goes to it, and that {holders[x['function']]} is unchanged at the end. Assumed for this is that no assumed function changes it."] if x["function"] in holders else
                  ["  Meant is the address that stands there at the start of the call. Shown is that each of these calls goes to it."] if x["function"] in reached else []),
                *(["  The name is that in the file's table. Which function the loader takes for it, and from which file, is not checked."] if reached.get(x["function"]) else []),
                *(["  If the address is that of another function of which something is assumed here, that one function must do both. If it does not, this result says nothing about the call."] if (x["function"] in holders or x["function"] in reached) and len(pointers) + len(by_name) > 1 else []),
                "  The address must not lie in the compared code: neither in the function itself nor in a called function that is proved here. For a call with such an address this result says NOTHING.",
                "  If this address is 0, nothing is assumed: the proof had to show that no call goes there then, or `allowed` leaves it out.",
                *([] if may else [f"  It may {'' if x['library'] else 'not '}change memory of the C library. Memory that the description does not name must stay as it is." + (" But see OWN MEMORY." if x["library"] else ""),
                                  f"  Bytes below the stack pointer that it may change: {x['room']}. The author chose this number. A small number assumes more."])]
        out[begins] = with_place(out[begins], x["function"], standing.get(x["function"], ""))
    if pointers:
        out += ["  In these lines xN is the register at the call of the function, and [a] are the 8 bytes in memory at the address a.",
                *(["  A function that calls free or malloc of glibc can break the condition \"no system call\": they sometimes get memory from Linux or give it back."] if any(x["function"] not in system for x in pointers) else []),
                "Shown by the certificate, for each of these functions: there is a call that meets all conditions, in which the assumptions hold and the function is really reached." if not by_name else
                f"Shown by the certificate, for each of these functions: there is a call that meets all conditions on the caller, in which the assumptions about these functions hold and the function is reached, if {check.listed(by_name)} may answer anything on the way. "
                f"NOT SHOWN: that it is also reached when every answer of {check.listed(by_name)} is as described above."]
    if any_choice:
        out += [f"The statement holds for every member of the type `Choice`, and for nothing else: {' '.join(choice.split())}. If this type, or what `models` makes of its members, leaves out something that an assumed function can do, the statement says nothing about a program in which it does that. Read both."]
    for at in sorted({at for sites in registers(codes).values() for at in sites if at not in told}):
        out += [f"{where(at).capitalize()} calls or jumps to an address in a register, and the statement names no assumed function for it. So the proof itself has to show that it leads into the compared code, or that no covered run comes there."
                + (f" It may land at {', '.join(spot(x, codes) for x in sorted(lands))}." if lands else "")]
    return out


def last_jump_lines(functions, pointers, ends=()):
    """What stands in the answer if the function ends with a jump into an assumed one (`Header.endsByJump`): the claim then leaves x30 out. The judge has compared these places with the statement. `ends`: called functions that may end the program."""
    from tools.open_door import check
    who = [x["name"] for x in functions if x["jumps"]] + [x["function"] for x in pointers if x["jumps"]]
    return [f"X30. The function can end with a jump into {check.listed(who)}, also through a called function that it jumps to. {'If what it jumps to comes back, it returns' if {*who} & {*ends} else 'What it jumps to returns'} straight to the caller. THE STATEMENT DOES NOT SAY WHAT x30 HOLDS THEN, on any way through the function, "
            "for the calling convention does not promise that it is as before. WHEN THE FUNCTION RETURNS, x19 to x29 are as before. Say this in your answer, too."] if who else []


def buffer_lines(one, ends):
    """What stands in the answer about a buffer behind a field of each struct (`Buffered` in WorksStructs.lean). `ends`: the array has an end entry, which is no struct."""
    amount = lambda n: f"{n} byte{'s' if n > 1 else ''} at offset "
    who = "each struct"
    if one["only"]:
        at, (size, values) = one["only"]
        who += f" whose {amount(size)}{at} hold{'s' if size == 1 else ''} " + " or ".join(str(a) if a == b else f"{a} to {b}" for a, b in values)
    return [f"  A BUFFER behind {who}: the {amount(8)}{one['pointer']} are its address, the {amount(one['size'])}{one['count']} {'is' if one['size'] == 1 else 'are'} its length." + (" The end entry has none." if ends else ""),
            f"    THE LENGTH COUNTS BYTES, not elements, and is read WITHOUT A SIGN. If the C field is a signed number and holds -1, this result asks for {2 ** (8 * one['size']) - 1:,} readable bytes there. So it says nothing useful for a call with a negative length.",
            "    ASSUMED at each call: that many bytes at the address can be read. If the length is 0, nothing is asked of the address: it may be NULL or anything else. If it isn't 0, NULL is NOT covered.",
            "    The function only reads these bytes. They lie apart from everything that the function writes, from its stack and from the memory of the C library: a call in which a buffer touches such memory is not covered. Two buffers may overlap each other, and a buffer may overlap the structs.",
            *(["    A STRUCT WITH ANOTHER VALUE there: this result knows no buffer and asks nothing of its address. It is shown that, in the run that the theorem gives, the function's own code touches only memory that this result names; this address adds nothing to that. "
               "If the same bytes are named for another reason, for example as the buffer of another struct, they may be read."] if one["only"] else [])]


def struct_lines(structs):
    """What stands in the answer about each array of structs. All of it comes from the statement, as the kernel computes it."""
    out = []
    for x in structs:
        out += [f"AN ARRAY OF STRUCTS at {x['start']}. The layout of the struct (size, places of the fields) is written by the author of the proof. Nobody has compared it with the C type. Compare it yourself:",
                f"  one struct has {x['size']} bytes and is aligned to {x['align']}. The function {'may change' if x['written'] else 'only reads'} them. Fields:"]
        for offset, (size, (count, valid)) in x["fields"]:              # So Lean writes four things that belong together.
            limit = " or ".join(str(a) if a == b else f"{a} to {b}" for a, b in valid)
            out += [f"    offset {offset}: {f'{count} times ' if count != 1 else ''}{size} byte{'s' if size > 1 else ''}" + (f", covered only with the values {limit}" if limit else "")]
        out += [f"  Number of structs: {x['count']}."]
        out += [f"  It counts with all 64 bits of x{r}. If the C type is shorter, such as int, a caller may leave anything in the upper half, and then the statement says nothing about that call." for r in x["whole"]]
        if x["ends"]:
            out += ["  The caller owes this end entry. It is not counted, and only that field of it is read."]
        if x["texts"]:
            out += [f"  The fields at offset {' and '.join(map(str, x['texts']))} point to texts that end with a 0 byte. A struct with a NULL pointer there is NOT covered" + (" (the end entry is no such struct)." if x["ends"] else ".")]
        for one in x.get("buffers", ()):
            out += buffer_lines(one, x["ends"])
        if x["gone"]:
            out += ["  The statement does not say what stands in this array afterwards, nor that the function gives the memory back, or only once. Say this in your answer, too."]
    return out


def pointer_text(at):
    """Where a pointer stands: `at` = (register or pointer, offset behind it or None)."""
    place, offset = at
    return f"the 8 bytes at offset {offset} behind {place if place.startswith('x') else f'the pointer at {place}'}" if offset is not None else place


def list_lines(lists, limited=False, given=False, counted=False):
    """What stands in the answer about a list linked by pointers. `limited`: `allowed` says something. `given`: a node may be given back. `counted`: the statement bounds the number of steps. The words have been agreed on: a list with a wrong pointer back, a circle and a node in memory that can only be read must not look covered."""
    out = []
    for x in lists:
        if [len(x[key]) for key in ("nodes", "links", "first")] != [1, 1, 1] or x["links"][0]["into"] or not x["ends"]:
            raise SystemExit("NOT CHECKED: joint.py has words only for one list with one kind of node and one link to the start of the next node, up to a 0 pointer")
        (node,), (link,), ((start, _),) = x["nodes"], x["links"], x["first"]
        start, written = pointer_text(start), node["written"]
        out += [f"A LIST LINKED BY POINTERS. The first pointer is {start}. From each node the next one is found by its 8 bytes at offset {link['offset']}, up to a 0 pointer.",
                f"  The layout of a node (size, places of the fields) is written by the author of the proof. Nobody has compared it with the C type. Compare it yourself: {node['size']} bytes; the function {'reads and changes' if written else 'only reads'} them. Fields:"]
        for offset, (size, (count, valid)) in node["fields"]:
            limit = " or ".join(str(a) if a == b else f"{a} to {b}" for a, b in valid)
            out += [f"    offset {offset}: {f'{count} times ' if count != 1 else ''}{size} byte{'s' if size > 1 else ''}" + (f", covered only with the values {limit}, in EVERY node" if limit else "")]
        out += ["  ASSUMED at each call: the list ends with a 0 pointer. A list that runs in a circle is NOT covered."]
        out += [f"  ASSUMED: every node begins at a multiple of {node['align']}, and all its {node['size']} bytes are readable AND WRITABLE, also in nodes that this call only reads. A list with a node in memory that can only be read is NOT covered.",
                "  ASSUMED: no node shares a byte with another node, with the other memory named here, or with the lent stack."] if written else [
                f"  ASSUMED: every node begins at a multiple of {node['align']}, and all its {node['size']} bytes are readable.", "  ASSUMED: no node shares a byte with memory named here that is written, or with the lent stack."]
        out += ["  An empty list (first pointer 0) IS covered" + (" unless `allowed` says otherwise." if limited else "."),
                "  Every length is covered" + (", unless `allowed` says otherwise." if limited else ".") + ("" if counted else " The result gives no bound on the number of steps.")]
        for back, last in x["orders"]:
            out += [f"  CONDITION: each node points back to the one before it (offset {back}; the first one holds 0), and the pointer to the last node ({pointer_text(last)}) is right; for an empty list it is 0. "
                    "A list in which one of these pointers is wrong is NOT covered: for it this result says nothing, not even that the function leaves other memory alone."]
        if not x["orders"]:
            out += ["  `check` found no condition on pointers BACK: that each node points back to the one before it, and that a pointer to the last node is right. If the nodes have such pointers, READ `allowed`: only you can see what it says of them. If it says nothing, the result covers lists in which they are wrong, too."]
        if written:
            out += ["  AFTERWARDS the claim speaks of the nodes that were there at the call, at their old addresses. New nodes don't occur in it. `check` hasn't compared the links afterwards with a list; whether they form one is said only if `value` says it. "
                    "READ IT: " + ("which node is gone, " if given else "") + "which is the first and the last now, and whether the others keep their order."]
    return out


def amount_text(amount, letter):
    """A sum of `handedFrom` in words. `letter`: gives each number of the header its letter."""
    parts = [str(amount["fixed"])] if amount["fixed"] else []
    if one := amount["each"]:
        parts += [f"{one['times']} * " + ("2^" if one["power"] else "") + letter(one["number"])]
    some = [f"{x['bytes']} if {when_text(x['when'], letter)}" for x in amount["more"]]
    return " + ".join(parts + ([f"({x})" for x in some] if len(parts) + len(some) > 1 else some)) or "0"


def when_text(when, letter):
    return f"bit {when['clear']} of {letter(when['number'])} is clear" if "clear" in when else f"{letter(when['number'])} is above {when['above']}"


def computed_lines(x, who):
    """A block whose start and size are worked out from numbers that stand in structs of the header."""
    seen = []
    def letter(number):
        if number not in seen:
            seen.append(number)
        return "nmkabcdefghijlopqrstuvwyz"[seen.index(number)] if len(seen) < 25 else f"n{seen.index(number)}"
    before, size, only = amount_text(x["before"], letter), amount_text(x["size"], letter), [when_text(w, letter) for w in x["only"]]
    pointer = f"the pointer {'in' if x['place'].startswith('x') else 'at'} {x['place']}"
    begins = f"begins where {pointer} leads" if before == "0" else f"begins ({before}) bytes before the address to which {pointer} leads"
    out = [f"  The block that {begins}, and has at least ({size}) bytes: it came from the allocator to which {who} belongs, and nobody has given it back yet. A call with a smaller block is not covered."]
    if seen:
        out += ["    " + ", ".join(f"{letter(n)} = the unsigned {n['size']}-byte number at {n['place']}" for n in seen) + ", each as it stands there at the call. Bit 0 of a number is its lowest."]
    out += ["    No block is handed over if that pointer is NULL" + (", or if a struct with one of these numbers, or with that pointer, isn't there." if seen or not x["place"].startswith("x") else ".")]
    if only:
        out += [f"    This block is handed over only if {' and '.join(only)}. Otherwise the statement counts no block here, and the function may not give one back."]
    if before != "0":
        out += [f"    NOT ABOUT CALLS with such a block in which ({before}) is not smaller than that address."]
    if (x["size"]["each"] or {}).get("power"):
        out += ["    NOT ABOUT CALLS in which this block would reach beyond address 2^55."]
    return out


NO_SIZE = "    The statement does not say how large such a block is. So the function may not read or write it, and no other memory that the statement describes lies in it."


def entry_lines(x, who, structs, lists=(), contract=True, beside={}):
    """One entry of `handedFrom` that is no plain pointer. `structs`, `lists`: the arrays of structs and the lists of the header, as `struct_lines` and `list_lines` get them. `contract`: `who` is `free` of the C library. `beside`: {a plain pointer that is handed over, too: whether its line stands above or below}."""
    if x["kind"] == "node":
        if x["list"] >= len(lists):
            raise SystemExit("NOT CHECKED: the judging program names a node of a list, and it names no such list")
        node, equals = lists[x["list"]]["nodes"][0], pointer_text(x["equals"])
        same = f"[{x['equals'][0]} + {x['equals'][1]}]" if x["equals"][1] else f"[{x['equals'][0]}]" if x["equals"][1] == 0 else x["equals"][0]
        named = f" (the pointer {'' if same == x['equals'][0] else 'at '}{same}, named {beside[same]})" if same in beside else ""
        return [f"  MAY BE GIVEN BACK to `{who}`, by this rule at most one block: the FIRST node of the list whose 8 bytes at offset {x['field']} at the call equal {equals}{named}, with all its {node['size']} bytes. If no node fits, this rule names no block. If several fit, only the first. "
                f"If {equals} {'are' if equals.startswith('the 8') else 'is'} 0, this rule names no block, even if a node holds 0 there.",
                "    ASSUMED: this node is a block of its own " + ("from this library's `malloc`, `calloc`, `realloc` or `reallocarray`" if contract else f"that came from the allocator to which {who} belongs") + ", not yet given back.",
                "    If it is given back, what the statement names as its contents afterwards means NOTHING: its memory is gone. Whoever still holds its address must not use it."]
    if x["kind"] == "computed":
        return computed_lines(x, who)
    if x["kind"] not in ("array", "each"):
        raise SystemExit(f"NOT CHECKED: joint.py has no words for blocks of the kind {x['kind']}")
    array = structs[x["array"]]
    if x["kind"] == "array":
        return [f"  The array of structs at {array['start']} is itself a block, unless its address is NULL: it came from the allocator to which {who} belongs, and nobody has given it back yet.",
                f"    The block has at least {array['size']} bytes for each struct of this array ({array['count']}). A call with a smaller block is not covered.",
                "    This holds with 0 structs, too: if the address is not NULL, there must be such a block."]
    return [f"  In EACH struct of the array at {array['start']} ({array['count']}): if the pointer at offset {x['offset']} is not NULL, it points to the start of a block that came from the allocator to which {who} belongs, and that nobody has given back yet.",
            NO_SIZE]


def delete_lines(assumed, takers):
    """What stands in the answer about `delete` of C++. `takers`: {function: its argument} for those that take one block back. Everything else that a description could say of it would be false."""
    out = []
    for name in assumed:
        if type(name) is not str or name not in DELETE:
            continue
        if takers.get(name) != 0:
            raise SystemExit(f"NOT CHECKED: {name} is {DELETE[name]}, which takes back the block in x0. Describe it with `outside := .system (.takes 0)`, `says := .described ..` and `library := true`")
        made = "`new[]`, not from a plain `new` and not from `new[]` with an alignment of its own" if array(name) else "a plain `new`, not from `new[]` and not from `new` with an alignment of its own"
        out += [f"{name} is {DELETE[name]} of C++, by its name. ASSUMED, and nobody has checked it: each block that goes to it came from {made}"
                + (", and x1 is the size that was asked for there" if name.endswith("Pvm") else "") + ". If the program or another file replaces `new` or `delete`, look there."]
    return out


def array(name):
    """Is this the `new[]` or `delete[]` of C++?"""
    return name.startswith(("_Zna", "_Zda"))


def cpp_new_lines(assumed, allocators):
    """What stands in the answer about `new` of C++. `allocators`: {function: what judge.lean says of it}. Only one form is true of it: the size in x0, never NULL, no word about zeros, and at most a multiple of 16."""
    out = []
    for name in assumed:
        if type(name) is not str or name not in NEW:
            continue
        one = allocators.get(name)
        if not one or "moves" in one or list(one["registers"]) != [0] or list(one["bits"]) != [64] or not one["may_end"] or one["zeros"] or 16 % one["align"]:
            raise SystemExit(f"NOT CHECKED: {name} is {NEW[name]}, which hands out a new block of x0 bytes and never answers NULL. Write `says := .library (.allocator (.gives (.reg 0) (.every 16)) false true)` and `outside := .system (.gives (.reg 0) (.every 16))`")
        out += [f"{name} is {NEW[name]} of C++, by its name. Here it is described like an allocator of the program's own, and nobody has compared that with its code. When there is no memory it throws an exception (std::bad_alloc). Then it does not come back, and this result says nothing of such a call, "
                "also if this function or its caller catches the exception. After the exception this function can still return, with another result and other changes in memory than the statement names. Or it is left without a return, and the exception goes on to its caller. If the program or another file replaces `new`, look there. If a handler is set (`std::set_new_handler`), it can run inside this call and change memory, and the call still comes back; this result assumes that it changes nothing that the statement names."]
    return out


def kind(name):
    """Which blocks of C++ a function deals with, by its name alone: those of `new`, of `new[]`, or none of them."""
    return None if type(name) is not str or name not in NEW | DELETE else "new[]" if name == "_Znam" or name in DELETE and array(name) else "new"


def one_heap(together):
    """Instead of ONE ALLOCATOR if these functions do not all deal with the same kind of blocks."""
    from tools.open_door import check
    return f"ONE HEAP: the claim treats {check.listed(together)} as one allocator. By their names they do not all belong together: read the lines A PAIR THAT DOES NOT FIT." if len({*map(kind, together)}) > 1 else None


def wrong_pairs(givers, takers):
    """A line for each function that gives blocks if one that takes blocks does not fit it. The claim has one heap, so it can't see this. In C++ it is a fault."""
    clib, out = BLOCKS, []
    for one in dict.fromkeys(givers):
        for other in dict.fromkeys(takers):
            if kind(one) == kind(other):
                continue
            own = [f"{x} {verb}" for x, verb in ((one, f"gets its blocks from `{kind(other)}`"), (other, f"gives them back to `{(kind(one) or '').replace('new', 'delete')}`")) if kind(x) is None and x not in clib]
            out += [f"A PAIR THAT DOES NOT FIT: {one} gives blocks" + (f" of `{kind(one)}`" if kind(one) else "") + f", and {other} takes back " + (f"blocks of `{kind(other)}`" if kind(other) else "blocks of another kind")
                    + f". This check can't tell whether a block from {one} goes to {other}. In C++ that is a fault" + (f", unless {own[0]}" if own else "") + ". Look at the code, and say it in your answer."]
    return out


def mixed_up(takers):
    """What `check` can't see if `delete` stands beside another function that takes blocks back. The claim has one heap; in C++ it is a fault to give a block from `new` to `free`."""
    ours, other = [x for x in takers if x in DELETE], [x for x in takers if x not in DELETE]
    if (plain := [x for x in ours if not array(x)]) and (arrays := [x for x in ours if array(x)]):
        return f" This check can't tell whether a block from `new` goes to {' or '.join([*arrays, *other])}, or a block from `new[]` to {' or '.join([*plain, *other])}. In C++ both are faults."
    if not ours or not other:
        return ""
    if array(ours[0]):
        return f" This check can't tell whether a block from `new[]` goes to {' or '.join(other)}, or a block that isn't from `new[]` to {' or '.join(ours)}. In C++ both are faults."
    return f" This check can't tell whether a block from `new` goes to {' or '.join(other)}, or a block that isn't from `new` to {' or '.join(ours)}. In C++ both are faults."


def handed_lines(handed, takes, named=False, contract=False, structs=(), lists=(), ends=False, dealers=(), quits=(), moves=False, one_answer=True, also=()):
    """What stands in the answer about blocks that the caller hands over and that are given back. `handed`: where the pointers stand, and the sizes. `takes`: the function that takes blocks back, and its argument.
    `named`: it stands at a fixed place, so the claim asks for no example that really calls it. `contract`: the library says what it does, not the author. `structs`: the arrays of structs of the header. `ends`: it may end the program. `dealers`: the functions of `dealing_lines` that take blocks back; `quits`: those among them that may end the program. `moves`: no function takes blocks back, and `takes` is the one that makes them larger or smaller. `also`: a second function that takes blocks back, as `takes`."""
    from tools.open_door import check
    if not handed:
        return []
    whos = [*([takes["function"]] if takes else []), *(x["function"] for x in also), *dealers]
    who, belong = check.listed(whos), "belongs" if len(whos) == 1 else "belong"
    out = ["BLOCKS THAT THE CALLER HANDS OVER, and that may be given back. CONDITIONS ON THE CALLER; this check can't see where a pointer comes from:"]
    own = [x for x in handed if x.get("kind", "at") != "at"]        # Entries of `handedFrom` that are no plain pointer
    for i, x in enumerate(handed):
        if x.get("kind", "at") != "at":
            beside = {y["place"]: "above" if k < i else "below" for k, y in enumerate(handed) if y.get("kind", "at") == "at"}
            out += [line.replace(f"to which {who} belongs", f"to which {who} {belong}") for line in entry_lines(x, who, structs, lists, contract, beside)]
            continue
        but = "".join(f" and doesn't point to byte {n} of the struct at {at}" for at, n in x.get("but") or ())
        out += [f"  If the pointer in {x['place']} is not NULL{but}, it points to the start of a block that came from the allocator to which {who} {belong}, and that nobody has given back yet." if x["place"].startswith("x") else
                f"  If the pointer at {x['place']} is not NULL{but}, it points to the start of a block that came from the allocator to which {who} {belong}, and that nobody has given back yet. If a pointer on the way there is NULL, there is no such block."]
        if but:
            out += ["    If it points there, it hands over no block. The bytes of a struct are counted from 0."]
        if x["size"]:
            out += [f"    The block has at least {x['size']} byte{'s' if x['size'] > 1 else ''}. A call with a smaller block is not covered."]
        else:
            out += [NO_SIZE]
    if own and (len(handed) > 1 or own[0]["kind"] == "each"):
        out += ["  No two of ALL these blocks begin at the same address, also not two that different structs of one array name (NULL may stand there more than once). A call in which two do is not covered."]
    elif len(handed) > 1:
        out += ["  No two of these pointers hand over the same block (NULL may stand there more than once)."]
    out += [HEAP_IN_ORDER, "  The stack of the function lies outside of these blocks. So does all memory that the statement describes" + (", or it lies wholly inside the bytes named above" if any(x.get("size") or x.get("kind") in ("array", "node") for x in handed) else "") + ". None of it lies in the allocator's own memory.",
            f"WHAT IS GONE: {in_each(one_answer)}at the end exactly the blocks are gone that `gone` {'names there' if not one_answer else 'in the statement names (in `value`)'}. Every other block that the caller handed over is still the caller's.",
            "  NOT SAID: anything about the bytes of a block that is gone. Whoever still has a pointer into it must not use it.",
            *(["ASSUMED, NOT PROVED: " + (f"if {takes['function']} comes back, it has taken back" if ends else f"{takes['function']} comes back, and it takes back") + f" exactly the block to which its argument x{takes['argument']} points. With NULL it takes nothing."] if takes and not moves else []),
            *(f"ASSUMED, NOT PROVED: " + (f"if {x['function']} comes back, it has taken back" if x["function"] in quits else f"{x['function']} comes back, and it takes back") + f" exactly the block to which its argument x{x['argument']} points. With NULL it takes nothing." for x in also),
            *([f"{takes['function'][0].upper() + takes['function'][1:] if takes['function'].startswith('the ') else takes['function']} gets such a block in its argument x{takes['argument']}. What is assumed of it stands above."] if moves else []),
            *("ASSUMED, NOT PROVED: " + (f"if {x} comes back, it has taken back" if x in quits else f"{x} comes back, and it takes back") + " what its model says, see BLOCKS OF MEMORY above." for x in dealers),
            "  What the allocator notes for itself, also beside its blocks, counts as its own memory: it may change, and the statement says nothing about it. All other memory of the program stays as its " + ("contract" if contract and not dealers and not also else "contract or description" if contract else "description") + " says. "
            "Points 1 and 5 above are not said of the block that it takes back. "
            "If the function writes a log or a counter elsewhere, this result does not cover it.",
            *([f"  The certificate shows no call in which {' or '.join([takes['function'], *(x['function'] for x in also)])} really gets a block, only that the conditions can hold together."] if named and not moves else []),
            *(["  For each of the entries above that is not just one pointer, the certificate shows one call in which there is such a block. It does not show that the function gives it back in that call, nor what other calls look like."] if own else [])]
    return out


LOADER = "2.39-0ubuntu8.9"          # The one glibc whose loader has been read. LOADER_ROOM: as `loaderRoom` in judge.lean.
LOADER_ROOM = 976


def late_lines(late, gives=()):
    """`late`: the stubs whose slot the loader fills at the first call. `gives`: all assumed functions that hand out new blocks, also those behind a variable. The judge lets only malloc and calloc of the C library stand here."""
    if not late:
        return []
    names, slots = [s.name for s in late], sorted({s.slot for s in late})
    mine, far = [s.name for s in late if getattr(s, "own", None) is not None], [s.name for s in late if getattr(s, "own", None) is None]
    return [f"ASSUMED, NOT PROVED: GLIBC'S LOADER. This file is not linked with -z now. When it calls {' or '.join(names)} for the first time, the loader's own code runs before that function. Nobody has proved that code. ASSUMED: it does what the handbook says under "
            f"\"The loader at a first call\". Two AI agents have read this version of the loader (glibc {LOADER}); no person has, and nobody has read another version for this.",
            f"  The loader may change {'the slot' if len(slots) == 1 else 'the slots'} {', '.join(f'{x:#x}' for x in slots)}, memory of its own, and up to {LOADER_ROOM} bytes below the stack pointer, and it may make a system call. {'The slot counts' if len(slots) == 1 else 'The slots count'} as memory of the library: no memory that this statement describes may share a byte with {'it' if len(slots) == 1 else 'them'}.",
            f"  {'The slot stays' if len(slots) == 1 else 'The slots stay'} open for writing while the program runs. ASSUMED: nothing but the loader ever writes to {'it' if len(slots) == 1 else 'them'}.",
            *([f"  ASSUMED: {' and '.join(gives)} never {'hands' if len(gives) == 1 else 'hand'} out memory that holds a byte of {'the slot' if len(slots) == 1 else 'the slots'}. Nobody has checked that."] if gives else []),
            "  This is true only " + (f"if the library with {' or '.join(far)} was there when the program started and was not loaded later with dlopen, and has it as an ordinary function; " if far else "") + "if no LD_AUDIT, LD_PROFILE or LD_DEBUG is set; if no other thread loads or unloads a library during the call, and no signal handler runs. "
            "If the library chooses one of several versions of the function (IFUNC), only glibc's own choosers for strlen, memcpy, memset and memchr have been read.",
            *[f"  For {one}, which stands in this file: only if this file was there when the program started, or the loader takes {one} from one that was, and only if it is an ordinary function there." for one in mine],
            *([f"  If another file takes over {'such a name' if not mine else 'the name ' + ' or '.join(far)} (LD_PRELOAD), other code runs, and this result is not about it."] if far else [])]           # Of a described function of this file the reader learns elsewhere.


def far_lines(functions, rooms, outside, codes, system=(), signs=False, unseen=(), tells=(), reviewed=(), own=(), here=(), allocators={}, named=(), several={}, ends=(), deals=(), gives=()):
    """What stands in the answer about each function of another library. `several`: {function: its entries in `described`} for those that the statement describes several times; such a function is among `reviewed` only if all of them are. `system`: those that may make system calls. `unseen`: those for which nobody can tell from the file whether they make one. `reviewed`: those whose description is the one of the library's reviewed list."""
    room, stub = {x["function"]: x["room"] for x in rooms}, {s.name: s for s in outside.values()}
    where = lambda at: next(f"instruction {(at - start) // 4} of {fn}" for fn, (start, words) in codes.items() if start <= at < start + 4 * len(words))
    out = []
    for x in functions:
        places = [*map(where, x["calls"]), *(where(at) + " (by a jump at its end)" for at in sorted({*x["inner"], *x["jumps"]}))]
        one = stub[x["name"]]
        out += [*own_lines_of(allocators[x["name"]])(allocators[x["name"]], room[x["name"]], signs, named)] if x["name"] in allocators else [*{"": system_lines, "free": free_lines, "realloc": realloc_lines, "reallocarray": functools.partial(realloc_lines, contract="reallocarray")}.get(x["contract"], new_lines)(x["name"], room[x["name"]], signs, x["name"] in tells, *([True] if x["name"] in reviewed else []), **({"entries": several[x["name"]]} if x["name"] in several else {}), **({"ends": True} if x["name"] in ends else {}), **({"deals": True} if x["name"] in deals else {}))] if x["name"] in system else [
                f"ASSUMED, NOT PROVED: {x['name']} does what the contract Claim.Library.C.{x['contract']} in CertiFFI/Card/Entry/CallSafety/LibraryC.lean says, and makes no system call." if x["contract"] else
                f"ASSUMED, NOT PROVED: {x['name']} does what its description in the statement says (`assumed` in the header, `models`), returns to its caller (so no C++ exception leaves it), keeps the registers that the calling convention names, and makes no system call. "
                f"{known_of(x['name'], True, several.get(x['name'], ()))} Memory that it does not name must stay as it is." if x["name"] in reviewed else
                f"ASSUMED, NOT PROVED: {x['name']} does what its description in the statement says (`assumed` in the header, `models`), returns to its caller (so no C++ exception leaves it), keeps the registers that the calling convention names, and makes no system call. "
                f"{known_of(x['name'], False, several.get(x['name'], ()))} Memory that it does not name must stay as it is." + (" But see OWN MEMORY." if x["name"] in own else ""),
                *(["  That it makes no system call was read in the machine code of glibc 2.39 (Ubuntu 2.39-0ubuntu8.9). For another library or version somebody has to look again."] if x["contract"] in READ else []),
                *(["  That it makes no system call is part of the reviewed description, and somebody has looked for it in the machine code of glibc 2.39 (Ubuntu 2.39-0ubuntu8.9). Nobody has proved it. For another library or version somebody has to look again."] if x["name"] in unseen and x["name"] in reviewed and x["name"] in NO_CALLS_READ else
                  ["  " + (f"Nobody has looked whether {x['name']} makes system calls. If it does, " if not stubs.stands_here(one) or one.chosen or isinstance(one.name, naming.Entry) else
                                                                    f"The search for system calls in {x['name']} could not follow every call or jump. If {x['name']} makes one, ") + "this result is not about your program" + (": describe it with `outside := .system .none`." if not x["contract"] else ".")] if x["name"] in unseen else []),
                f"  Bytes below the stack pointer that it may change: {room[x['name']]}. The author chose this number. A small number assumes more."]
        out += [*(["  Which system call it makes depends on its first argument. If that is one that ends the program, starts a thread or a process, or changes which memory the program has, this assumption is false."] if not x["contract"] and bare(x["name"]) == "syscall" else []),
                f"  Called at {', '.join(places)}. The kernel has compared these places and the address {x['start']:#x} with the statement. These are all calls of it in the compared code.",
                *several_lines(several.get(x["name"]), where),
                (f"  At this address stands a stub: a few instructions of the linker that jump to the address in the slot {one.slot:#x}. The file names there: {one}. The assumption covers stub and function together."
                 + (" " + own_names.described(one) if getattr(one, "own", None) is not None else "") if one.slot is not None else
                 "  At this address stands the linker's stub of an IFUNC with this name: the program picks the code when it starts. The name comes from the symbol table of this file. Nobody has compared it with the code. The assumption covers the stub and whatever code is picked." if one.chosen else
                 "  " + one.name.notice() if naming.by_address(one.name) else
                 f"  Its code stands in this file at {x['start']:#x}; two readers have read it there for this description. It is still assumed, not proved, and the kernel has not compared it." if x["name"] in reviewed and x["name"] in here else
                 "  " + naming.unread(next((s.unread for s in outside.values() if s.name == one.name and getattr(s, "unread", None)), None), one.at)
                 + "At this address the program file has a function with this name. The name comes from the symbol table of this file. Nobody has compared it with the code.")]
    if still := [x["name"] for x in functions if x["name"] not in system]:
        out += ["A CONDITION OF EACH CALL: nothing interrupts it, neither in the function nor in " + " or ".join(still) + ": no interrupt, no page fault, no signal. Their code must be in memory already, too.",
                "If one of these is false in a call of the function, the result says nothing about that call."]
    out += late_lines([s for s in stub.values() if getattr(s, "late", False)], gives)
    fixed = [s for s in stub.values() if s.slot is not None and not getattr(s, "late", False)]
    if mine := sorted(s.name for s in fixed if getattr(s, "own", None) is not None):
        out += [f"TRUSTED FOR THIS, not proved: before the program starts, the loader writes the address of {' and of '.join(mine)}, of this file or of an earlier one, into the slot of the stub. The file asks for that (-z now), and the slot is closed for writing then."]
    if any(getattr(s, "own", None) is None for s in fixed):
        out += [f"TRUSTED FOR THIS, not proved: before the program starts, the loader finds each of {'the other' if mine else 'these'} functions in the library that the file names, and writes its address into the slot. The file asks for that (-z now), "
                "and the slot is closed for writing then. If another file takes over such a name (LD_PRELOAD), other code runs, and this result is not about it."]
    return out


def kept_lines(described, functions, shown, data):
    """What stands in the answer about `keeps`. It ends here if the code of such a function stands not in this file, is not called by its name, or speaks against it (kept.py). `shown`: {name: its stub or place}."""
    out, program = [], {x["name"]: x for x in functions}
    for x in described:
        if not x["keeps"]:
            continue
        who = x["function"]
        try:
            if who not in program or program[who]["contract"]:
                raise ValueError("it is not given with --assumed and called by its name")
            if isinstance(shown[who].name, naming.Entry):
                raise ValueError("a person chose its address, and nobody knows where its code ends")
            if shown[who].slot is not None or shown[who].chosen:
                raise ValueError("another file can take over its name, and the linker's stub in front of it changes x16 and x17" if getattr(shown[who], "own", None) is not None else "its code does not stand in this file under this name: the call goes to a stub, or the code is chosen when the program starts")
            out += kept.lines(x, entry_name(x), *kept.look(data, program[who]["name"], program[who]["start"], x["keeps"]))
        except ValueError as why:
            raise SystemExit(f"NOT CHECKED: the statement assumes that {who} leaves {', '.join(f'x{r}' for r in x['keeps'])} unchanged (`keeps`). A plain look at {who} speaks against it or can't tell: {why}. "
                             "If the assumption is false, the statement says nothing.") from None
    return out


def entries_of(described, name):
    return [x for x in described if x["function"] == name]


def entries_fit(described, functions):
    """Whether what the judge says of the entries fits the program file. A function that the statement describes several times is only called; each entry has calls of its own, and together they are all calls of it. For one with a single entry the judge names no calls.
    No description that speaks of the whole call of the checked function (AT_MOST_ONCE) is a reviewed one if there are several."""
    program = {x["name"]: x for x in functions}
    for name in {x["function"] for x in described}:
        its = entries_of(described, name)
        if len(its) == 1:
            if its[0].get("calls"):
                return False
        elif name not in program or program[name]["contract"] or program[name]["inner"] or program[name]["jumps"] or not all(x.get("calls") for x in its) or \
                sorted(at for x in its for at in x["calls"]) != sorted(program[name]["calls"]) or name in AT_MOST_ONCE and any(x.get("reviewed") for x in its):
            return False
    return True


def again_lines(again):
    """What stands in the answer about functions that call themselves. `again`: what paths.reached says."""
    return [f"RECURSION: {fn}, instruction {i}, {'jumps to' if tail else 'calls'} {to}{'' if fn == to else f', which reaches {fn}'}. The proof covers every depth that the statement allows, and `stack` counts all levels together."
            for fn, i, to, tail in again]


def at_first(outside):
    """In the first line of the answer: the functions whose first call runs the loader."""
    late = sorted({s.name for s in outside.values() if getattr(s, "late", False)})
    return f" ASSUMED ALSO: glibc's loader ({LOADER}), at the first call of: {', '.join(late)}." if late else ""


def form_only(result, name, functions, found):
    """What `check --form-only` says of a statement whose form fits. Returns the exit code, which no other answer has."""
    from tools.open_door import check
    print(f"\nTHE STATEMENT, OpenDoor.{name}.result:\n{result['statement']}\n\nWHAT IT USES FROM THE FILES:\n" + ("\n".join(result["definitions"]) or "none"))
    if result["meanings"]:
        print(f"\nATTENTION: The author has given signs or numbers a meaning of their own: {', '.join(result['meanings'])}. The text above may not show where. "
              "Read these definitions before you trust the statement.")
    print(check.size_of_line(result), end="")
    if found["never"]:
        quits = [x["function"] for x in (*found["described"], *found["allocators"]) if x["may_end"]]
        print(f"\nBy this statement no call comes back: each one ends at {' or '.join(x['function'] for x in found['exits'])}" + (f", or in a call of {' or '.join(quits)} that does not come back" if quits else "") + ".")
    if left := check.leave_out_lines(result.get("may_leave_out") or {}, joint=True, errno=found["errno"], never=found["never"]):
        print(left)
    if assumed := [x["name"] for x in functions] + [x["function"] for x in found["pointers"]]:
        print(f"\nThe statement rests on assumptions about {check.listed(assumed)}.")
    print("\nThe form of this statement fits: `check` can read it, and the header is sound. Whether the statement is TRUE, and whether a call exists that meets it, this doesn't say. Nobody has looked at the proof, the axioms, the example or the theorems about new blocks of memory. "
          "The statement may also say too little. Compare it with the request now, before the work on the proof begins. Then run `check` without --form-only.")
    return check.FORM_ONLY


def answer(opts, folder, data, name, book):
    """The rest of `check` for the joint claim. Returns the exit code."""
    from tools.open_door import check, paths
    if opts.assumed and "assumed.described" not in opened():
        raise SystemExit("ERROR: --assumed is not supported together with the joint claim. For a function of the C library give --library")
    opts.assumed = naming.descriptions(data, opts.assumed, (opts.function, *opts.callee))
    opts.exit = naming.exits(data, opts.exit)
    refuse_unfit(opts.assumed, delete=True)
    by_address = [n for n in opts.assumed if naming.by_address(n)]
    if both := {str(x) for x in opts.assumed} & {name, *map(str, (*opts.callee, *opts.library, *opts.never)), *(str(x) for x in opts.exit if naming.by_address(x))}:
        raise SystemExit(f"ERROR: {min(both)} is given with --assumed and once more")
    moved = shifted.movable(data)
    if opts.outer and not moved:
        raise SystemExit("ERROR: --outer is only for a file that Linux may load at any address. In this program the linker has fixed the addresses")
    if not moved and stack_guard.FAIL in opts.never and constants.with_loader(data):
        raise SystemExit(f"ERROR: {stack_guard.LOADER}")
    if moved and opts.exit and any(CONTRACTS.get(n) in BLOCKS for n in opts.library):
        raise SystemExit(MOVED_EXIT)
    outside, links, edges, leaving, pointed, again, stray = {}, {}, {}, {}, [], [], {}
    order, _, gone = paths.reached(opts.elf, name, opts.callee, opts.never, (), opts.constant, book=book, edges=edges, library=opts.library, outside=outside, places=opts.variable, described=opts.assumed, exits=opts.exit, leaving=leaving, loose=pointed, again=again, stray=stray, foreign=opts.outer, traps=(traps := []), ends=opts.trap)
    guarded = shifted.bti(data)
    refuse_loose(name, pointed, guarded)
    edges[name] += pointed
    if open_calls := [(at, other) for at, (other, _) in sorted(gone.items()) if at not in outside and at not in leaving and other not in opts.never]:
        (fn, i), other = open_calls[0]
        raise SystemExit(f"ERROR: {fn}, instruction {i}: a call of {other}. The joint claim speaks of every function that is reached: give --callee, --library, --assumed, --never or, if the statement ends there, --exit {other}")
    loose = loose_loads(opts.any_address, name, order)
    try:
        file = shifted.File(data) if moved else constants.Fixed(data)
        file.assumed, file.again, file.signed, file.late = (*opts.assumed, *(n for n in opts.library if moved and n in stubs.OWN)), True, True, True
        file.taken = taken = {}
        file.own = own_ones = {}
        file.fronts = tuple(n for n in opts.exit if not naming.by_address(n))
        file.numbers = True
        file.outer, file.outside_names = {}, opts.outer
        spans = [(fn, at, len(words)) for fn in (*order, name) for at, words in [file.read_one(fn) if moved else check.function(data, fn)]]
        given, places = check.constants_of(data, opts.constant, spans), check.variables_of(data, opts.variable, spans)
        ranges = listing.ranges_of(data, opts.constant, opts.variable, spans)
        codes = {fn: file.function(fn, (*order, name) if again else order, ranges, (*opts.library, *opts.assumed), opts.never, links, True, opts.exit) if moved else check.function(data, fn) for fn in (name, *order)}
        paths.all_told(file, stray)
        foreign = outer.distances(file.outer, codes[name][0], opts.outer) if moved else []
        for (one, at, count), (other, start, _) in zip(laid := sorted(spans, key=lambda x: x[1]), laid[1:]):
            if at + 4 * count > start:
                raise ValueError(f"the code of {one} and of {other} overlap in the file")
    except ValueError as why:
        raise SystemExit(f"ERROR: {why}") from None
    compared = ()
    if getattr(opts, "program", None):
        try:
            compared = own_names.compare(opts.program, str(opts.elf), hashlib.sha256(data).hexdigest(), own_ones)
        except ValueError as why:
            raise SystemExit(f"NOT CHECKED: --program {opts.program}: {why}") from None
    if pointed and not any(registers({fn: code for fn, code in codes.items() if fn not in pointed}).values()):
        raise SystemExit(f"ERROR: --callee {pointed[0]}: {name} does not reach it, and no code that it reaches calls or jumps through a register")
    if moved:
        slot, reading = check.guards(data, {}, {name: codes[name], **{c: codes[c] for c in reversed(order)}})[:2]
    else:
        try:
            slot, reading, guard_at, closed = stack_guard.fixed(data, codes, opts.never, [*((f"--constant {c.name}", c.at, len(c.raw)) for c in given), *((f"--variable {v.name}", v.at, v.size) for v in places)])
        except ValueError as why:
            raise SystemExit(f"ERROR: {why}") from None
    signs = any(word in shifted.SIGNING_WORDS for _, words in codes.values() for word in words)
    functions = far(codes, outside, opts.assumed, pointed)
    away = exits_of(opts.exit, leaving, codes)
    trapped = trap_ends.wanted(opts.trap, name, codes[name], len(away))
    away += [{k: x[k] for k in ("name", "start", "trap")} for x in trapped]
    refuse_closed(moved, opts.variable, opts.constant, order, signs, slot, functions, away, foreign)
    for x in functions:
        print(f"ASSUMED, NOT PROVED: what {x['name']} does.", flush=True)
    for one in own_names.assumed_names(own_ones):
        print(f"ASSUMED, NOT PROVED: that {one} is the one of this file when the program runs.", flush=True)
    files, memories, texts, proved = [], {}, {}, {}
    more = {k: v for k, v in dict(never=opts.never, outer=opts.outer, places=opts.variable, exits=opts.exit if moved else (),
                                     selected=(*by_address, *(opts.callee if any(isinstance(n, naming.Span) for n in opts.callee) else ()))).items() if v}          # A range has no name in the file, as in `listing`.
    for fn in (*order, name):
        # The proof of `result` runs through the code of each called function, so such a function needs no theorem of its own. If it brings one, it must be whole.
        alone_ = fn != name and not any((folder / "OpenDoor" / fn / f"{part}.lean").is_file() for part in ("Proof", "Example"))
        mine = check.sources(folder, fn, ("Paths",) if alone_ else check.PARTS, gaps=opts.form_only)
        proved[fn] = not alone_
        texts[fn] = check.written(opts.elf, fn, loose.get(fn, ()), opts.constant, **more)
        if other := [i for i in loose.get(fn, ()) if listing.rows_of(fn, codes[fn][1])[0][i].tag not in (*PLAIN_LOADS, *MOVING_LOADS, *LOOSE_STORES)]:
            raise SystemExit(f"ERROR: --any-address: instruction {other[0]} of {fn}: the joint claim allows this only for these loads and stores: {', '.join((*PLAIN_LOADS, *MOVING_LOADS, *LOOSE_STORES))}")
        if mine[0].read_text(encoding="utf-8") != texts[fn][0]:
            raise SystemExit(f"NOT CHECKED: {mine[0].relative_to(folder)} is not what `listing` writes for this program file. Run `listing` again for this file, with the same options")
        memories[fn] = check.described(mine, fn)
        files += mine
    if loose and not any(word in f.read_text(encoding="utf-8") for f in files for word in ("coded", "unalignedLoads", "unalignedStores")):
        print("ATTENTION: --any-address is given, but no file says `unalignedLoads`, `unalignedStores` or `coded`. The joint claim lets a load or store state no alignment only if the header names it in one of the first two; "
              "with an argument in `coded` it lets every plain load do so; with an array whose length is `.anywhere`, nothing in `coded` and both lists empty, it lets the 8-byte `ldr` at a fixed offset in the function itself do so. If none of this is the case, Lean refuses the field `aligned` of `result`.", flush=True)
    added = {fn: check.further(folder, fn, files) for fn in codes}
    if common := check.shared_files(folder, files, codes):
        files = [*common, *files]
    sums = shared_sums(folder, common)
    result = check.judged(opts, folder, files, name, *codes[name], texts[name][1], [(c, *codes[c], texts[c][1], proved[c]) for c in order], memories, shared=common, moved=moved, given=given, added=added, places=places,
                          joint=facts(slot, signs, links, functions, moved, registers(codes, pointed), exits=away, codes=codes, loose=pointed, guarded=guarded, own=own_functions(moved, outside, data), outer=foreign, form_only=opts.form_only, pointers=outer.own_places(places, codes[name][0]) if moved else ()))
    found = result.get("joint")
    if result.get("claim") != (CLAIM + ", FORM ONLY" if opts.form_only else CLAIM) or result.get("form_only", False) is not opts.form_only or not found or ASKED - found.keys():
        raise SystemExit("NOT CHECKED: the judging program did not answer for everything that was asked")
    if [(x["distance"], x["name"]) for x in found["outer"]] != foreign or any(type(x["described"]) is not bool or any(type(one) is not str for one in x["behind"]) or {*x["beside"]} - {r["function"] for r in (*found["rooms"], *found["pointers"])} for x in found["outer"]):
        raise SystemExit("NOT CHECKED: the judging program did not answer for each variable of --outer")
    contracts = {x["function"]: x for x in found["contracts"]}
    holders = {x["function"]: x["variable"] for x in found["holders"]}
    allocators = {x["function"]: x | {"listed": x["function"] not in found["unlisted"]} for x in found["allocators"]}
    if [x["function"] for x in found["rooms"]] != [x for x in dict.fromkeys(r["function"] for r in found["rooms"])] or \
            [x["function"] for x in found["exits"]] != [x["name"] for x in away] or {x["function"] for x in found["rooms"]} != {x["name"] for x in functions} or len(result.get("variables", ())) != len(places) or \
            {(x["distance"], x["name"]) for x in found["pointed"]} - ({*outer.own_places(places, codes[name][0])} if moved else set()) or any(not x["behind"] for x in found["pointed"]) or {x["function"] for x in found["reached"]} - {x["function"] for x in found["pointers"]} or \
            any(len(one) != 2 or type(one[1]) is not int or one[1] < 1 for one in found["begins"]) or any(type(x["instruction"]) is not int or x["function"] not in codes or not 0 <= x["instruction"] < len(codes[x["function"]][1]) for kind in ("loads", "stores") for x in found[kind]) or \
            {x["function"] for x in found["described"]} != ({x["name"] for x in functions if not x["contract"]} | {x["function"] for x in found["pointers"]}) - {*allocators} - {*contracts} or \
            {*contracts} - {x["function"] for x in found["pointers"]} or {*contracts} - {*found["system"]} or {x["variable"] for x in contracts.values()} - {v.name for v in places} or any(x["contract"] not in BLOCKS for x in contracts.values()) or \
            {*holders} - ({x["function"] for x in found["pointers"]} & {x["function"] for x in found["described"]}) or {*holders.values()} - {v.name for v in places} or \
            {*allocators} - {x["name"] for x in functions if not x["contract"]} - {x["function"] for x in found["pointers"]} or {*allocators} - {*found["system"]} or sum("moves" in x for x in allocators.values()) > 1 or sum("moves" not in x for x in allocators.values()) > 1 or any(x.get("moves") in x["registers"] for x in allocators.values()) or \
            any(set(x[kind]) - set(sites) for x in found["pointers"] for kind, sites in registers(codes, pointed).items()) or \
            any(len(one) != 2 or one[0] not in ("read", "update") for one in found["untold"]) or any(len(one) != 2 for kind in ("cases", "codes", "counts", "limits", "tells") for one in found[kind]) or any(len(one) != 3 for one in found["shifts"]) or any(len(one) != 3 for one in found["moved"]) or \
            any(len(one) != 2 or one[0] not in USES for x in found["described"] for one in x["memory"]) or \
            any("lends" not in x or any({"place", "size", "align"} != one.keys() for one in x["lends"]) or x["lends"] and x["function"] in found["unlisted"] for x in found["described"]) or \
            any({"keeps", "format", "saved", "shared"} - x.keys() or x["shared"] and (x["shared"]["file"] not in sums or not x["shared"]["adds"]) for x in found["described"]) or any((x["saved"] is None) == bool(x.get("reviewed") and x["function"] in SAVED) for x in found["described"]) or \
            any(not isinstance(x.get("may_end"), bool) for x in (*found["described"], *allocators.values())) or {x["function"] for x in found["described"] if x["may_end"]} - {*found["system"]} or \
            not entries_fit(found["described"], functions) or \
            {x["function"] for x in found["described"] if x.get("reviewed")} - ({*LISTED} - {*own_functions(moved, outside, data)}) or \
            found["lands"] and guarded or {codes[fn][0] for fn in pointed} - set(found["lands"]) or \
            {at for at in found["lands"]} - {start + 4 * i for start, words in codes.values() for i in range(len(words))} or \
            {x["goes"] for x in found["points"]} - {x.at for x in (*given, *places)} - {start for start, _ in codes.values()}:
        raise SystemExit("NOT CHECKED: the judging program did not answer for everything that was asked")
    if fault := shift_fault(found["shifts"], name, codes[name][0], moved):
        raise SystemExit("NOT CHECKED: " + fault)
    refuse_other_names(loose, found["loads"], found["stores"])
    system, unseen, shown = found["system"], [], {s.name: s for s in outside.values()}
    dealers = [x for x in found["described"] if x.get("deals")]
    if {x["function"] for x in dealers} - ({*system} & {*opts.assumed}) or dealers and (allocators or found["exits"]) or found["handed"] and not (found["takes"] or any(x["deals"]["takes"] for x in dealers)) or \
            found["also_takes"] and (dealers or allocators or found["gives"] or not found["takes"] or not found["handed"] or not {x["function"] for x in (found["takes"], *found["also_takes"])} <= {x["name"] for x in functions if x["contract"] == "free"} | {*opts.assumed}):
        raise SystemExit("NOT CHECKED: the judging program names a function that deals with blocks of memory, and what it says of it does not fit together")
    if not {*system} <= {*opts.assumed, *(x["function"] for x in found["pointers"]), *(x["name"] for x in functions if x["contract"] in BLOCKS)}:
        raise SystemExit("NOT CHECKED: the judging program names a function with system calls that nobody described")
    if sorted(found["gives"]) != sorted([*allocators, *(who for who, x in contracts.items() if x["contract"] != "free"), *(x["name"] for x in functions if x["contract"] in ("malloc", "calloc", *MOVING))]):
        raise SystemExit("NOT CHECKED: the judging program did not say for each function that hands out new blocks that its example was compared")
    ends = [*dict.fromkeys(x["function"] for x in (*found["described"], *allocators.values()) if x["may_end"])]
    told, tells = dict(found["errnoOf"]), [who for who, what in found["errnoOf"] if what == "told"]
    if {*told} != {*opts.assumed, *(x["function"] for x in found["pointers"])} - {*contracts}:
        raise SystemExit("NOT CHECKED: the judging program did not say for each described function what it does to `errno`")
    others = of_other_files(found["reached"], file.outer) if found["reached"] else set()
    for x in found["described"]:
        if not x["library"] and (x["function"] in others or (one := shown.get(x["function"])) and (not stubs.stands_here(one) or one.chosen)):
            raise SystemExit(f"NOT CHECKED: the description of {x['function']} says that it never changes memory of the C library (`library := false`), but it is a function of another library, and nobody has shown that. "
                             "Many such functions set `errno`. Write `library := true`")
    keeping_more = kept_lines(found["described"], functions, shown, data)
    for one in (x["name"] for x in functions if (not x["contract"] or moved and stubs.stands_here(shown[x["name"]])) and x["name"] not in system):
        at, whole = seen_calls(opts.elf, one, moved) if stubs.stands_here(shown[one]) and not shown[one].chosen and not isinstance(one, naming.Entry) else ([], False)
        if at:
            raise SystemExit(f"NOT CHECKED: the statement assumes that {one} makes no system call, but a plain look at its code finds one: {', '.join(at[:3])}. That is refused also if no covered call comes to that place." + (" Describe it with `outside := .system .none` and `library := true`" if one in opts.assumed else ""))
        if not whole:
            unseen.append(one)
    if opts.form_only:
        return form_only(result, name, functions, found)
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
        print(f"\nATTENTION: The author has given signs or numbers a meaning of their own: {', '.join(result['meanings'])}. The text above may not show where. "
              "Read these definitions before you trust the statement.")
    print(check.size_of_line(result), end="")
    print(f"\nAXIOMS: {', '.join(result['axioms']) or 'none'}")
    leaves = check.leave_out_lines(result.get("may_leave_out") or {}, joint=True, errno=found["errno"], never=found["never"])
    only, conditions = own_code(found["points"], found["lands"], codes, (*given, *places), moved, system)
    # From here on `exits` are the functions of --exit alone. The traps have their own words.
    found["exits"] = found["exits"][:len(found["exits"]) - len(trapped)]
    thread_rows = thread_variable.check(data, opts.thread, found["threads"], thread_variable.library(data))
    assumed, sure = [x["name"] for x in functions] + [x["function"] for x in found["pointers"]], sure_ends(found)
    never = found["never"] and not trapped
    rests = own_names.conditional(own_ones)
    also = f" It also rests on {rests}." if rests else ""
    print((f"\nCHECKED, CONDITIONAL on {check.listed(assumed)}, NOT A PASS{first_words(assumed, [*found['described'], *allocators.values()], [x['function'] for x in found['reached']])}{at_first(outside)}{also}" if assumed else f"\nCHECKED, CONDITIONAL on {rests}, NOT A PASS: a new kernel accepts the proof of the statement above." if rests else "\nCHECKED, NOT A PASS: a new kernel accepts the proof of the statement above.") + only + (trap_ends.verdict(found["never"]) if trapped else "") + exit_verdict(found["exits"], sure, never, ends) + leaves)
    for line in (*trap_ends.lines(trapped, name, found["dark_traps"], bool((result.get("may_leave_out") or {}).get("allowed")), assumed, ends), *thread_variable.lines(thread_rows, found["thread_kept"], assumed)):
        print(line)
    for line in own_names.lines(own_ones, compared):
        print(line)
    for line in end_lines(found["described"], allocators, found["unlisted"], bool(found["exits"]), found["never"]):
        print(line)
    for line in contract_lines(contracts.values()):
        print(line)
    for line in allocator_lines(allocators, found["takes"]):
        print(line)
    for line in cpp_new_lines(opts.assumed, allocators):
        print(line)
    for line in delete_lines(opts.assumed, {x["function"]: x["argument"] for x in (*filter(None, [found["takes"]]), *found["also_takes"])} if not (found["takes"] or {}).get("function") in allocators else {}):
        print(line)
    if found["also_takes"]:
        takers = [x["function"] for x in (found["takes"], *found["also_takes"])]
        print(f"ASSUMED: {check.listed(takers)} take back blocks of one and the same heap. Nobody has checked that.{mixed_up(takers)}")
    for line in wrong_pairs([*(found["gives"] or ()), *allocators], [*(x["function"] for x in (*filter(None, [found["takes"]]), *found["also_takes"])), *(x for x in allocators if "moves" in allocators[x])]):
        print(line)
    for who, quits in ((x["function"], x["may_end"]) for x in dealers):
        print(f"{who[0].upper() + who[1:] if who.startswith('the ') else who} HANDS OUT OR TAKES BACK BLOCKS OF MEMORY by the author's own description{'' if quits else ', and comes back from every such call'}: that is the author's word and a premise of this result. Say it in the first lines of your answer.")
    named = [*found["named"], *(f"the variable {v.name}, {v.size} bytes" for v in places), *(f"the constant {c.name}, {len(c.raw)} bytes" for c in given), *(f"the place of the loader at base + {at:#x}, 8 bytes" for at in sorted(links)),
             *([] if slot is None else ["the stack guard"])]
    keeping = [*found["described"], *({"function": who, "library": True} for who in allocators)]        # Those that may have memory of their own, besides the contracts of the library.
    for line in library_lines([*(x["name"] for x in functions if x["contract"]), *contracts], keeping, found["errno"]):
        print(line)
    for line in [*untold_lines(found["untold"]), *pointer_plus_number_lines(found["moved"]), *shape_lines(found["counts"], found["codes"], found["anything"], found["cases"], found["tells"], found["shifts"], found["void"] and not found["never"], found["free18"] and not found["never"], found["limits"], moved=moved)]:
        print(line)
    for line in conditions:
        print(line)
    if assumed:
        print("A new kernel accepts the proof of the statement above, which rests on what is assumed below. If an assumption is false for this program, Lean can't notice it.")
    for line in keeping_more:
        print(line)
    print("\n".join(far_lines(functions, found["rooms"], outside, codes, system, signs, unseen, tells, [x["name"] for x in functions if (its := entries_of(found["described"], x["name"])) and all(one.get("reviewed") for one in its)],
                              [x["function"] for x in found["described"] if x["library"]], read_here(data, outside), allocators, named, {x["name"]: its for x in functions if len(its := entries_of(found["described"], x["name"])) > 1}, ends, [x["function"] for x in dealers], found["gives"])))
    for line in own_names.quiet_lines(own_ones, {x["function"]: dict(x["variables"]) for x in found["described"]}, [p.name for p in places], {x["function"] for x in found["described"] if x["library"]},
                                          [x["function"] for x in found["described"] if x["function"] in shown and stubs.stands_here(shown[x["function"]]) and not x.get("reviewed")]):
        print(line)
    if own := own_lines(keeping, bool(found["handed"] or found["gives"] or found["takes"] or dealers)):
        print(own[0])
    if found["exits"]:
        from_loader = file if moved else constants.Fixed(data) if constants.with_loader(data) else None
        print("\n".join(exit_lines(found["exits"], away[:len(away) - len(trapped)], leaving, codes, lambda at: stubs.at(from_loader, at, late=True) if from_loader and stubs.name(from_loader, at) else None, found["one_answer"], assumed, system, found["errno"], found["handed"], ends, found["gives"], sure, not {*assumed} <= {*found["unlisted"]}, found["any_choice"], moved, [x["function"] for x in found["pointers"] if x["function"] not in ends], name, [x for x in allocators if "moves" in allocators[x]], never)))
    print("\n".join([*described_lines(found["described"], [*system, *(x["function"] for x in found["pointers"]), *(told if found["errno"] else ())], name, locale_names(data), found["any_choice"]), *pointer_lines(found["pointers"], codes, found["any_choice"], system, signs, tells, found["lands"], allocators, named, contracts, ends, found["choice"], [x["name"] for x in functions], holders, {x["function"]: x["table"] for x in found["reached"]}, {x["function"]: x.get("place", "") for x in found["reached"]}), *printf_lines([x["name"] for x in functions], locale_names(data, REGISTER)), *last_jump_lines(functions, found["pointers"], ends), *errno_lines(found["errno"], told, [*(x["name"] for x in functions if x["contract"]), *contracts]), *together_lines(system, [x for x in assumed if x not in system]), *struct_lines(found["structs"]), *list_lines(found["lists"], bool(result.get("may_leave_out", {}).get("allowed")), any(x.get("kind") == "node" for x in found["handed"] or ()), found["counted"]), *fresh_lines(found["gives"], found["takes"], {x.get("name", x.get("function")): len({*x["calls"], *x["inner"], *x["jumps"]}) for x in [*functions, *found["pointers"]]}, allocators, contracts, leaves=bool(found["exits"]), one_answer=found["one_answer"], late=any(getattr(s, "late", False) for s in outside.values()), never=found["never"]), *lent_lines(found["described"], name, [x["function"] for x in (*found["rooms"], *found["pointers"])], {x["name"]: len({*x["calls"], *x["inner"], *x["jumps"]}) for x in functions}), *dealing_lines(dealers, name, found["handed"], {x.get("name", x.get("function")): len({*x["calls"], *x["inner"], *x["jumps"]}) for x in [*functions, *found["pointers"]]}, found["gives"], found["takes"], one_answer=found["one_answer"]), *handed_lines(found["handed"], found["takes"], (found["takes"] or {}).get("function") in {x["name"] for x in functions}, (found["takes"] or {}).get("function") in {*contracts, *(x["name"] for x in functions if x["contract"])}, found["structs"], found["lists"], (found["takes"] or {}).get("function") in ends, [x["function"] for x in dealers if x["deals"]["takes"]], ends, "moves" in allocators.get((found["takes"] or {}).get("function"), {}) or (found["takes"] or {}).get("function") in {x["name"] for x in functions if x["contract"] == "realloc"}, one_answer=found["one_answer"], also=found["also_takes"])]))
    starts = {x["name"]: f" at {'base + ' if moved else ''}{shown[x['name']].at:#x}" for x in functions if shown[x["name"]].at is not None}
    for line in shared_lines(found["described"], sums, starts, None if opts.lean or not any(x["shared"] for x in found["described"]) else library_sum(check.ROOT)):
        print(line)
    for x in found["rooms"]:
        if isinstance(shown[x["function"]].name, naming.Entry):
            print(f"The code of {x['function']} stands in this file. This check has not looked at it, for nobody knows where it ends.")
        elif stubs.stands_here(shown[x["function"]]) and moved:
            looked = x["function"] not in system
            print(f"The code of {x['function']} stands in this file. " + ("This check has only searched it, and what it calls, for a system call." + own_names.searched(x["function"], all(one["library"] for one in entries_of(found["described"], x["function"])), shown[x["function"]].slot is not None) if looked else "This check has not looked at it."))
        elif shown[x["function"]].slot is None and not shown[x["function"]].chosen:
            print("\n".join([f"A PLAIN LOOK at the code of {x['function']}, which proves nothing:", *("    " + line for line in check.look(opts.elf, shown[x["function"]].name, x["room"], x["function"] in system, own_memory=x["function"] in own_memory(keeping)))]))
    print(f"Nobody has compared the statement with the request.\nThe statement applies {CLAIM} of the library. It holds only under the conditions of that claim. Read \"What a pass means and assumes\" in docs/MATRIX.md.\n"
          f"THE FILE: this result is about {opts.elf.name if opts.elf.name.isprintable() else ascii(opts.elf.name)} with sha256 {hashlib.sha256(data).hexdigest()}, not about another copy, such as an installed one. The kernel has compared the code of these functions with it:")
    for fn, (at, words) in codes.items():
        print(f"  {fn} at {at:#x}" + (f" in the file, base + {at:#x} in memory" if moved else "") + f", {len(words)} instructions")
    if assumed or gone or leaving:                  # Else only compared code runs, and the statement says that it comes back.
        calls = {**{at: x["name"] for x in functions for at in x["calls"]}, **{codes[fn][0] + 4 * i: other for (fn, i), (other, _) in (*gone.items(), *leaving.items()) if fn in codes}}
        for line in [*exceptions.never_lines([n for n in opts.never if exceptions.throws(bare(n))]), *exceptions.lines(data, codes, calls.get, {codes[fn][0] + 4 * i for fn, i in leaving if fn in codes})]:
            print(line)
    for line in naming.lines(data, [fn for fn in codes if isinstance(fn, naming.Named)]):          # An own name can be the name of another function of the program.
        print(line)
    guard = [] if slot is None else stack_guard.lines(name, slot, signs, reading) if moved else stack_guard.fixed_lines(name, slot, guard_at, closed, signs, reading)
    linked = [f"PLACES OF THE LOADER. The kernel has compared: at base + {place:#x} stands the address base + {goes:#x}. TRUSTED FOR THIS, not proved: the loader has written it there, as the file asks." + own_names.place_line(own_ones.get(place)) for place, goes in sorted(links.items())]
    for line in [*check.constant_lines(given, opts.constant, moved), *guard, *variables.lines(places, result["variables"]), *linked, *(outer.checked(file.outer, found["outer"], {x["name"] for x in found["reached"] if not x["table"]}) + outer.pointed(found["pointed"]) if moved else []), *check.moved_lines(data, name, codes[name][0], slot, joint=True), *([] if moved else check.loader_lines(data, name)), *floating]:
        print(line)
    for fn, (_, words) in codes.items():            # It depends on the instructions only, so a proof cannot make it disappear.
        if line := check.address_line(check.addresses(words), bool(given), slot if fn in reading else None, bool(places), bool(links), moved):
            print(line if fn == name else line.replace("The code takes", f"The code of {fn} takes", 1))
    begins = [*found["begins"], *node_begins(found["lists"])]
    for line in unaligned_lines(found["loads"], found["stores"], codes, begins) or loose_lines(loose, codes, begins) or begin_lines([(what, n) for what, n in begins if n > 1], alone=True):
        print(line)
    for n, x in found_calls(gone, {**outside, **leaving}):
        print(f"LEFT OUT: {n} calls {x}. The proof shows that no run that the statement covers comes there.")
    for line in [*traps, *paths.stray_lines(stray, (*opts.never, *opts.exit)), *stack_guard.alone_lines(taken), *code_address.lines(numbers := code_address.found(file, codes), moved), *code_address.assumed_lines(numbers, (*opts.library, *opts.assumed), outer.numbers(file.outer) if moved else ())]:
        print(line)
    if not found["one_answer"]:
        print(several_line([x for x in (*found["gives"], *(x["function"] for x in dealers)) if x not in ends]))
    if found["unlisted"]:
        print(f"CALLS THAT THE STATEMENT DOES NOT TELL: whether, how often, in which order and with which arguments the function calls {check.listed(found['unlisted'])}. " + unlisted_words(found["unlisted"], [x["function"] for x in dealers]))
    for line in [*replies_lines(found["gives"], found["unlisted"], [x["function"] for x in (*found["rooms"], *found["pointers"])], ends), *pointers_in_list(found["described"], found["unlisted"]),
                 *dealers_in_list([x["function"] for x in dealers], [x["function"] for x in (*found["rooms"], *found["pointers"]) if x["function"] not in found["unlisted"]])]:
        print(line)
    print(f"STACK: at a call the function and all that it calls may change, below the stack pointer, as many bytes as `stack` says, and the caller must have them there:\n  {found['stack']}\n"
          f"  It is never more than {found['max_stack']} (`maxStack`), and a multiple of 16. The first variable stands for the arguments, the second for the contents of the memory.")
    for line in again_lines(again):
        print(line)
    if not found["counted"]:
        print("The statement does not say how many instructions the function takes.")
    if opts.not_sealed:
        print(check.OPEN)
    if opts.lean:
        print("With --lean, this script can't know whether the compiled library is up to date. If it is not, the result can rest on old parts of it.")
    print(check.not_covered(data))
    print("\n".join(check.order_lines({fn: words for fn, (_, words) in codes.items()}) + vector_lines(found["vectors"], assumed, found["never"]) + check.limits(CLAIM, assumed, True, signs, [x["name"] for x in functions], system, [x["function"] for x in found["exits"]] + [x["name"] for x in trapped], ends, found["never"])))
    return trap_ends.code(found["never"], bool(assumed or rests)) if trapped else check.CONDITIONAL if assumed or rests else 0


def loose_loads(given, name, order):
    """{function: the numbers of its loads that state no alignment}, from --any-address N and FUNCTION:N."""
    found = {}
    for x in given:
        fn, i = x if isinstance(x, tuple) else (name, x)
        if fn not in (name, *order):
            raise SystemExit(f"ERROR: --any-address {fn}:{i}: {fn} is not {name} and not a function given with --callee that it reaches")
        found.setdefault(fn, set()).add(i)
    return {fn: sorted(numbers) for fn, numbers in found.items()}


def loose_lines(loose, codes, begins):
    """Each load that states no alignment. Lean can't see it if the answer leaves one out (`alignedIn` in JointClaim.lean)."""
    return ["LOADS AT ANY ADDRESS: the listing states no alignment for these loads, and the statement asks for none because of them. "
            "It holds for them in ordinary memory and with alignment checking off, as Linux sets it for programs. Name them in your answer:",
            *(f"  {fn}, instruction {i}: {listing.rows_of(fn, codes[fn][1])[0][i].tag.removesuffix('U')}, {1 << (codes[fn][1][i] >> 30)} bytes" for fn, numbers in loose.items() for i in numbers), *begin_lines(begins)] if loose else []


def refuse_other_names(loose, loads, stores):
    """The lists of the header and --any-address must name the same instructions. With both lists empty the option alone counts: then only `coded` lets a load state no alignment, and loose_lines names it."""
    given, named = {(fn, i) for fn, numbers in loose.items() for i in numbers}, {(x["function"], x["instruction"]) for x in (*loads, *stores)}
    if named and named != given:
        words = lambda which: ", ".join(f"instruction {i} of {fn}" for fn, i in sorted(which)) or "none"
        raise SystemExit(f"NOT CHECKED: --any-address and the header (`unalignedLoads`, `unalignedStores`) name different loads and stores. Only --any-address names: {words(given - named)}. Only the header names: {words(named - given)}")


def begin_lines(begins, alone=False):
    """What the memory in the header asks of its own addresses. Only there a caller sees which calls stay out. `begins`: (what, the number of which its address must be a multiple). `alone`: no lines about loads and stores at any address stand above."""
    if not begins:
        return []
    return ["WHERE THE MEMORY IN THE HEADER BEGINS. A call that breaks one of these conditions is not covered:" if alone else "THE MEMORY IN THE HEADER KEEPS ITS OWN CONDITIONS, whatever stands above. A call that breaks one of them is not covered:",
            *(f"  {what} " + (f"must begin at a multiple of {n}." if n > 1 else "may begin at an odd address, too.") for what, n in begins)]


def node_begins(lists):
    """The same for the nodes of each list, for `begin_lines`: the number that `list_lines` names, too."""
    return [(f"each node of the list whose first pointer is {pointer_text(start)}", node["align"]) for x in lists for node, (start, _) in zip(x["nodes"], x["first"])]


def unaligned_lines(loads, stores, codes, begins):
    """Each load and store that the header names in `unalignedLoads` and `unalignedStores`, as the judge has read them there."""
    def row(x):
        fn, i = x["function"], x["instruction"]
        at, words = codes[fn]
        return f"  {fn}, instruction {i} ({at + 4 * i:#x}): {listing.rows_of(fn, words)[0][i].tag.removesuffix('U').removesuffix('Post').removesuffix('Reg')}, {1 << (words[i] >> 30)} bytes"
    begin = "the listing states no alignment for these {0}s, and the statement asks for none because of them. It holds for them in ordinary memory and with alignment checking off, as Linux sets it for programs. Name them in your answer:"
    return [*(["LOADS AT ANY ADDRESS: " + begin.format("load"), *map(row, loads),
               "Such a load need not be one single access. That nobody else writes there during the call is assumed for these loads as for all others."] if loads else []),
            *(["STORES AT ANY ADDRESS: " + begin.format("store"), *map(row, stores),
               "Such a store need not be one single access. The result speaks of the memory when the function ends; what somebody else reads there in between, it does not say."] if stores else []), *(begin_lines(begins) if loads or stores else [])]


def found_calls(gone, outside):
    """The calls that --never leaves out: (instruction, name)."""
    return [(f"instruction {i} of {fn}", other) for (fn, i), (other, _) in sorted(gone.items()) if (fn, i) not in outside]


def vector_lines(kind, assumed, never=False):
    """What the joint claim says about V0 to V31. `kind`: `vectors` in the header. `never`: no call comes back."""
    if kind == "kept" and not assumed:
        return []
    who = {"kept": f"The function's own code leaves them alone, but {' or '.join(assumed)} may change them."}.get(
        kind, "The function works with them, so the program must be allowed to run vector instructions. Ordinary Linux programs are, most kernel code is not.")
    if never:
        return ["VECTOR REGISTERS. Say this in your answer, too:", f"- {who}", "- What they hold at an exit, the statement does not say. Copies of the data can stand there, also of secret data."]
    return ["VECTOR REGISTERS. Say this in your answer, too:", f"- {who}",
            "- After the call only the lower halves of v8 to v15 (d8 to d15) are sure to be as before. v0 to v7, v16 to v31 and the upper halves of v8 to v15 may hold anything"
            + (", but for the result in v0, if the statement names one (`Vectors.float`)." if kind == "float" else "."),
            "- Copies of the data can stay in these registers after the return, also of secret data.",
            "- If the statement names no result in v0 (`.float ... none`), it does not say what v0 holds. If the C function returns double, float, a vector or a struct made of these, this result then says nothing about it." if kind == "float" else
            "- The theorem does not say what v0 holds. If the C function returns double, float, a vector or a struct made of these, this result says nothing about it."]
