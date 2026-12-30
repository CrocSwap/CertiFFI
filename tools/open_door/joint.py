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
import struct

from tools.open_door import constants, fpcr, listing, shifted, stack_guard, stubs, variables

CLAIM = "CertiFFI.Card.Entry.CallSafety.Claim.Joint.CertifiedJoint"
CONTRACTS = {"strlen": "strlen", "strcmp": "strcmp", "strchr": "strchr", "memcmp": "memcmp", "memmove": "memmove", "memcpy": "memcpy", "memset": "memset",
             "__errno_location": "errnoLocation", "free": "free", "malloc": "malloc", "calloc": "calloc"}             # The function as the loader looks for it, and its name in `Known`.

BLOCKS = ("free", "malloc", "calloc")                             # Contracts of the library for functions that may make system calls.
PLAIN_LOADS = ("ldrU", "ldrhU", "ldrshU", "ldrswU", "ldur", "ldurh", "ldursh", "ldursw")          # `plainLoad` in JointClaim.lean.
READ = ("strlen", "strcmp", "strchr", "memcmp")               # Somebody has read their machine code in one version of the library.


# Functions that no description in the joint claim fits, by name: (why, what to do, names as `bare` gives them).
UNFIT = (
    ("it does not come back to its caller", "If no covered run comes to this call, give it with --never. If the statement ends there, give it with --exit, in a program with fixed addresses", {"execve", "execv", "execl", "execlp", "execle", "execvp", "execvpe", "execveat", "fexecve", "exit", "Exit", "abort",
     "quick_exit", "pthread_exit", "thrd_exit", "assert_fail", "assert_perror_fail", "stack_chk_fail", "chk_fail", "fortify_fail", "err", "errx", "verr", "verrx"}),
    ("it can come back twice, or somewhere else", "The claim has no form for that", {"fork", "vfork", "clone", "clone3", "setjmp", "sigsetjmp", "longjmp", "siglongjmp", "longjmp_chk", "setcontext", "makecontext", "swapcontext", "daemon", "forkpty"}),
    ("it starts a second thread, and the claim covers no other thread that changes memory", "The claim has no form for that", {"pthread_create", "thrd_create"}),
    ("it changes which memory the program has, or what may be done with it", "The assumption says that memory which could be used before can still be used", {"mmap", "munmap", "mremap", "mprotect", "pkey_mprotect", "brk", "sbrk", "shmat", "shmdt", "madvise", "dlclose"}),
    ("it takes back a block of memory", "The library has a contract for it: give --library free", {"free"}),
    ("it hands out a new block of memory", "The library has a contract for it: give --library malloc or --library calloc", {"malloc", "calloc"}),
    ("it hands out or takes back blocks of memory", "Such functions are not opened yet", {"realloc", "reallocarray", "cfree", "aligned_alloc", "memalign", "valloc", "pvalloc", "posix_memalign", "strdup", "strndup", "asprintf", "vasprintf",
     "asprintf_chk", "vasprintf_chk", "getline", "getdelim", "Znwm", "Znam", "ZdlPv", "ZdaPv", "ZdlPvm", "ZdaPvm"}))


def bare(name):
    """A function's name without `@plt`, a version, the underscores and marks that the C library puts in front, and the 64 of large files."""
    name = str(name).split("@")[0].lstrip("_")
    for front in ("libc_", "GI_"):
        name = name.removeprefix(front).lstrip("_")
    return name.removesuffix("64")


def refuse_unfit(assumed):
    """Refuse --assumed for a function whose name says that no description fits it."""
    for name in assumed:
        if bare(name) == "errno_location":
            raise SystemExit(f"ERROR: --assumed {name}: give --library __errno_location. The library has a contract for it, and only that contract says where `errno` lies")
        for why, then, names in UNFIT:
            if bare(name) in names:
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


MOVED_EXIT = "ERROR: --exit is not supported yet for a program that can be loaded at any address. Build it with -static -no-pie if you can"


def opened():
    """The names in `jointOpen` of judge.lean: what a statement with the joint claim may use."""
    text = (pathlib.Path(__file__).parent / "judge.lean").read_text(encoding="utf-8")
    return set(re.findall(r"`([A-Za-z_.0-9]+)", re.search(r"^def jointOpen : List Name :=\n(.*?)\]$", text, re.S | re.M)[1]))


def only_open(moved, never, library, variables, exits=()):
    """For `listing` and `paths`: refuse options for which `check` has no claim in this version, so that nobody starts a proof that can't be checked."""
    from tools.open_door import check
    names, claims = opened(), check.claims_open()
    if moved and exits:
        raise SystemExit(MOVED_EXIT)
    for used, fits, what in ((exits, "exits" in names, "--exit"), (variables, "vars" in names or "CertifiedVars" in claims, "--variable"), (moved and library, "anywhere" in names, "--library is not supported yet for a file that is loaded at any address"),
                             (moved and never, {"anywhere", "guard"} <= names or "CertifiedGuarded" in claims, "--never is not supported yet for a file that is loaded at any address")):
        if used and not fits:
            raise SystemExit(f"ERROR: {what}: this check does not support that claim yet")


def refuse_closed(moved, variables, constants, callees, signs, slot, functions, exits=()):
    """Refuse what the judge would refuse, before Lean starts."""
    names = opened()
    for used, name, what in ((moved, "anywhere", "a program that can be loaded at any address"), (not moved, "fixed", "a program with fixed addresses"), (variables, "vars", "--variable"),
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
    if opts.library or opts.variable:
        return "--library" if opts.library else "--variable"
    if other := [n for n in opts.never if n != stack_guard.FAIL]:
        return f"--never {other[0]}"
    return "--constant together with --callee" if opts.constant and opts.callee else ""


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
        out.append(dict(name=stub.name, contract="" if stub.name in described else CONTRACTS[stub.name], start=at, **sites))
    return out


def facts(slot, signs, links, functions, moved=True, places=None, exits=(), codes={}, loose=(), guarded=False, own=()):
    """The argument `joint:` of judge.lean. `codes`: {function: (address, words)}. `loose`: names in `codes` that only a pointer can reach. `guarded`: the file is built for BTI. `own`: see own_functions."""
    return "joint:" + json.dumps(dict(moved=moved, slot=slot, signs=signs, links=sorted(links.items()), far=functions, registers=places or {"calls": [], "inner": [], "jumps": []},
                                      exits=list(exits), codes=[(at, len(words)) for at, words in codes.values()], loose=[codes[fn][0] for fn in loose], guarded=guarded, own=list(own)), separators=(",", ":"))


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
    return sorted({s.name for s in outside.values() if s.slot is None} - read_here(data, outside)) if moved else []


def exits_of(wanted, leaving, codes):
    """What the judge must know of each exit, in the order of --exit. `leaving`: the jumps that paths.reached has found. `codes`: {function: (address, words)}."""
    out = []
    for name in wanted:
        at, = {at for other, at in leaving.values() if other == name}
        if inside := [fn for fn, (start, words) in codes.items() if start <= at < start + 4 * len(words)]:
            raise SystemExit(f"ERROR: --exit {name}: it lies inside {inside[0]}, whose code is compared")
        if same := [x["name"] for x in out if x["start"] == at]:
            raise SystemExit(f"ERROR: --exit {name}: {same[0]} is another name of the same address")
        out.append(dict(name=name, start=at))
    return out


def exit_registers(rows):
    """[[register, bits], ...] in words. An exit tells the low bits of a register."""
    whole, lower = [f"x{r}" for r, bits in rows if bits == 64], [f"the lower {bits} bits of x{r} (nothing about the bits above)" for r, bits in rows if bits != 64]
    return ", ".join([*([" and ".join(filter(None, [", ".join(whole[:-1]), whole[-1]])) + " (all 64 bits)"] if whole else []), *lower])


def exit_verdict(exits):
    """The lines directly below the verdict if the function may leave for good."""
    if not exits:
        return ""
    return (f"\nTHIS FUNCTION DOES NOT ALWAYS COME BACK, by this statement: for some calls the statement ends where the function goes to {' or '.join(x['function'] for x in exits)}. It gives no result for them and says nothing about what "
            "runs after that. Say in your answer, in plain words, for which calls.")


def exit_lines(told, functions, leaving, codes, stub_at, one_answer, assumed=(), system=(), errno=False, handed=()):
    """What stands in the answer about each exit. `told`: what the judge has read in the statement. `functions`: what exits_of gave it. `codes`: {function: (address, words)}. `stub_at`: a function from an
    address to what stands there, a stubs.Stub, or None if it is no stub. `assumed`: the assumed functions; `system`: those that may make system calls; `errno`: the statement speaks of `errno`. `handed`: the blocks that the caller hands over."""
    if not told:
        return []
    holds = "the described memory, the variables and `errno` hold" if errno else "the described memory and the variables hold"
    out = ["THIS STATEMENT HAS TWO KINDS OF END. For some calls the function does not come back to its caller: it goes to one of these exits, and the statement ends there. "
           + ("Which calls these are, `value` above says (`.leaves`)." if one_answer else "`value` above says (`.leaves`) for which calls that may happen. For some calls it may leave open whether the function returns or ends here.")]
    from tools.open_door import check
    but = "the function's stack" + (f" and the C library's own memory, which {check.listed(assumed)} may have changed" if assumed else "")
    after = f" What is assumed above about memory after a call of {check.listed(system)} (points 1, 5 and 6) counts here, too." if system else ""
    after += (" A block that the caller handed over may already be given back here: `gone` in `.leaves` names exactly those blocks. NOTHING IS SAID ABOUT THE BYTES OF SUCH A BLOCK, "
              "also where the statement describes memory in it. Every other block that the caller handed over is still the caller's.") if handed else ""
    for number, (x, given) in enumerate(zip(told, functions)):
        name, at, stub = x["function"], given["start"], stub_at(given["start"])
        ways = [(fn, i, codes[fn][1][i] >> 26 == 0b100101) for (fn, i), (other, _) in sorted(leaving.items()) if other == name]
        behind = [*(["After a jump (B) it comes back to the caller of the function that jumped, as if that one had returned."] if not all(call for *_, call in ways) else []),
                  *(["After a call (BL) the code behind the BL runs, whatever stands there."] if any(call for *_, call in ways) else [])]
        out += [f"EXIT {number}: {name} at {at:#x}. The kernel has compared this address with the statement, and it lies outside the compared code. The statement names only this place, not the instruction that goes there. "
                f"This script has read in the file: {', '.join(f'instruction {i} of {fn} ' + ('calls it (BL)' if call else 'jumps there (B)') for fn, i, call in ways)}.",
                (f"  At this address stands a stub: a few instructions of the linker that jump to the address in the slot {stub.slot:#x}. The file names there: {stub}. The statement ends IN FRONT OF the stub. It says nothing about what the slot holds." if stub else
                 f"  That the file has a function {name} there comes from its symbol table. Nobody has compared the name with the code."),
                f"  PROVED for a call that ends here: the function comes to the first instruction of {name}, which has not run. "
                + (f"There {exit_registers(x['registers'])}, {holds} what `value` says. The registers are what {name} is given as its arguments, not a result for the caller. " if x["registers"] else
                   f"There {holds} what `value` says; the statement tells no register. ")
                + f"Memory that the statement does not describe is as before, but for {but}.{after} The stack pointer is where it was at the call, or lower by at most as many bytes as `stack` says.",
                "  NOT SAID: what any other register holds, also x19 to x30 (after a BL, not even that x30 is the address behind it), the vector registers, the flags, FPCR and FPSR.",
                f"  NOT PROVED: that {name} does not come back. The statement doesn't say it, and nobody has checked it. If it does come back, the statement says nothing about what follows. {' '.join(behind)}"]
    return out + ["BEHIND AN EXIT NOTHING IS CLAIMED: not what the function there does, nor how much stack it needs. The statement needs that code stands at the address of each exit in memory.",
                  "  What the function has written to its stack is still there at an exit, also secret data."]


# What a reviewed description leaves open: the functions of `reviewedNames` in judge.lean.
# {function: (the front of its names in the library, what is printed each time)}.
READ_TWICE = ("musl 6e18672e", "glibc 2.39 (Ubuntu, 0f1905dc)")          # Only files in whose machine code TWO readers have looked.
ERRNO = ("That `errno` stays as it was after success is no promise of the C standard. It was read in the machine code of " + " and of ".join(READ_TWICE) + ". For another library or version somebody has to look again. "
         "The description is false if a filter for system calls (seccomp) or a tracer invents an answer that Linux itself never gives.")
READ_ONCE = "One reader, not the one who wrote it, has compared it with the machine code of glibc 2.39 (Ubuntu, 0f1905dc). For another library or version somebody has to look again."
LISTED = {"strtod": ("strtod", "WHICH number comes back is not said: the statement holds for every function from the text to 64 bits."),
          "getpriority": ("getpriorityKeepsErrno", "It is not said that the number is the nice value, nor that two calls answer the same. After success `errno` is as before; after a failure the answer is -1 and `errno` is an error number. If `errno` held such a number before the call, nobody can tell the two apart. " + ERRNO),
          "setpriority": ("setpriorityKeepsErrno", "It is not said that anything has changed after 0, or that nothing has changed after -1. " + ERRNO),
          "epoll_ctl": ("epollCtl", "It is not said what the answer means, nor what Linux has registered."),
          "clock_gettime": ("clockGettime", "Only for CLOCK_MONOTONIC. It is not said that the two numbers are the time, that they never go back, or that the nanoseconds are below 10^9. ONE TIME FOR THE WHOLE CALL of the checked function: the statement holds for every time, "
                            "see AT MOST ONCE below. " + READ_ONCE + " Most of the work is done by code that Linux itself puts into the process (the vDSO). The same reader has read that of Linux 7.0.0-1019-nvidia only; for another Linux somebody has to look again."),
          "pthread_mutex_lock": ("mutexLock", "Only for an ordinary lock of glibc: 48 bytes, kind 0. It is not said that the lock keeps other threads out. THE RESULT SAYS NOTHING about a call of the checked function in which the calling thread holds this lock already; or another thread holds it and doesn't give it back, "
                                 "or changes other memory that the statement describes while this call waits; or another thread changes the lock at any other time between the start and the end of the checked function, for example by beginning to wait for it. " + READ_ONCE),
          "pthread_mutex_unlock": ("mutexUnlock", "Only for an ordinary lock of glibc that is held at the call. Nobody looks who holds it. THE DESCRIPTION IS FALSE for a call in which another thread takes the lock before pthread_mutex_unlock has come back. This can happen whenever another thread is waiting for the lock. " + READ_ONCE)}
AT_MOST_ONCE = ("clock_gettime",)          # As `reviewedOnce` in judge.lean.
IN_LOCK = ("clockGettime", "mutexLock", "mutexUnlock")          # These stand in LibraryDescribedLock.lean.


def from_list(name):
    front, always = LISTED[name]
    return f"This description is from the library's reviewed list (Claim.Library.C.{front}Says in CertiFFI/Card/Entry/CallSafety/LibraryDescribed{'Lock' * (front in IN_LOCK)}.lean). Nobody has proved that the code of {name} keeps it. {always}"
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


def own_lines(described, blocks=False):
    """One paragraph for all assumed functions that may change memory of their own (`library := true`), and that are not the C library's by the reviewed list. The statement holds for EVERY set of bytes `own` that lies apart from its areas
    (`Own` in JointClaim.lean), so also for one that holds what such a function keeps for itself. `blocks`: the statement deals with blocks of the allocator."""
    from tools.open_door import check
    who = [x["function"] for x in described if x["library"] and not x.get("reviewed")]
    return [f"OWN MEMORY of {check.listed(who)}: what {'this function keeps for itself' if len(who) == 1 else 'these functions keep for themselves'} counts like the C library's own memory. It may change, and nothing is said about its contents afterwards. "
            "It must not share a byte with memory that the statement describes, nor with the stack" + (", nor with a block that is given out" if blocks else "") + "."] if who else []


def library_lines(contracts, described, errno):
    """One line if some assumed function has `library` true (`Header.library` in JointClaim.lean): then the claim covers only calls in which no area of the statement lies in the memory of the C library (`AwayOr`). Every contract of the library has it, and
    a function with system calls must have it. `contracts`: the assumed functions with a contract. If the function works with `errno`, `errno_lines` says it."""
    if errno or not (contracts or any(x["library"] for x in described)):
        return []
    return ["An assumed function may change the memory of the C library. A call in which memory of an argument, a variable or the stack that the function uses shares a byte with ANY of that memory is not covered."]


def by_author(described):
    """For the first line of the verdict: which of the assumed functions the author of the proof has described."""
    from tools.open_door import check
    described = [x for x in described if not x.get("reviewed")]
    return f". What {check.listed([x['function'] for x in described])} {'does' if len(described) == 1 else 'do'} was written by the author of this proof, not taken from the library's reviewed list" if described else ""


# What a described function does with a block or an array, by the name of its `Use` in the claim: how it is said, what stands behind the places, and what else the proof has shown at each call. `.scratch` is refused by judge.lean.
USES = {"read": ("reads", "", ""), "update": ("reads and may change", "", " and may be written"),
        "fill": ("may write", ", and the statement says nothing of what stood there before", " and may be written")}


def described_lines(described, told=(), name="the function", locale=()):
    """What stands in the answer about what the author's descriptions ask and give. It comes from the statement, as the kernel computes it. `told`: the functions of which other lines say already whether they may change the library's memory. `name`: the checked function. `locale`: see locale_names."""
    out = []
    for x in described:
        if x["function"] not in told:
            out += [f"THE DESCRIPTION of {x['function']}: it may {'' if x['library'] else 'not '}change memory of the C library, for example `errno`. Memory that the description does not name must stay as it is." + (" But see OWN MEMORY." if x["library"] and not x.get("reviewed") else "")]
        for use, (does, behind, there) in USES.items():
            if places := [text for one, text in x["memory"] if one == use]:
                out += [f"THE DESCRIPTION of {x['function']}: it {does} " + "; ".join(places) + behind + f". xN is the register at the call of {x['function']}, not at the start of the checked function. The proof has shown at each call that this memory is there{there}."]
        if any(use != "read" for use, _ in x["memory"]):
            out += [f"What {x['function']} leaves in the memory that it changes is said by its model in `models` and, where a range is named above, by that range. Assumed is, too, that it writes there only during the call: a function that keeps the pointer and writes there later is not described by this."]
        if x["variables"]:
            reads, changes = ([n for n, may in x["variables"] if may is which] for which in (False, True))
            says = " and ".join([f"reads {', '.join(reads)}"] * bool(reads) + [f"may read and change {', '.join(changes)}"] * bool(changes))
            out += [f"THE DESCRIPTION of {x['function']}: of the program's variables it {says}. Every other variable of the program must stay as it is."]
        if x["double"]:
            out += [f"THE DESCRIPTION of {x['function']}: its result is a double in v0, and FPCR is 0 before and after. The statement says of these 64 bits what `models` says, and nothing about the bits of v0 above them."]
        if x.get("follows"):
            out += [f"THE DESCRIPTION of {x['function']} uses the answers of {' and '.join(x['follows'])}: what the author assumes about {x['function']} depends on them."]
    during = f"during one call of {name}, from its start to its end"
    if one := [x["function"] for x in described if x.get("chosen")]:
        out += [f"The answers of {' and '.join(one)} depend on `Choice`, and the statement holds for every choice. If `models` gives one answer for the same arguments and contents (`exactly`), then it is assumed to be the same one in every call {during}. Another call of {name} may have another choice."]
    for x in described:
        if x["function"] == "strtod":
            out += [f"A LIMIT of strtod: the same text gives the same number {during if x.get('chosen') else 'in EVERY call'}. That is false if the locale for numbers (LC_NUMERIC) changes in between: by another thread, or by a function that is called between two calls of strtod."
                    + (f" This program file names {' and '.join(locale)}, so it may change the locale. This check has not looked when." if locale else "")]
        if x["function"] in AT_MOST_ONCE and x.get("reviewed"):
            out += [f"ASSUMED, NOT PROVED: AT MOST ONCE. {name} calls {x['function']} at most once {during}. The description gives ONE time for all of them; with a second call it would say that no time has passed, and the result says nothing about such a call of {name}. "
                    "The code has one place that calls it. THIS CHECK CAN'T SEE WHETHER THAT PLACE LIES IN A LOOP, or in a function that is called more than once: look yourself."]
    if any(not x.get("chosen") and not x.get("reviewed") for x in described):         # A reviewed model that leaves nothing open is a relation: it never says "the same answer".
        out += ["If `models` gives such a function one answer for the same arguments and contents (`exactly`), then it is assumed to give the same one in EVERY call. A function that also looks at a setting, such as the locale or a file, "
                "breaks this if the setting changes: a program that calls setlocale can get another decimal point in strtod."]
    return out


def system_lines(who, room, signs, tells=False, reviewed=False):
    """What stands in the answer about an assumed function that may make system calls: always all of it, for no program can see which line would not matter."""
    known = from_list(who) if reviewed else "The author of the proof wrote this description. Nobody has compared it with the code or the C source of that function."
    who = who[0].upper() + who[1:] if who.startswith("the ") else who
    return [f"ASSUMED, NOT PROVED: {who} does what its description in the statement says (`assumed` in the header, `models`), comes back to its caller and keeps the registers that the calling convention names. IT MAY MAKE SYSTEM CALLS. " + known,
            "  1. All memory that it or Linux may write must stand in the description, for example the buffer of a read. THIS CHECK CAN'T SEE WHETHER SOMETHING IS MISSING THERE. Assumed is that all other memory that could be read before the call "
            "is unchanged, but for the C library's own memory" + ("" if reviewed else ", what belongs to this function itself (see OWN MEMORY),") + " and the stack of the function. Memory that Linux writes only after the function came back (a receive that runs on, io_uring, aio) is not covered.",
            "  2. That it comes back at all is part of the assumption. For a call that waits for ever, or that ends the program or the thread, the statement says nothing.",
            "  3. System calls can fail, and the same call can answer something else the next time. Look whether the description allows for both. If not, the statement holds only for calls in which the function answers so.",
            "  4. What Linux does is not checked: neither that the system call is made, nor what it does outside of this program's memory (files, sockets, clocks, other processes). The statement speaks only of registers and memory.",
            "  5. Assumed is that memory which could be used before can still be used. A function that takes memory away or protects it (munmap, mprotect) breaks that. New memory from this function can't be used by this proof.",
            "  6. It may change the memory of the C library, `errno` too. " + ("What it leaves in `errno` stands in its description" + ("." if reviewed else ", which the author wrote.") if tells else "The statement says nothing about the value of `errno` after the call."),
            f"  7. Bytes below the stack pointer that it may change: {room}. The author chose this number. A small number assumes more.",
            *(["  8. Assumed is that the key with which the program signs return addresses is the same after the call."] if signs else [])]


def free_lines(who, room, signs, tells=False):
    """`system_lines` for `free` with the contract of the library. The numbers stay the same."""
    rest = system_lines(who, room, signs, tells)
    return [f"ASSUMED, NOT PROVED: {who} does what the claim says of `free` (`Known` and `Own.GoesOn` in CertiFFI/Card/Entry/CallSafety/JointClaim.lean): with NULL nothing, else it takes back exactly the block whose address is in x0. It comes back to its caller "
            "and keeps the registers that the calling convention names. IT MAY MAKE SYSTEM CALLS. Nobody has compared this with the code of the function.",
            "  1. Assumed is that all memory that could be read before the call is unchanged, but for the C library's own memory, the block that it takes back and the stack of the function.", rest[2],
            "  3. An allocator that finds its memory damaged ends the program. For such a call the statement says nothing.", *rest[4:]]


def new_lines(who, room, signs, tells=False):
    """`system_lines` for malloc and calloc with the contract of the library. The numbers stay the same."""
    rest, size = system_lines(who, room, signs, tells), {"malloc": "x0 says", "calloc": "x0 times x1 says"}[who]
    return [f"ASSUMED, NOT PROVED: {who} does what the claim says of `{who}` (`Known` and `Own.GoesOn` in CertiFFI/Card/Entry/CallSafety/JointClaim.lean): it answers NULL, and nothing has changed, or it gives the address of a new block that nobody else uses, of at least as many bytes as {size}. "
            "It comes back to its caller and keeps the registers that the calling convention names. IT MAY MAKE SYSTEM CALLS. Nobody has compared this with the code of the function.",
            "  1. Assumed is that all memory that could be read before the call is unchanged, but for the C library's own memory and the stack of the function.", rest[2],
            "  3. It can answer NULL, for lack of memory. Read in `value` what the function does then, and say it in your answer. An allocator that finds its memory damaged ends the program. For such a call the statement says nothing.", rest[4],
            "  5. Assumed is that memory which could be used before can still be used.", *rest[6:]]


HEAP_IN_ORDER = "  THE HEAP IS IN ORDER when the function is called: assumed. If somebody has written past the end of a block before, or has given one back twice, this result says nothing."


def fresh_lines(gives, takes=None, calls=None):
    """Once in the answer, if the function gets new memory. `gives`: malloc and calloc, as the statement assumes them. `takes`: the function that takes blocks back. `calls`: {function: how many places in the compared code call it}."""
    from tools.open_door import check
    if not gives:
        return []
    who = check.listed(gives)
    return [f"NEW MEMORY, from {who}. Say this in your answer, too:",
            "  The block begins at a multiple of 16. For fewer than 16 bytes C promises less: a multiple of 1, 2, 4 or 8, as far as that is not more than the size.",
            *(["  What stands in a new block from malloc is unknown. It may be old data of this program."] if "malloc" in gives else []), *(["  A new block from calloc holds zeros."] if "calloc" in gives else []),
            "  THE NEW MEMORY IS THERE AT ONCE: assumed. Linux brings in most pages of new memory only when they are first touched. A call in which that happens is not covered, and for new memory that is the usual case, not the exception.",
            HEAP_IN_ORDER,
            "WHAT IS LEFT: `fresh` in the statement (in `value`) names exactly the new blocks that are still given out at the end, each with its size and contents. They belong to the caller then. `none` for a byte: nothing is said about it. All other new blocks were given back. This check can't list them for you: look there, and say it in your answer.",
            *([f"ONE ALLOCATOR: assumed is that {check.listed([*gives, takes['function']])} belong together, so that a block of the one may go back to the other."] if takes or len(gives) > 1 else []),
            *(f"Shown beside the certificate, by Example.gives_{x}: there is a call that meets all conditions, in which the function comes to a call of {x}, and there a new block of the size asked for fits. The library's theorem `own_gives` says that both answers are possible there, NULL and the new block. "
              f"The example shows this at 1 of {(calls or {}).get(x, 1)} place{'s' if (calls or {}).get(x, 1) != 1 else ''} where {x} is called." for x in gives)]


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


def own_code(points, lands, codes, others, moved):
    """(what to add to the first line of the result, the lines about pointers into this file and about the places where a jump through a register may land). `others`: tables and variables, with `at` and `name`."""
    if not points and not lands:
        return "", []
    begins = {x.at: x.name for x in others} | {start: fn for fn, (start, _) in codes.items()}
    address = lambda at: f"the load address plus {at:#x}" if moved else f"{at:#x}"
    inside = lambda place: f"{'in' if place.startswith('x') else 'at'} {place}"
    from tools.open_door import check
    only = [f"if the address of {begins[x['goes']]} stands {inside(x['place'])} at the call" for x in points]
    if lands:
        only += [f"if the pages of {check.listed(list(dict.fromkeys(spot(at, codes).split(' of ', 1)[1] for at in lands)))} are not guarded"]
    out = [f"CONDITION ON THE CALLER: at the call, the address of {begins[x['goes']]} ({address(x['goes'])}) stands {inside(x['place'])}. For a call with any other pointer there this result says NOTHING." for x in points]
    if any(not x["place"].startswith("x") for x in points):
        out += ["  In these lines [a] are the 8 bytes in memory at the address a."]
    if lands:
        out += ["ASSUMED, NOT PROVED: the pages of these instructions are not guarded (BTI). A call or jump to an address in a register may land there:",
                *(f"  {spot(at, codes)} ({address(at)})" for at in sorted(lands)),
                "  This file has no mark for BTI, so Linux does not guard its pages by itself. The mark was read in this file. An installed copy may be built in another way.",
                "  If the program guards these pages later (mprotect with PROT_BTI), this result says NOTHING.",
                "  The list does not say that a run comes to each of these places.",
                "  With such places the claim can't name a number of steps, and the theorems of the library about interrupted runs don't apply to it."]
    return f" It holds only {', and '.join(only)}: see the conditions below.", out


def pointer_lines(pointers, codes, any_choice, system=(), signs=False, tells=(), lands=()):
    """What stands in the answer about each function behind a pointer, and about jumps through a register for which the statement assumes nothing."""
    where = lambda at: next(f"instruction {(at - start) // 4} of {fn}" for fn, (start, words) in codes.items() if start <= at < start + 4 * len(words))
    out, told = [], {at for x in pointers for at in x["calls"] + x["inner"] + x["jumps"]}
    for x in pointers:
        places = [*map(where, x["calls"]), *(where(at) + " (by a jump at its end)" for at in sorted({*x["inner"], *x["jumps"]}))]
        may = x["function"] in system
        out += [*(system_lines(x["function"], x["room"], signs, x["function"] in tells) if may else
                  [f"ASSUMED, NOT PROVED: {x['function']} does what its description in the statement says (`assumed` in the header, `models`), returns to its caller and keeps the registers that the calling convention names. "
                   "It makes no system call, and no interrupt comes on the way."]),
                f"  Reached at {', '.join(places)}. The kernel has compared these places with the program file: each is a call or jump to an address in a register.",
                "  This is a CONDITION ON THE CALLER: whoever calls the function must put the address of such a function there. This check knows no code for it.",
                *([] if may else [f"  It may {'' if x['library'] else 'not '}change memory of the C library. Memory that the description does not name must stay as it is." + (" But see OWN MEMORY." if x["library"] else ""),
                                  f"  Bytes below the stack pointer that it may change: {x['room']}. The author chose this number. A small number assumes more."])]
    if pointers:
        out += ["  In these lines xN is the register at the call of the function, and [a] are the 8 bytes in memory at the address a.",
                *(["  A function that calls free or malloc of glibc can break the condition \"no system call\": they sometimes get memory from Linux or give it back."] if any(x["function"] not in system for x in pointers) else []),
                "Shown by the certificate, for each of these functions: there is a call that meets all conditions, in which the assumptions hold and the function is really reached."]
    if any_choice:
        out += ["The statement holds for every choice of the models of the assumed functions (`Choice`): whatever such a function computes, if it does so as described."]
    for at in sorted({at for sites in registers(codes).values() for at in sites if at not in told}):
        out += [f"{where(at).capitalize()} calls or jumps to an address in a register, and the statement names no assumed function for it. So the proof itself has to show that it leads into the compared code, or that no covered run comes there."
                + (f" It may land at {', '.join(spot(x, codes) for x in sorted(lands))}." if lands else "")]
    return out


def last_jump_lines(functions, pointers):
    """What stands in the answer if the function ends with a jump into an assumed one (`Header.endsByJump`): the claim then leaves x30 out. The judge has compared these places with the statement."""
    from tools.open_door import check
    who = [x["name"] for x in functions if x["jumps"]] + [x["function"] for x in pointers if x["jumps"]]
    return [f"X30. The function can end with a jump into {check.listed(who)}, also through a called function that it jumps to. What it jumps to returns straight to the caller. THE STATEMENT DOES NOT SAY WHAT x30 HOLDS THEN, on any way through the function, "
            "for the calling convention does not promise that it is as before. WHEN THE FUNCTION RETURNS, x19 to x29 are as before. Say this in your answer, too."] if who else []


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
        if x["gone"]:
            out += ["  The statement does not say what stands in this array afterwards, nor that the function gives the memory back, or only once. Say this in your answer, too."]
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


def entry_lines(x, who, structs):
    """One entry of `handedFrom` that is no plain pointer. `structs`: the arrays of structs of the header, as `struct_lines` gets them."""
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


def handed_lines(handed, takes, named=False, contract=False, structs=()):
    """What stands in the answer about blocks that the caller hands over and that are given back. `handed`: where the pointers stand, and the sizes. `takes`: the function that takes blocks back, and its argument.
    `named`: it stands at a fixed place, so the claim asks for no example that really calls it. `contract`: the library says what it does, not the author. `structs`: the arrays of structs of the header."""
    if not handed:
        return []
    who, reg = takes["function"], f"x{takes['argument']}"
    out = ["BLOCKS THAT THE CALLER HANDS OVER, and that may be given back. CONDITIONS ON THE CALLER; this check can't see where a pointer comes from:"]
    own = [x for x in handed if x.get("kind", "at") != "at"]        # Entries of `handedFrom` that are no plain pointer
    for x in handed:
        if x.get("kind", "at") != "at":
            out += entry_lines(x, who, structs)
            continue
        but = "".join(f" and doesn't point to byte {n} of the struct at {at}" for at, n in x.get("but") or ())
        out += [f"  If the pointer in {x['place']} is not NULL{but}, it points to the start of a block that came from the allocator to which {who} belongs, and that nobody has given back yet." if x["place"].startswith("x") else
                f"  If the pointer at {x['place']} is not NULL{but}, it points to the start of a block that came from the allocator to which {who} belongs, and that nobody has given back yet. If a pointer on the way there is NULL, there is no such block."]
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
    out += [HEAP_IN_ORDER, "  The stack of the function lies outside of these blocks. So does all memory that the statement describes" + (", or it lies wholly inside the bytes named above" if any(x.get("size") or x.get("kind") == "array" for x in handed) else "") + ". None of it lies in the allocator's own memory.",
            "WHAT IS GONE: at the end exactly the blocks are gone that `gone` in the statement names (in `value`). Every other block that the caller handed over is still the caller's.",
            "  NOT SAID: anything about the bytes of a block that is gone. Whoever still has a pointer into it must not use it.",
            f"ASSUMED, NOT PROVED: {who} comes back, and it takes back exactly the block to which its argument {reg} points. With NULL it takes nothing.",
            "  What the allocator notes for itself, also beside its blocks, counts as its own memory: it may change, and the statement says nothing about it. All other memory of the program stays as its " + ("contract" if contract else "description") + " says. "
            "Points 1 and 5 above are not said of the block that it takes back. "
            "If the function writes a log or a counter elsewhere, this result does not cover it.",
            *([f"  The certificate shows no call in which {who} really gets a block, only that the conditions can hold together."] if named else []),
            *(["  For each of the entries above that is not just one pointer, the certificate shows one call in which there is such a block. It does not show that the function gives it back in that call, nor what other calls look like."] if own else [])]
    return out


def far_lines(functions, rooms, outside, codes, system=(), signs=False, unseen=(), tells=(), reviewed=(), own=(), here=()):
    """What stands in the answer about each function of another library. `system`: those that may make system calls. `unseen`: those for which nobody can tell from the file whether they make one. `reviewed`: those whose description is the one of the library's reviewed list."""
    room, stub = {x["function"]: x["room"] for x in rooms}, {s.name: s for s in outside.values()}
    where = lambda at: next(f"instruction {(at - start) // 4} of {fn}" for fn, (start, words) in codes.items() if start <= at < start + 4 * len(words))
    out = []
    for x in functions:
        places = [*map(where, x["calls"]), *(where(at) + " (by a jump at its end)" for at in sorted({*x["inner"], *x["jumps"]}))]
        one = stub[x["name"]]
        out += [*{"": system_lines, "free": free_lines}.get(x["contract"], new_lines)(x["name"], room[x["name"]], signs, x["name"] in tells, *([True] if x["name"] in reviewed else []))] if x["name"] in system else [
                f"ASSUMED, NOT PROVED: {x['name']} does what the contract Claim.Library.C.{x['contract']} in CertiFFI/Card/Entry/CallSafety/LibraryC.lean says, and makes no system call." if x["contract"] else
                f"ASSUMED, NOT PROVED: {x['name']} does what its description in the statement says (`assumed` in the header, `models`), returns to its caller, keeps the registers that the calling convention names, and makes no system call. "
                f"{from_list(x['name'])} Memory that it does not name must stay as it is." if x["name"] in reviewed else
                f"ASSUMED, NOT PROVED: {x['name']} does what its description in the statement says (`assumed` in the header, `models`), returns to its caller, keeps the registers that the calling convention names, and makes no system call. "
                "The author of the proof wrote this description. Nobody has compared it with the code or the C source of that function. Memory that it does not name must stay as it is." + (" But see OWN MEMORY." if x["name"] in own else ""),
                *(["  That it makes no system call was read in the machine code of glibc 2.39 (Ubuntu 2.39-0ubuntu8.9). For another library or version somebody has to look again."] if x["contract"] in READ else []),
                *([f"  Nobody has looked whether {x['name']} makes system calls. If it does, this result is not about your program" + (": describe it with `outside := .system .none`." if not x["contract"] else ".")] if x["name"] in unseen else []),
                f"  Bytes below the stack pointer that it may change: {room[x['name']]}. The author chose this number. A small number assumes more."]
        out += [*(["  Which system call it makes depends on its first argument. If that is one that ends the program, starts a thread or a process, or changes which memory the program has, this assumption is false."] if not x["contract"] and bare(x["name"]) == "syscall" else []),
                f"  Called at {', '.join(places)}. The kernel has compared these places and the address {x['start']:#x} with the statement. These are all calls of it in the compared code.",
                (f"  At this address stands a stub: a few instructions of the linker that jump to the address in the slot {one.slot:#x}. The file names there: {one}. The assumption covers stub and function together." if one.slot is not None else
                 "  At this address stands the linker's stub of an IFUNC with this name: the program picks the code when it starts. The name comes from the symbol table of this file. Nobody has compared it with the code. The assumption covers the stub and whatever code is picked." if one.chosen else
                 f"  Its code stands in this file at {x['start']:#x}; two readers have read it there for this description. It is still assumed, not proved, and the kernel has not compared it." if x["name"] in reviewed and x["name"] in here else
                 "  At this address the program file has a function with this name. The name comes from the symbol table of this file. Nobody has compared it with the code.")]
    if still := [x["name"] for x in functions if x["name"] not in system]:
        out += ["A CONDITION OF EACH CALL: nothing interrupts it, neither in the function nor in " + " or ".join(still) + ": no interrupt, no page fault, no signal. Their code must be in memory already, too.",
                "If one of these is false in a call of the function, the result says nothing about that call."]
    if any(s.slot is not None for s in stub.values()):
        out += ["TRUSTED FOR THIS, not proved: before the program starts, the loader finds each of these functions in the library that the file names, and writes its address into the slot. The file asks for that (-z now), "
                "and the slot is closed for writing then. If another file takes over such a name (LD_PRELOAD), other code runs, and this result is not about it."]
    return out


def again_lines(again):
    """What stands in the answer about functions that call themselves. `again`: what paths.reached says."""
    return [f"RECURSION: {fn}, instruction {i}, {'jumps to' if tail else 'calls'} {to}{'' if fn == to else f', which reaches {fn}'}. The proof covers every depth that the statement allows, and `stack` counts all levels together."
            for fn, i, to, tail in again]


def answer(opts, folder, data, name, book):
    """The rest of `check` for the joint claim. Returns the exit code."""
    from tools.open_door import check, paths
    if opts.assumed and "assumed.described" not in opened():
        raise SystemExit("ERROR: --assumed is not supported together with the joint claim. For a function of the C library give --library")
    refuse_unfit(opts.assumed)
    if both := {str(x) for x in opts.assumed} & {name, *map(str, (*opts.callee, *opts.library, *opts.never))}:
        raise SystemExit(f"ERROR: {min(both)} is given with --assumed and once more")
    moved = shifted.movable(data)
    if not moved and stack_guard.FAIL in opts.never:
        raise SystemExit("ERROR: a function with a stack guard in a program with fixed addresses is not supported yet. Build the program so that it can be loaded at any address (-pie)")
    if moved and opts.exit:
        raise SystemExit(MOVED_EXIT)
    outside, links, edges, leaving, pointed, again = {}, {}, {}, {}, [], []
    order, _, gone = paths.reached(opts.elf, name, opts.callee, opts.never, (), opts.constant, book=book, edges=edges, library=opts.library, outside=outside, places=opts.variable, described=opts.assumed, exits=opts.exit, leaving=leaving, loose=pointed, again=again)
    guarded = shifted.bti(data)
    refuse_loose(name, pointed, guarded)
    edges[name] += pointed
    if open_calls := [(at, other) for at, (other, _) in sorted(gone.items()) if at not in outside and at not in leaving and other not in opts.never]:
        (fn, i), other = open_calls[0]
        raise SystemExit(f"ERROR: {fn}, instruction {i}: a call of {other}. The joint claim speaks of every function that is reached: give --callee, --library, --assumed, --never or, if the statement ends there, --exit {other}")
    loose = loose_loads(opts.any_address, name, order)
    try:
        file = shifted.File(data) if moved else constants.Fixed(data)
        file.assumed, file.again = (*opts.assumed, *(n for n in opts.library if moved and n in stubs.OWN)), True
        spans = [(fn, at, len(words)) for fn in (*order, name) for at, words in [file.read_one(fn) if moved else check.function(data, fn)]]
        given, places = check.constants_of(data, opts.constant, spans), check.variables_of(data, opts.variable, spans)
        ranges = listing.ranges_of(data, opts.constant, opts.variable, spans)
        codes = {fn: file.function(fn, (*order, name) if again else order, ranges, (*opts.library, *opts.assumed), opts.never, links if places else None, True) if moved else check.function(data, fn) for fn in (name, *order)}
        for (one, at, count), (other, start, _) in zip(laid := sorted(spans, key=lambda x: x[1]), laid[1:]):
            if at + 4 * count > start:
                raise ValueError(f"the code of {one} and of {other} overlap in the file")
    except ValueError as why:
        raise SystemExit(f"ERROR: {why}") from None
    if pointed and not any(registers({fn: code for fn, code in codes.items() if fn not in pointed}).values()):
        raise SystemExit(f"ERROR: --callee {pointed[0]}: {name} does not reach it, and no code that it reaches calls or jumps through a register")
    slot, reading = check.guards(data, {}, {name: codes[name], **{c: codes[c] for c in reversed(order)}})[:2] if moved else (None, [])
    signs = any(word in shifted.SIGNING_WORDS for _, words in codes.values() for word in words)
    functions = far(codes, outside, opts.assumed, pointed)
    away = exits_of(opts.exit, leaving, codes)
    refuse_closed(moved, opts.variable, opts.constant, order, signs, slot, functions, away)
    for x in functions:
        print(f"ASSUMED, NOT PROVED: what {x['name']} does.", flush=True)
    files, memories, texts, proved = [], {}, {}, {}
    more = {k: v for k, v in dict(never=opts.never, places=opts.variable).items() if v}
    for fn in (*order, name):
        # The proof of `result` runs through the code of each called function, so such a function needs no theorem of its own. If it brings one, it must be whole.
        alone_ = fn != name and not any((folder / "OpenDoor" / fn / f"{part}.lean").is_file() for part in ("Proof", "Example"))
        mine = check.sources(folder, fn, ("Paths",) if alone_ else check.PARTS)
        proved[fn] = not alone_
        texts[fn] = check.written(opts.elf, fn, loose.get(fn, ()), opts.constant, **more)
        if other := [i for i in loose.get(fn, ()) if listing.rows_of(fn, codes[fn][1])[0][i].tag not in PLAIN_LOADS]:
            raise SystemExit(f"ERROR: --any-address: instruction {other[0]} of {fn}: the joint claim allows this only for a plain load: {', '.join(PLAIN_LOADS)}")
        if mine[0].read_text(encoding="utf-8") != texts[fn][0]:
            raise SystemExit(f"NOT CHECKED: {mine[0].relative_to(folder)} is not what `listing` writes for this program file. Run `listing` again for this file, with the same options")
        memories[fn] = check.described(mine, fn)
        files += mine
    if loose and not any("coded" in f.read_text(encoding="utf-8") for f in files):
        print("ATTENTION: --any-address is given, but no file says `coded`. The joint claim lets a load state no alignment only if the header names an argument in `coded`. Without it Lean refuses the field `aligned` of `result`.", flush=True)
    added = {fn: check.further(folder, fn, files) for fn in codes}
    result = check.judged(opts, folder, files, name, *codes[name], texts[name][1], [(c, *codes[c], texts[c][1], proved[c]) for c in order], memories, moved=moved, given=given, added=added, places=places,
                          joint=facts(slot, signs, links, functions, moved, registers(codes, pointed), exits=away, codes=codes, loose=pointed, guarded=guarded, own=own_functions(moved, outside, data)))
    found = result.get("joint")
    if result.get("claim") != CLAIM or not found or [x["function"] for x in found["rooms"]] != [x for x in dict.fromkeys(r["function"] for r in found["rooms"])] or \
            [x["function"] for x in found["exits"]] != [x["name"] for x in away] or {x["function"] for x in found["rooms"]} != {x["name"] for x in functions} or len(result.get("variables", ())) != len(places) or \
            {x["function"] for x in found["described"]} != {x["name"] for x in functions if not x["contract"]} | {x["function"] for x in found["pointers"]} or \
            any(set(x[kind]) - set(sites) for x in found["pointers"] for kind, sites in registers(codes, pointed).items()) or \
            any(len(one) != 2 or one[0] not in USES for x in found["described"] for one in x["memory"]) or \
            {x["function"] for x in found["described"] if x.get("reviewed")} - ({*LISTED} - {*own_functions(moved, outside, data)}) or \
            found["lands"] and guarded or {codes[fn][0] for fn in pointed} - set(found["lands"]) or \
            {at for at in found["lands"]} - {start + 4 * i for start, words in codes.values() for i in range(len(words))} or \
            {x["goes"] for x in found["points"]} - {x.at for x in (*given, *places)} - {start for start, _ in codes.values()}:
        raise SystemExit("NOT CHECKED: the judging program did not answer for everything that was asked")
    system, unseen, shown = found["system"], [], {s.name: s for s in outside.values()}
    if not {*system} <= {*opts.assumed, *(x["function"] for x in found["pointers"]), *(x["name"] for x in functions if x["contract"] in BLOCKS)}:
        raise SystemExit("NOT CHECKED: the judging program names a function with system calls that nobody described")
    if sorted(found.get("gives", ())) != sorted(x["name"] for x in functions if x["contract"] in ("malloc", "calloc")):
        raise SystemExit("NOT CHECKED: the judging program did not say for each function that hands out new blocks that its example was compared")
    told, tells = dict(found["errnoOf"]), [who for who, what in found["errnoOf"] if what == "told"]
    if {*told} != {*opts.assumed, *(x["function"] for x in found["pointers"])}:
        raise SystemExit("NOT CHECKED: the judging program did not say for each described function what it does to `errno`")
    for x in found["described"]:
        if not x["library"] and (one := shown.get(x["function"])) and (one.slot is not None or one.chosen):
            raise SystemExit(f"NOT CHECKED: the description of {x['function']} says that it never changes memory of the C library (`library := false`), but it is a function of another library, and nobody has shown that. "
                             "Many such functions set `errno`. Write `library := true`")
    for one in (x["name"] for x in functions if (not x["contract"] or moved and shown[x["name"]].slot is None) and x["name"] not in system):
        at, whole = seen_calls(opts.elf, one, moved) if shown[one].slot is None and not shown[one].chosen else ([], False)
        if at:
            raise SystemExit(f"NOT CHECKED: the statement assumes that {one} makes no system call, but a plain look at its code finds one: {', '.join(at[:3])}. That is refused also if no covered call comes to that place." + (" Describe it with `outside := .system .none` and `library := true`" if one in opts.assumed else ""))
        if not whole:
            unseen.append(one)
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
    print(f"\nAXIOMS: {', '.join(result['axioms']) or 'none'}")
    leaves = check.leave_out_lines(result.get("may_leave_out") or {}, joint=True, errno=found["errno"])
    only, conditions = own_code(found["points"], found["lands"], codes, (*given, *places), moved)
    assumed = [x["name"] for x in functions] + [x["function"] for x in found["pointers"]]
    print((f"\nCHECKED, CONDITIONAL on {check.listed(assumed)}, NOT A PASS{by_author(found["described"])}{check.nobody_proved(assumed)}" if assumed else "\nCHECKED, NOT A PASS: a new kernel accepts the proof of the statement above.") + only + exit_verdict(found["exits"]) + leaves)
    for line in library_lines([x["name"] for x in functions if x["contract"]], found["described"], found["errno"]):
        print(line)
    for line in conditions:
        print(line)
    if assumed:
        print("A new kernel accepts the proof of the statement above, which rests on what is assumed below. If an assumption is false for this program, Lean can't notice it.")
    print("\n".join(far_lines(functions, found["rooms"], outside, codes, system, signs, unseen, tells, [x["function"] for x in found["described"] if x.get("reviewed")], [x["function"] for x in found["described"] if x["library"]], read_here(data, outside))))
    if own := own_lines(found["described"], bool(found.get("handed") or found.get("gives") or found.get("takes"))):
        print(own[0])
    if found["exits"]:
        from_loader = constants.Fixed(data) if constants.with_loader(data) else None
        print("\n".join(exit_lines(found["exits"], away, leaving, codes, lambda at: stubs.at(from_loader, at) if from_loader and stubs.name(from_loader, at) else None, found["one_answer"], assumed, system, found["errno"], found.get("handed"))))
    print("\n".join([*described_lines(found["described"], [*system, *(x["function"] for x in found["pointers"]), *(told if found["errno"] else ())], name, locale_names(data)), *pointer_lines(found["pointers"], codes, found["any_choice"], system, signs, tells, found["lands"]), *printf_lines([x["name"] for x in functions], locale_names(data, REGISTER)), *last_jump_lines(functions, found["pointers"]), *errno_lines(found["errno"], told, [x["name"] for x in functions if x["contract"]]), *together_lines(system, [x for x in assumed if x not in system]), *struct_lines(found["structs"]), *fresh_lines(found.get("gives"), found.get("takes"), {x["name"]: len({*x["calls"], *x["inner"], *x["jumps"]}) for x in functions}), *handed_lines(found.get("handed"), found.get("takes"), (found.get("takes") or {}).get("function") in {x["name"] for x in functions}, (found.get("takes") or {}).get("function") in {x["name"] for x in functions if x["contract"]}, found["structs"])]))
    for x in found["rooms"]:
        if shown[x["function"]].slot is None and moved:
            looked = x["function"] not in system
            print(f"The code of {x['function']} stands in this file. " + ("This check has only searched it, and what it calls, for a system call." if looked else "This check has not looked at it."))
        elif shown[x["function"]].slot is None and not shown[x["function"]].chosen:
            print("\n".join([f"A PLAIN LOOK at the code of {x['function']}, which proves nothing:", *("    " + line for line in check.look(opts.elf, x["function"], x["room"], x["function"] in system))]))
    print(f"Nobody has compared the statement with the request.\nThe statement applies {CLAIM} of the library. It holds only under the conditions of that claim. Read \"What a pass means and assumes\" in docs/MATRIX.md.\n"
          f"THE FILE: this result is about {opts.elf.name if opts.elf.name.isprintable() else ascii(opts.elf.name)} with sha256 {hashlib.sha256(data).hexdigest()}, not about another copy, such as an installed one. The kernel has compared the code of these functions with it:")
    for fn, (at, words) in codes.items():
        print(f"  {fn} at {at:#x}" + (f" in the file, base + {at:#x} in memory" if moved else "") + f", {len(words)} instructions")
    guard = [] if slot is None else stack_guard.lines(name, slot, signs, reading)
    linked = [f"PLACES OF THE LOADER. The kernel has compared: at base + {place:#x} stands the address base + {goes:#x}. TRUSTED FOR THIS, not proved: the loader has written it there, as the file asks." for place, goes in sorted(links.items())]
    for line in [*check.constant_lines(given, opts.constant, moved), *guard, *variables.lines(places, result["variables"]), *linked, *check.moved_lines(data, name, codes[name][0], slot, joint=True), *([] if moved else check.loader_lines(data, name)), *floating]:
        print(line)
    for line in loose_lines(loose, codes):
        print(line)
    for n, x in found_calls(gone, {**outside, **leaving}):
        print(f"LEFT OUT: {n} calls {x}. The proof shows that no run that the statement covers comes there.")
    if not found["one_answer"]:
        print(several_line(found.get("gives")))
    if found["unlisted"]:
        print(f"CALLS THAT THE STATEMENT DOES NOT TELL: whether, how often, in which order and with which arguments the function calls {check.listed(found['unlisted'])}. " + ("With malloc or calloc this check supports no list of the calls." if found.get("gives") else "The list `listed` in the header could say it."))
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
    print("\n".join(check.order_lines({fn: words for fn, (_, words) in codes.items()}) + vector_lines(found["vectors"], assumed) + check.limits(CLAIM, assumed, True, signs, [x["name"] for x in functions], system, [x["function"] for x in found["exits"]])))
    return check.CONDITIONAL if assumed else 0


def loose_loads(given, name, order):
    """{function: the numbers of its loads that state no alignment}, from --any-address N and FUNCTION:N."""
    found = {}
    for x in given:
        fn, i = x if isinstance(x, tuple) else (name, x)
        if fn not in (name, *order):
            raise SystemExit(f"ERROR: --any-address {fn}:{i}: {fn} is not {name} and not a function given with --callee that it reaches")
        found.setdefault(fn, set()).add(i)
    return {fn: sorted(numbers) for fn, numbers in found.items()}


def loose_lines(loose, codes):
    """Each load that states no alignment. Lean can't see it if the answer leaves one out (`alignedIn` in JointClaim.lean)."""
    return ["LOADS AT ANY ADDRESS: the listing states no alignment for these loads, and the theorem does not say that their addresses are multiples of the size that is read. "
            "The statement holds for them in ordinary memory and with alignment checking off, as Linux sets it for programs. Name them in your answer:",
            *(f"  {fn}, instruction {i}: {listing.rows_of(fn, codes[fn][1])[0][i].tag.removesuffix('U')}, {1 << (codes[fn][1][i] >> 30)} bytes" for fn, numbers in loose.items() for i in numbers)] if loose else []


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
            "- If the statement names no result in v0 (`.float ... none`), it does not say what v0 holds. If the C function returns double, float, a vector or a struct made of these, this result then says nothing about it." if kind == "float" else
            "- The theorem does not say what v0 holds. If the C function returns double, float, a vector or a struct made of these, this result says nothing about it."]
