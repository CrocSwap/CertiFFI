# SPDX-License-Identifier: Apache-2.0
"""Run every Lean file below docs/ from the tree's own bytes. For maintainers: it finds an example that an older library accepted and this one does not.

  python3 -B -m tools.open_door.handbook --out NEWFOLDER [--whole] [--only NAME ...] [--wrap "COMMAND" ...]

It copies the files, builds their programs with gcc, writes the listings and paths anew, and compiles all with Lean. With --whole, `check` runs on each example that has one.
The row `power` runs the command of the page, tools.walk_gen.safety.matrix --by-hand, in a copy of the checkout. It needs git, no change that isn't committed, and a library that lake has built.
The row `index` runs the two commands of chapter 7 and has no Lean file. It needs a library that lake has built.
--wrap reaches only what starts Lean; to pin the rest, too, start this command itself with taskset.
The list in NEWFOLDER/list.txt names each file with the sha256 of the bytes that ran. Exit 0: everything came out as the table below says, and each program is the one that its letter names.
--wrap: put before each command that starts Lean, for example "taskset -c 3 nice -n 19". Given N times, N jobs run at once. Without --only, a file that is missing in the table makes it fail.
A green line means that Lean accepts the file. It says nothing about whether the page beside it is right."""
import argparse
import hashlib
import os
import pathlib
import queue
import re
import shlex
import shutil
import subprocess
import sys
import threading

ROOT = pathlib.Path(__file__).resolve().parents[2]
DOCS, HAND = ROOT / "docs", ROOT / "docs/by-hand"
EXAMPLES = HAND / "examples"
FIXED = "-O2 -static -no-pie -Wl,-Ttext-segment=0x10000000"
BARE = "-O2 -nostdlib -static -Wl,-z,separate-code"
ANY = "-O2 -mbranch-protection=none -fno-stack-protector -Wl,--build-id=none"
SMALL = "-O2 -ffreestanding -fno-builtin -fno-tree-loop-distribute-patterns -fno-tree-vectorize -fno-stack-protector -fno-pic -mbranch-protection=none"
LINK = "-static -nostdlib -no-pie -Wl,--build-id=none,-Ttext-segment=0x10000000"
FRAMES = "-O2 -mbranch-protection=standard -fno-omit-frame-pointer -mno-omit-leaf-frame-pointer"


def parts(source, program, names, flags=SMALL):
    return "; ".join([f"for p in {names}; do gcc {flags} -D$p -c {source} -o $p.o; done", f"gcc {LINK} -o {program} " + " ".join(f"{n}.o" for n in names.split())])


# program: the commands that build it, as the head of its C file or its page says
BUILDS = {
    **{f"{n}.elf": f"gcc {FIXED} {n}.c -o {n}.elf" for n in ("bigger", "clear", "count", "examples", "memory", "next4", "wide", "fill4", "publish", "node_new", "node_must", "has", "power")},
    **{f"{n}.elf": f"gcc {BARE} {n}.c -o {n}.elf" for n in ("array", "hand", "log")}, **{f"{n}.elf": f"gcc {ANY} {n}.c -o {n}.elf" for n in ("down", "given")},
    "tails.elf": "gcc -O2 -static -no-pie -fno-stack-protector -mbranch-protection=none -Wl,--build-id=none -Wl,-Ttext-segment=0x10000000 tails.c -o tails.elf",
    "guard.elf": f"gcc -fstack-protector-strong {FIXED} guard.c -o guard.elf", "one.elf": "gcc -O2 -fno-stack-protector -static -no-pie one.c -o one.elf",
    "nums.elf": "gcc -O2 -static -no-pie -fno-pie -nostdlib -fno-stack-protector -mbranch-protection=none -Wl,-Ttext-segment=0x10000000 nums.c tab.c -o nums.elf",
    "signed.elf": f"gcc {FRAMES} -static -no-pie -Wl,-Ttext-segment=0x10000000 signed.c -o signed.elf", "unset.elf": f"gcc {FRAMES} unset.c -o unset.elf",
    "hexdigit.so": "gcc -O2 -shared -fPIC -mbranch-protection=none -fno-stack-protector -Wl,--build-id=none hexdigit.c -o hexdigit.so", "keep.so": "gcc -O2 -shared -fPIC keep.c -o keep.so",
    "resize.elf": "F='-O2 -ffreestanding -fno-builtin -fno-tree-loop-distribute-patterns -fno-tree-vectorize -fno-stack-protector -fPIE -fvisibility=hidden -mbranch-protection=none -fno-optimize-sibling-calls'; "
                  "gcc $F -DSTART -c resize.c -o START.o; gcc $F -DRESIZE -c resize.c -o RESIZE.o; gcc -static-pie -nostdlib -Wl,--build-id=none -o resize.elf START.o RESIZE.o",
    "swap_at.so": "gcc -O2 -fPIC -shared -nostdlib -Wl,-z,now swap_at.c -o swap_at.so", "read6.so": "gcc -O2 -fPIC -shared -nostdlib -Wl,-z,now read6.c -o read6.so", "clear2.so": "gcc -O2 -fPIC -shared -nostdlib -Wl,-z,now clear2.c -o clear2.so", "view_at.so": "gcc -O2 -fPIC -shared -nostdlib -Wl,-z,now view_at.c -o view_at.so", "take4.so": "gcc -O2 -fPIC -shared -nostdlib -Wl,-z,now take4.c -o take4.so",
    "cell.so": "gcc -O2 -fPIC -shared -nostdlib -Wl,-z,now -Wl,--build-id=none cell.c -o cell.so",
    "choose.elf": "gcc -O2 -static -no-pie -fno-stack-protector -mbranch-protection=none -Wl,--build-id=none -Wl,-Ttext-segment=0x10000000 choose.c -o choose.elf",
    "libswitch.so": "gcc -O2 --param case-values-threshold=4 -fPIC -shared -mbranch-protection=none -fno-stack-protector -Wl,--build-id=none,-z,relro,-z,now switch.c -o libswitch.so",
    "priced.elf": "gcc -O2 -static -no-pie -nostdlib -fno-stack-protector -mbranch-protection=none -Wl,--build-id=none -Wl,-Ttext-segment=0x10000000 priced.c -o priced.elf",
    "soft": "gcc -O2 -fPIE -pie -Wl,-z,now -fno-stack-protector -mbranch-protection=none -o soft soft.c", "digits.elf": "gcc -O2 -static -no-pie -fno-stack-protector digits.c -o digits.elf",
    "put.elf": parts("library.c", "put.elf", "START_PUT PUT COPY"), "fill.elf": parts("library.c", "fill.elf", "START_FILL FILL SET"),
    "text_size.elf": parts("library.c", "text_size.elf", "START_TEXT TEXT LENGTH"), "heap.elf": parts("heap.c", "heap.elf", "START COPY_TEXT DROP_PAIR LIBRARY", SMALL + " -fno-optimize-sibling-calls"),
    "enlarge.elf": parts("enlarge.c", "enlarge.elf", "START BOX HELPERS", SMALL + " -fno-optimize-sibling-calls"),
    "lent.elf": "gcc -O2 -static -no-pie -nostdlib -fno-stack-protector -mbranch-protection=none -fno-inline -fno-ipa-cp -fno-ipa-ra -fno-ipa-icf -fno-ipa-sra -fno-ipa-pure-const -fno-ipa-modref -Wl,--build-id=none -Wl,-Ttext-segment=0x10000000 lent.c -o lent.elf",
    "bytefar.elf": "gcc -O2 -fstack-protector-strong -S guard.c -o bytefar.s; sed -i -e '0,/cmp\\tx1, 9/s//cmp\\tx1, 10/' -e 's/bytesum/bytefar/g' bytefar.s; "
                   "gcc -static -no-pie -Wl,-Ttext-segment=0x10000000 bytefar.s -o bytefar.elf",
    "more.elf": "gcc -O2 -static -no-pie -fno-optimize-sibling-calls -mbranch-protection=none -Wl,--build-id=none -Wl,-Ttext-segment=0x10000000 more.c -o more.elf",
    "more_array.elf": "gcc -O2 -static -no-pie -fno-optimize-sibling-calls -mbranch-protection=none -Wl,--build-id=none -Wl,-Ttext-segment=0x10000000 more_array.c -o more_array.elf",
    "wipe.elf": "gcc -O2 -static -no-pie -D_FORTIFY_SOURCE=2 -Wl,--build-id=none -Wl,-Ttext-segment=0x10000000 wipe.c -o wipe.elf",
    "read_code.elf": "gcc -O2 -fno-stack-protector -static -no-pie -D_FORTIFY_SOURCE=2 -Wl,--build-id=none -Wl,-Ttext-segment=0x10000000 read_code.c -o read_code.elf",
    "pick_next.so": "gcc -O2 -mgeneral-regs-only -mbranch-protection=standard -fPIC -shared -Wl,-z,now pick_next.c -o pick_next.so",
    "steps.elf": "gcc -O2 -static -no-pie -mbranch-protection=none steps.c -o steps.elf"}
# How check ends: (exit code, verdict). "own": the statement is the author's, not one of the library's claims.
ENDS = {"checked": (0, "checked"), "conditional": (4, "conditional"), "own": (6, "statement by the user, checked"), "own, conditional": (6, "statement by the user, conditional")}
# folder below examples/, the function is its last part: (program, options for listing, paths and memory, options for check, called functions with files of their own, each with its options for paths, how check ends; None: the page has no check)
RUNS = {
    **{n: ("examples.elf", "", "", (), "checked") for n in ("total", "sum_ab", "draw")}, "set_b": ("examples.elf", "", "", (), "own"), **{n: ("hand.elf", "", "", (), "checked") for n in ("ahead", "touch")},
    "mark": ("memory.elf", "", "", (), "own"), "read32": ("memory.elf", "--any-address 0", "--any-address 0", (), "own"), "sum": ("array.elf", "", "", (), "checked"),
    "log_add": ("log.elf", "", "", (), "checked"), "one": ("one.elf", "", "", (), "checked"), "pick": ("nums.elf", "--constant tab", "--constant tab", (), "checked"),
    "bytesum": ("guard.elf", "--never __stack_chk_fail --cut 10 --cut 18", "--never __stack_chk_fail", (), "checked"), "room": ("signed.elf", "", "", (), "own"),
    "unset": ("unset.elf", "", "", (), "checked"), "hexdigit": ("hexdigit.so", "--constant hextab", "--constant hextab", (), "checked"),
    "copy4": ("wide.elf", "", "--result none", (), "checked"), "copy4_ok": ("wide.elf", "--callee copy4", "--callee copy4 --result integer", ("copy4",), "checked"),
    "clear8": ("clear.elf", "", "--result none", (), "checked"), "next4": ("next4.elf", "", "--result none", (), "checked"), "bigger": ("bigger.elf", "", "--result integer", (), "checked"),
    "zero_count": ("count.elf", "", "", (), "checked"), "reset_count": ("count.elf", "--callee zero_count", "--callee zero_count", ("zero_count",), "checked"),
    "put": ("put.elf", "--cut 4", "--library memcpy", (), "own, conditional"), "fill": ("fill.elf", "--cut 4", "--library memset", (), "own, conditional"),
    "text_size": ("text_size.elf", "--cut 3", "--joint --library strlen", (), "conditional"), "priced": ("priced.elf", "--assumed rate", "--joint --assumed rate", (), "conditional"),
    "copy_text": ("heap.elf", "--cut 5 --cut 8 --cut 13", "--joint --library strlen --library malloc --library memcpy", (), "conditional"),
    "more": ("more.elf", "--cut 3 --cut 4", "--joint --library realloc", (), "conditional"),
    "more_array": ("more_array.elf", "--cut 4 --cut 5", "--joint --library reallocarray", (), "conditional"),
    "drop_pair": ("heap.elf", "--cut 5 --cut 7", "--joint --library free", (), "conditional"),
    "soft": ("soft", "--library __errno_location --assumed step", "--joint --library __errno_location --assumed step", (), "conditional"),
    "table_get": ("tails.elf", "--cut 11", "", (), "checked"),
    "has": ("has.elf", "--cut 4", "--joint", (), "checked"), "down": ("down.elf", "--cut 4 --cut 5", "--joint", (), "checked"), "given": ("given.elf", "", "--joint --callee twice", ("twice",), "checked"),
    "choose": ("choose.elf", "--cut 2", "--joint --callee note --result integer --variable last", ("note",), "checked"),
    "enlarge": ("enlarge.elf", "--assumed grow", "--joint --assumed grow --result integer", (), "conditional"),
    **{fn: ("lent.elf", "--assumed find", "--joint --assumed find --result integer", (), "conditional") for fn in ("size_of", "length_of")},
    "copy_size": ("lent.elf", "--assumed find --assumed make", "--joint --assumed find --assumed make --result pointer", (), "conditional"),
    "session_end": ("wipe.elf", "--assumed __explicit_bzero_chk", "--joint --assumed __explicit_bzero_chk", (), "conditional"),
    "read_code": ("read_code.elf", "--assumed __memcpy_chk", "--joint --assumed __memcpy_chk --result integer", (), "conditional"),
    "node_must": ("node_must.elf", "--cut 5", "--joint --assumed xmalloc --result pointer", (), "conditional"),
    "node_new": ("node_new.elf", "--cut 5", "--joint --callee fresh --library malloc --result pointer", ("fresh --cut 2",), "conditional"),
    "combine": ("libswitch.so", "--constant tab=0x56c:6", "--joint --constant tab=0x56c:6", (), "checked"), "keep": ("keep.so", "", "--joint", (), "conditional"),
    "ask": ("keep.so", "", "--joint", (), "conditional"), "swap_at": ("swap_at.so", "", "--joint", (), "checked"), "resize": ("resize.elf", "--cut 10 --cut 15 --cut 25", "--joint", (), "conditional"),
    "read6": ("read6.so", "--any-address 0 --any-address 1", "--joint --any-address 0 --any-address 1", (), "checked"), "clear2": ("clear2.so", "--any-address 0", "--joint --any-address 0", (), "checked"), "view_at": ("view_at.so", "", "--joint", (), "checked"), "take4": ("take4.so", "--any-address 0 --any-address 1 --any-address 2", "--joint --any-address 0 --any-address 1 --any-address 2", (), "checked"), "cell": ("cell.so", "--variable do_malloc", "--joint --variable do_malloc", (), "conditional"), "fill4": ("fill4.elf", "", "--result none", (), "checked"), "publish": ("publish.elf", "", "", (), "own"),
    "pick_next": ("pick_next.so", "--callee twice --constant table --variable last", "--joint --callee twice --constant table --variable last", ("twice",), "checked"),
    "short/touch": ("hand.elf", "", "", (), "checked"), "short/sum": ("array.elf", "--cut 6", "", (), "checked"),
    "short/pick": ("nums.elf", "--constant tab", "--constant tab", (), "checked"), "short/hexdigit": ("hexdigit.so", "--constant hextab", "--constant hextab", (), "checked"),
    "digits": ("digits.elf", "--cut 4 --cut 16", "", (), None), "bytefar": ("bytefar.elf", "--never __stack_chk_fail --cut 10 --cut 18 --cut 30", "", (), None)}
# Files that are only compiled. name: (files or folders below docs/by-hand, functions of steps.elf with their cuts, examples whose files they import)
PAGES = {
    "lists": (("examples/OpenDoor",), {}, ()), "lemmas": (("Every.lean", "TableValues.lean", "Values.lean", "Words.lean"), {}, ()), "interrupted": (("Interrupted.lean",), {}, ("draw",)), "border": (("Border.lean",), {}, ("clear2",)),
    "steps": (("steps/Kinds.lean", "steps/Plain.lean", "steps/Whole.lean"), {"five": "--cut 1 --cut 2", "pick5": "--cut 1 --cut 2 --cut 3 --cut 4", "keep5": "--cut 1 --cut 2"}, ())}
# Files that a person writes for tools.walk_gen.safety.matrix --by-hand. name: (program, the first line of its answer)
MATRIX = {"power": ("power.elf", "PASS  Demo.power.certified")}
INDEX = "index"
FROM_OUTSIDE = "The proof came from outside and was checked."


def job_of(file):
    """The names of the rows that run this file of docs/, a path below docs/by-hand. Exactly one is right."""
    found = [n for n in (*RUNS, *MATRIX) if file.startswith(f"examples/{n}/")] + [n for n, (files, _, _) in PAGES.items() if any(file == f or file.startswith(f + "/") for f in files)]
    return found


def lean_files(docs=None):
    docs = docs or DOCS
    return [os.path.relpath(f, docs / "by-hand") for f in sorted(docs.rglob("*.lean"))]


def table_faults(docs=None):
    """What is wrong with the table, without running anything."""
    files = lean_files(docs)
    out = [f"docs: {f} stands in {len(job_of(f))} rows of tools/open_door/handbook.py, not in one" for f in files if len(job_of(f)) != 1]
    out += [f"row {n}: no Lean file belongs to it" for n in [*RUNS, *PAGES, *MATRIX] if not any(n in job_of(f) for f in files)]
    out += [f"row {n}: {c.split()[0]} has a row of its own, so its options here are not read" for n, row in RUNS.items() for c in row[3] if len(c.split()) > 1 and c.split()[0] in RUNS]
    return out + [f"row {n}: nobody builds {row[0]}" for n, row in [*RUNS.items(), *MATRIX.items()] if row[0] not in BUILDS]


IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", re.M)


def in_order(folder):
    """The Lean files of a folder, each behind those that it imports."""
    files = {".".join(f.relative_to(folder).with_suffix("").parts): f for f in sorted(folder.rglob("*.lean"))}
    out = []

    def add(name, below=()):
        if name in below:
            raise SystemExit(f"ERROR: {name} imports itself")
        if name in files and files[name] not in out:
            for other in IMPORT.findall(files[name].read_text(encoding="utf-8")):
                add(other, (*below, name))
            out.append(files[name])
    for name in files:
        add(name)
    return out


class Red(Exception):
    pass


def built_files():
    """{file: (size, time of change)} for everything that lake has built for this checkout and its packages. Folders and files can be links here."""
    out = {}
    for top, wanted in ((ROOT / ".lake/build", ""), *((p, "/.lake/build") for p in (ROOT / ".lake/packages").glob("*"))):
        for folder, below, files in os.walk(top, followlinks=True):
            below[:] = [d for d in below if d != ".git"]
            if wanted in folder.removeprefix(str(top)):
                for f in files:
                    path = os.path.join(folder, f)
                    seen = os.stat(path, follow_symlinks=os.path.exists(path))
                    out[path] = seen.st_size, seen.st_mtime_ns
    if not out:
        raise Red("there is no built library in .lake/build")
    return out


class Run:
    def __init__(self, out, whole, lean, path):
        self.out, self.whole, self.lean, self.path, self.lines, self.lock = out, whole, lean, path, [], threading.Lock()

    def say(self, line):
        with self.lock:
            self.lines.append(line)
            print(line, flush=True)

    def command(self, log, command, cwd=ROOT, env=None):
        done = subprocess.run(command, cwd=cwd, env=env, text=True, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        with open(log, "a", encoding="utf-8") as f:
            f.write(f"$ {shlex.join(map(str, command))}\n{done.stdout}\n[exit {done.returncode}]\n")
        return done.returncode, done.stdout

    def tool(self, log, name, *more, wrap=()):
        return self.command(log, [*wrap, sys.executable, "-B", "-m", f"tools.open_door.{name}", *map(str, more)])

    def program(self, name):
        return self.out / "programs" / name

    def build(self):
        folder = self.out / "programs"
        folder.mkdir()
        for f in [*EXAMPLES.glob("*.c"), HAND / "steps/steps.c"]:
            shutil.copy(f, folder)
        for name, command in BUILDS.items():
            status, said = self.command(self.out / "programs.log", ["sh", "-ec", command], cwd=folder)
            if status or not self.program(name).exists():
                self.say(f"RED {name}: gcc failed: {said[-300:]}")

    def written(self, work, log, elf, function, options, memory=None):
        """The files that the tools write: listing, paths, and the memory. If `paths` names more places for a cut, it gets them."""
        given, cuts = shlex.split(options), []
        base = ["--elf", elf, "--function", function]
        listed = [x for flag, value in zip(given, given[1:]) if flag in ("--constant", "--any-address", "--variable") for x in (flag, value)]
        if self.tool(log, "listing", *base, *listed, "--out", work)[0]:
            raise Red(f"listing of {function} failed")
        while True:
            status, said = self.tool(log, "paths", *base, *given, *cuts, "--out", work)
            more = re.search(r"add --cut (\d+(?: --cut \d+)*)", said)
            if not status:
                break
            if not more or len(cuts) > 200:
                raise Red(f"paths of {function} failed")
            cuts += ["--cut", *more[1].split()]
        while "--constant" in given:                    # `memory` reads the tables in its own description.
            at = given.index("--constant")
            del given[at:at + 2]
        if memory and self.tool(log, "memory", *base, *given, *cuts, "--memory", memory, "--out", work)[0]:
            raise Red(f"memory of {function} failed")

    def example(self, name, work, log):
        elf, options, _, callees, _ = RUNS[name]
        function = pathlib.PurePath(name).name
        for fn, _, cuts in (c.partition(' ') for c in callees):         # Its files come from its own row, if it has one.
            if fn in RUNS:
                self.example(fn, work, log)
            else:
                self.written(work, log, self.program(elf), fn, cuts)
        memory = EXAMPLES / name / f"{function}.mem"
        self.written(work, log, self.program(elf), function, options, memory if memory.exists() else None)
        (work / "OpenDoor" / function).mkdir(parents=True, exist_ok=True)
        for f in (EXAMPLES / name).glob("*.lean"):
            shutil.copy(f, work / "OpenDoor" / function)

    def compile(self, work, log, wrap):
        """Compile all files of the folder. Returns the first that Lean refuses."""
        env = {**os.environ, "LEAN_PATH": ":".join([*self.path, str(work)])}
        for f in in_order(work):
            status, said = self.command(log, [*wrap, self.lean, "-j1", "-M", "12000", "-o", f.with_suffix(".olean"), f], cwd=work, env=env)
            if status or re.search(r"declaration uses .?sorry", said):
                return f"{f.relative_to(work)} (exit {status})"

    def checkout(self, copy, log):
        """A checkout of the same commit for a tool that writes into it. The library in it is links, but new files find folders of their own. Returns the commit."""
        def git(*more, cwd=ROOT):
            status, said = self.command(log, ["git", *map(str, more)], cwd=cwd)
            if status:
                raise Red(f"`git {more[0]}` failed: this row needs a git checkout")
            return said.strip()
        head = git("rev-parse", "HEAD")
        if git("status", "--porcelain", "--untracked-files=no"):
            raise Red("this checkout has changes that are not committed, and this row runs on the commit")
        git("clone", "-q", "--shared", "--no-checkout", ROOT, copy)
        git("checkout", "-q", "--detach", head, cwd=copy)
        for kind in ("lib/lean", "ir"):
            old, new = ROOT / ".lake/build" / kind, copy / ".lake/build" / kind
            for inner in ("", "CertiFFI", "CertiFFI/Programs"):
                (new / inner).mkdir(parents=True, exist_ok=True)
                for f in sorted((old / inner).glob("*")):
                    if f.relative_to(old).as_posix() not in ("CertiFFI", "CertiFFI/Programs"):
                        (new / f.relative_to(old)).symlink_to(f.resolve())
        (copy / ".lake/packages").symlink_to((ROOT / ".lake/packages").resolve())
        return head

    def matrix(self, name, work, log, wrap):
        """Run the command of the page. Returns the files that ran, how it ended, whether that is right, and the program.
        If something in the library were out of date, lake would build it again and write it through the links into the library of this checkout. So the library is compared afterwards."""
        elf, first = MATRIX[name]
        library = built_files()
        copy = work / "checkout"
        head = self.checkout(copy, log)
        author = (EXAMPLES / name / f"{name}.lean").relative_to(ROOT)
        env = {**os.environ, "LEAN_NUM_THREADS": "1", "LAKE_ARTIFACT_CACHE": "false", "PYTHONDONTWRITEBYTECODE": "1"}
        status, said = self.command(log, [*wrap, sys.executable, "-B", "-m", "tools.walk_gen.safety.matrix", "--head", head, "--by-hand", "--elf", self.program(elf), "--author", author, "--out", work / "out"], cwd=copy, env=env)
        if changed := sorted(f for f, _ in library.items() ^ built_files().items()):
            raise Red(f"{len(set(changed))} files of the built library changed while this ran, {changed[0]} for one. Build it again before you use it")
        good = status == 0 and said.split("\n")[0].strip() == first and FROM_OUTSIDE in said
        return [(ROOT / author, copy / author)], f"matrix --by-hand: exit {status}, {said.strip().split(chr(10))[0][:80]!r}", good, f"{elf} {hashlib.sha256(self.program(elf).read_bytes()).hexdigest()[:16]}, no letter"

    def index(self, work, log, wrap):
        """Build the index of lemmas and search it, as the page says. Nothing else notices a name in core.txt that the library doesn't have."""
        status, said = self.tool(log, "index", "build", "--out", work / "index", wrap=wrap)
        if not status:
            status, said = self.tool(log, "index", "find", work / "index", "ret", "--core")
        good = not status and re.search(r"^[1-9]\d* found", said, re.MULTILINE)
        self.say(f"{'ok ' if good else 'RED'} index | build and find: exit {status}" + ("" if good else f", {(said.strip().splitlines() or ['nothing printed'])[-1][:160]!r}. See {log}"))

    def one(self, name, wrap):
        work, log = self.out / name, self.out / f"{name}.log"
        work.mkdir(parents=True)
        ran, note = [], ""
        try:
            if name == INDEX:
                return self.index(work, log, wrap)
            if name in MATRIX:
                ran, how, good, note = self.matrix(name, work, log, wrap)
            elif name in RUNS:
                elf, _, options, _, end = RUNS[name]
                self.example(name, work, log)
                function = pathlib.PurePath(name).name
                ran = [(f, work / "OpenDoor" / function / f.name) for f in sorted((EXAMPLES / name).glob("*.lean"))]
                digest, letter = hashlib.sha256(self.program(elf).read_bytes()).hexdigest(), EXAMPLES / name / "letter.md"
                note = f"{elf} {digest[:16]}" + (", as in the letter" if letter.exists() and digest in letter.read_text(encoding="utf-8") else ", no letter")
                if letter.exists() and digest not in letter.read_text(encoding="utf-8"):
                    raise Red(f"the letter names another file than {elf} {digest[:16]}. Another gcc?")
            else:
                files, steps, needs = PAGES[name]
                for fn, cuts in steps.items():
                    self.written(work, log, self.program("steps.elf"), fn, cuts)
                for other in needs:
                    self.example(other, work, log)
                for f in files:
                    if (HAND / f).is_dir():
                        shutil.copytree(HAND / f, work / pathlib.Path(f).name, ignore=lambda _, names: [n for n in names if n.endswith((".olean", ".ilean"))])
                        ran += [(g, work / pathlib.Path(f).name / g.relative_to(HAND / f)) for g in sorted((HAND / f).rglob("*.lean"))]
                    else:
                        shutil.copy(HAND / f, work)
                        ran.append((HAND / f, work / pathlib.Path(f).name))
            sums = [(f, hashlib.sha256(copy.read_bytes()).hexdigest()) for f, copy in ran]
            left, bad = set(), None
            if name in RUNS and self.whole and end:
                status, said = self.tool(log, "check", "--elf", self.program(elf), "--function", function, "--dir", work, *shlex.split(options), wrap=wrap)
                how, good = f"check {options}: exit {status}", status == ENDS[end][0] and f"VERDICT: {ENDS[end][1]}" in said.splitlines()
                # `check` reads only what Proof and Example import. It names the other files, and they are compiled here.
                left = set(re.findall(r"^NOT CHECKED, because neither Proof nor Example of \S+ imports it: (.+)$", said, re.MULTILINE))
                bad = self.compile(work, log, wrap) if good and left else None
            elif name not in MATRIX:
                bad = self.compile(work, log, wrap)
                how, good = "compiled only" + (f": Lean refuses {bad}" if bad else ""), not bad
            for (f, copy), (_, digest) in zip(ran, sums):
                if hashlib.sha256(f.read_bytes()).hexdigest() != digest:
                    raise Red(f"{f.relative_to(ROOT)} changed while this ran")
                fine, what = good, how
                if str(copy.relative_to(work)) in left:
                    fine, what = good and not bad, "not read by check, because nothing imports it; " + (f"Lean refuses {bad}" if bad else "compiled only" if good else "not compiled")
                self.say(f"{'ok ' if fine else 'RED'} {f.relative_to(HAND)} | sha256 {digest} | {what}" + (f" | {note}" if note else ""))
            if name in MATRIX and good:
                shutil.rmtree(work / "checkout")        # The library in it is only links.
        except (Red, OSError) as why:
            self.say(f"RED {name}: {why}. See {log}")


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", type=pathlib.Path, required=True, help="a new folder")
    ap.add_argument("--whole", action="store_true", help="run `check` where the example has one. About two hours on one core")
    ap.add_argument("--only", nargs="+", choices=[*RUNS, *PAGES, *MATRIX, INDEX], help="only these rows of the table")
    ap.add_argument("--wrap", action="append", help="put this before each command that starts Lean; once for each job at a time")
    opts = ap.parse_args(argv)
    from tools.open_door import check
    out = opts.out.resolve()
    out.mkdir()
    lean, path = check.lean_command(out)
    run = Run(out, opts.whole, lean, path)
    if not opts.only:
        for fault in table_faults():
            run.say("RED " + fault)
    run.build()
    jobs = queue.Queue()
    for name in opts.only or [*RUNS, *PAGES, *MATRIX, INDEX]:
        jobs.put(name)

    def work(wrap):
        while True:
            try:
                name = jobs.get_nowait()
            except queue.Empty:
                return
            try:
                run.one(name, wrap)
            except Exception as why:                # One broken row must be red and must not end the others.
                run.say(f"RED {name}: {why!r}")
    threads = [threading.Thread(target=work, args=(shlex.split(w),)) for w in opts.wrap or [""]]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    red = sum(line.startswith("RED") for line in run.lines)
    good = sum(line.startswith("ok ") for line in run.lines)
    run.say(f"{good} files ok, {red} red" + (", only the rows asked for" if opts.only else f", {len(lean_files())} files below docs/"))
    (out / "list.txt").write_text("\n".join(run.lines) + "\n", encoding="utf-8")
    return 1 if red or not good else 0


if __name__ == "__main__":
    sys.exit(main())
