# SPDX-License-Identifier: Apache-2.0
"""Check a proof by hand: compile every file, sealed, then let a program of the tool judge what Lean has made of it.

    python3 -B -m tools.open_door.check --elf F --function NAME --dir DIR

DIR/OpenDoor/NAME.lean and DIR/OpenDoor/NAME/{Paths,Proof,Example}.lean must exist. DIR/OpenDoor/NAME/Memory.lean, which
the command `memory` writes, is compiled and judged with them if it is there: it must be what `memory` writes for the
description in its head, and if it states `Within`, OpenDoor.NAME.position must prove that for the same model. The main theorem is
OpenDoor.NAME.result, the example is OpenDoor.NAME.Example.runs.

A long proof may stand in further files DIR/OpenDoor/NAME/X.lean. They belong to the check if Proof or Example imports them, also through
each other, and each is treated like Proof.lean: the same refused words, compiled here from its source, judged with the others. X has
letters, digits and _ only. Paths, Memory and Model import none of them. A file that nobody imports is named as NOT CHECKED. The judging
program still reads the whole proof in one run.

With --joint, descriptions of called functions can stand once for several statements, in files DIR/OpenDoor/Shared/X.lean. Proof, Example and further files may
import them; nothing else is needed. A shared file imports only the library and other shared files, holds only definitions and theorems, and declares only names
under OpenDoor.Shared.X. These files are compiled first, in a folder in which nothing else of the author stands. The answer names each with its sum, and says
which descriptions of the header are taken from them as they stand.

With --joint --form-only the check reads the form of the statement alone, before there is a proof: write `sorry` as the proof of `result`. It says whether the
statement can be judged, prints it, and proves nothing. Its first and last line are `FORM ONLY: nothing is proved`, there is no verdict, and the exit code is 5. A
form that is refused ends with code 1 and VERDICT: refused. Without the option `sorry` is refused everywhere.

The exit code is 0 if the proof is accepted, 4 if it is accepted, but its statement rests on an assumption (CONDITIONAL),
1 if it is refused or something went wrong, and 2 for wrong options. The last line says the same for scripts:
VERDICT: checked, VERDICT: conditional or VERDICT: refused. If the user has written the statement and it is not one of the forms of the
library, the code is 6, and the last line is VERDICT: statement by the user, checked. If the statement says that the function can arrive at a trap (--trap),
the code is 7, and the last line is VERDICT: can arrive at a trap, checked, or VERDICT: no covered call returns, checked. With 6 and 7 the line ends with "conditional"
in place of "checked" if the statement rests on an assumption. VERDICT: not judged, also with code 1, means that Lean or
the judging program ended before there was an answer: that is no judgment on the proof. If the two don't agree, or the line is missing, nothing was
checked. None of these codes means a pass of the tool. Codes 0, 4, 6 and 7 mean that judge.lean has found:

* a new kernel accepts every declaration of these files, and of Memory.lean if there is one, on top of the library;
* OpenDoor.NAME.code holds the address and the instructions of the function in the program file, decoded as the library
  decodes them, and the alignments that listing.py finds;
* the statement of `result` names this code, `result` is among the theorems below `runs`, and the type of `runs` is not of
  the form "if ..., then ...". What `runs` says, and whether the statement says something useful about the code, is for a reader to see;
* the conditions of `result` can hold together: OpenDoor.NAME.Example.can_hold proves it. The judge builds the type that this theorem
  must have and prints it when the theorem is missing. Not needed for Memory.Certified and
  Memory.CertifiedVector, which hold such a proof themselves;
* both rest on the three standard axioms only.

A function that calls others: give --callee NAME for each function that it reaches, also through other callees. Each
needs its own four files in DIR. They are compiled in the same run, before those of the caller; the code of each is
compared with the same program file, and each must pass this check itself, `can_hold` included. With callees, every statement must be
one of the nine claims of the library that take a list of called codes (Scalar, Calls, ArrayCalls, Memory.Works, Memory.WorksSigned,
Memory.Chained, Memory.Certified, Memory.WorksVector, Memory.CertifiedVector) about its own code, with no premises; the caller's list must be written out and
hold every callee: `Calls 64 code [g.code] ...`, not `∀ plan E s, ...` and not a definition of your own around it.
A call through a register (BLR, BR) is named in the output: the tool does not know where it leads.
Without --callee each call is only named, in the first lines and at the end: its code was not compared.
A statement that names that code is refused. With --callee every
function must be given, or named with --never as for paths: then it brings no files, and its calls are named in the same way.

Give --assumed NAME instead for a callee without a proof here: it brings only OpenDoor/NAME.lean and its Paths, and its
claim is a premise of `result`. Each premise must be one of the same claims except Memory.WorksSigned, about the code of an assumed callee,
written out in place, not behind a definition of your own, and only one for each such callee. They are printed as
assumptions, with the sentence that nobody has shown that they can be true, unless Example.can_hold proves that they are
true and that all conditions can hold. For now `result` itself must be Scalar, Calls or ArrayCalls: the other six
claims are refused with --assumed. The example is then the library's own form of "the claim is not empty", `Example.satisfiable`, and
the last lines say CHECKED, CONDITIONAL on NAME, NOT A PASS.
A premise promises more than a result: V0 to V31, FPCR and other registers are as before, and nothing runs but the codes that
it names. So the check reads the code of each assumed function, and of all that it reaches (`follow`), and refuses a premise
that this code can break: an instruction that signs or checks the return address, one without a listing, a load or store of a
vector register, a system instruction, BR or BLR, ADR or ADRP, a call given with --never. The judge refuses one whose list of
called codes is too short, that keeps a register which is written, or that is a
Scalar about a function that uses data. That the premise is true is not shown by this.

Give --library NAME for memcpy, memset or memcmp of the C library, whose code nobody has proved (--library NAME=memcpy if the
program file has another name for it). It brings no files. The statement then assumes the library's contract at the address
of the call, by the premise `Claim.Library.AssumedAt`, and ends with `EndedLibrary`. The check compares the address and all
BLs to it with the program file, and asks for Example.can_hold. Without --library a statement that speaks of assumed library
functions is refused. The verdict says CONDITIONAL and names the functions. Not together with --callee or --assumed.
A call through the dynamic linker is refused: its first call may run the loader. Link the program with -static. (With --joint it is allowed if the loader fills the table of addresses at the start and closes it for writing: -z relro -z now.)
A program with fixed addresses that uses shared libraries is read, if every place that the loader writes lies outside its code (constants.py).

Give --constant NAME for each table or text of the program file that the function reads, in the order in which the statement
names them; --constant NAME=ADDRESS:BYTES if the file has no symbol for it, or more than one. The statement must then be
Memory.CertifiedWith with the empty list of assumed functions, load address 0 and these constants, written out in place. This
script reads the bytes from the program file, and the kernel compares. It refuses memory that can be written, a page that
another segment shares, and bytes of the code (constants.py). Without --constant a statement that depends on such bytes in the
words of the library is refused. Together with --callee, each proved callee may read a subset of these constants, and every constant is checked
against the code of every called function too. Not yet together with --assumed or --library, or with --callee and --never at once. In a file that Linux may load at any address not together with --callee either.

Give --variable NAME for each variable of the program that the function reads or changes, in the order in which the statement names them; --variable NAME=ADDRESS if
the file has several of that name. The statement must then be Memory.CertifiedVars with load address 0 and these variables, written out in place. This script reads name,
address and size from the symbol table (variables.py), and the kernel compares. --constant may stand beside it. Not yet together with --callee, --assumed, --library or
--never, with a function that signs its return address, or in a file that Linux may load at any address.

Give --joint if the statement is `Claim.Joint.CertifiedJoint`, one claim that holds everything a function needs at once. What this version accepts of it stands in `jointOpen` in judge.lean.
A name of the claim that it does not accept is refused, and the message says which. An example is docs/by-hand/examples/text_size.

With --joint a call or jump through a register may lead into the compared code. If the caller passes the pointer, `points := [(PLACE, 0x...)]` in the header says which function, table or
variable of the file it holds; `lands := [0x...]` names each instruction of the compared code at which such a call or jump may arrive, also one in the middle of a function, as a switch
makes it. Give the function behind the pointer with --callee. The judge compares both lists with the file, and the first line of the result names them, for they are conditions. A file that is
built for BTI is refused, and so is a function with system calls beside `lands`. The rules for the proof are in JointClaimLand.lean of the library.
If a function is reached by a call or jump to its name and through a pointer, too, check sees only the first way. If it then ends with a jump into an assumed function, the
proof of the way through the pointer can fail, and no message says why. With --joint a function may also call itself. Then `stack` counts all levels together.
Two functions that call each other pass, too, but so far only a unit test has seen that, no real proof.

--assumed has a second form. If the description in NAME's Memory.lean says `assumes F`, the statement assumes F by a description of its own:
DIR/OpenDoor/F/Memory.lean, which `memory --assumed` writes, and DIR/OpenDoor/F/Model.lean, in which the author says what F does. Give
--assumed F for each, in the order of the description. The statement must be Memory.CertifiedWith (`memory --example` writes it), and this
script takes the address of F and all calls of it from the program file. The verdict says CONDITIONAL. Nobody compares the
model with the code of F; what a plain look at that code shows is printed as a remark. Not together with --callee, --library, --constant or --never.

A function with a STACK GUARD in a file that Linux may load at any address, or one that calls such a function: give --never __stack_chk_fail. The
statement must be Memory.CertifiedGuarded. This script finds the slot, the place in the file into which the loader writes the address of the guard, in the
relocations, and hands it to the judge as `guard:SLOT`. With callees it adds `guard-reads:NAME,...` for the functions that read the guard themselves, and for
each callee `callee-reaches:NAME:NAME,...` for all functions that this one reaches. The judge asks for the claim of the guard wherever it is needed.
Wrong statements for tests: tricks_guard.py. In a program with fixed addresses the claim is Claim.Guarded,
or the joint claim with --joint and --never __stack_chk_fail: there this script finds the slot in the bytes of the file (stack_guard.fixed).

It is not a pass of the tool. Nothing here judges whether the statement says what was asked for.

SEALED. Lean runs commands in a file while it compiles it, and somebody who looks for a way can hide such a command from the list of refused words.
So Lean gets a new copy of the files, and before it starts, it gives up the network, new processes and every file but this copy, Lean, the
library and the system's own libraries (sealed.py). It can write only into a new empty folder. The judging program runs outside, and reads only a text of what was compiled. This
needs Linux 6.2 or later. Where it does not work, nothing starts, unless you write --not-sealed. Do that only with files that you trust. The seal protects your
computer, not the proof: that is decided by Lean's kernel, and by the comparison with your program file. It protects only while this command runs:
if you open a proof file in an editor or compile it yourself, its code runs without the seal.
"""
import argparse
import contextlib
import functools
import hashlib
import io
import json
import os
import pathlib
import re
import signal
import struct
import subprocess
import sys
import tempfile
import traceback

PARTS = ("Paths", "Proof", "Example")
COMPILED = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")       # What Lean can write for one file.
# No further file of the author has one of these names, also not with other capitals: on some computers that is the same file.
RESERVED = ("Paths", "Memory", "Model", "Proof", "Example")
SHARED = "Shared"        # The folder of the descriptions that several statements use, beside those of the functions.
MOST_BYTES = 16384      # Of all constants together. The judge gets them on its command line, where Linux allows 128 KiB for one argument.
# A list of attributes in which nothing but these stands, also no comment and no text in quotes.
ATTRIBUTE = (r"[ \t\r\n]*(?:(?:local|scoped)[ \t\r\n]+)?-?(?:simp|instance|default_instance|reducible|semireducible|irreducible|inline|noinline|always_inline|"
             r"expose|no_expose|ext|congr|refl|symm|trans|coe|norm_cast|push_cast|match_pattern|elab_as_elim|grind)"
             r"(?:[ \t\r\n]*(?:=>|_=_|=_|[←→↑↓=])|[ \t\r\n]+(?:low|mid|high|[0-9]+))*[ \t\r\n]*")
ATTRIBUTES = rf"\[{ATTRIBUTE}(?:,{ATTRIBUTE})*\]"
# Words that run code while Lean reads the file, change what Lean reads, or go around the kernel. No proof needs them.
REFUSED = re.compile(r"(?P<word>(?:run_cmd|run_elab|run_meta|run_tac|by_elab|elab|elab_rules|macro|macro_rules|syntax|binder_predicate|"
                     r"declare_syntax_cat|initialize|builtin_initialize|unsafe|implemented_by|extern|csimp|native_decide|"
                     r"bv_decide|axiom|sorry|admit|(?:[A-Za-z_][A-Za-z0-9_'!?]*)?simproc(?:_decl)?|(?:[A-Za-z_][A-Za-z0-9_'!?]*)?grind_propagator|show_panel_widgets|"
                     r"declare_simp_like_tactic|def_eval_config_item|test_extern|register_(?:builtin_option|option|parser_alias|sym_d?simp|"
                     r"(?:sym_simp|simp|grind|label)_attr|linter_set|tactic_tag|error_explanation)|[A-Za-z_][A-Za-z0-9_'!?]*_elab(?:_legacy)?|(?:[A-Za-z_][A-Za-z0-9_'!?]*)?parser|(?:[A-Za-z_][A-Za-z0-9_'!?]*)?delab|(?:[A-Za-z_][A-Za-z0-9_'!?]*)?unexpander|(?:[A-Za-z_][A-Za-z0-9_'!?]*)?formatter|(?:[A-Za-z_][A-Za-z0-9_'!?]*)?parenthesizer|"
                     # Many attributes register a function of the author as a part of Lean. Only those that can't are let through.
                     rf"attribute(?![ \t\r\n]*{ATTRIBUTES}))(?![A-Za-z0-9_'!?]))|#eval|#widget|skipKernelTC|ofReduceBool|@(?=\[)(?!{ATTRIBUTES})[^\x00-\x1f]{{0,60}}")
# One plain name from a space on, up to such a word: Lean reads both as one name, for example `OpenDoor.module_initialize`. Behind any
# other sign Lean can start afresh: it reads `..run_cmd` and `1run_cmd` as two words.
IN_A_NAME = re.compile(r"(?:[A-Za-z_][A-Za-z0-9_'!?]*\.)*(?:[A-Za-z_][A-Za-z0-9_'!?]*)?")


# The files in front of Memory.lean. What stands in them must not change how Lean reads it, so these words are refused there, too.
HELPERS = ("Paths", "Model")
IN_HELPERS = re.compile(r"(?P<word>(?:notation[0-9]*|infix[lr]?|prefix|postfix|instance|default_instance|unif_hint|export|deriving|scoped|class|coe|attribute)"
                        r"(?![A-Za-z0-9_'!?]))|@\[")
# Whole lines that `paths` writes. The attribute is local: it ends with the file. An older `paths` wrote the last line. Lean refuses it now, and then
# this command says to run `paths` again.
WRITTEN = ("@[expose] public noncomputable section", "attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts",
           "attribute [local instance] SveV1Closed.step_StepFacts")
ONLY = "This file may hold only what `paths` and `states` write, and theorems: it must not change how Lean reads a text or a number. Take the line out."


def refused(text, words=REFUSED, but=()):
    """The first word in `text` that `words` finds and that is no part of a name, or None. `but`: words that are let through."""
    for found in words.finditer(text):
        if found[0] in but:
            continue
        at = start = found.start()
        while at and text[at - 1] not in " \t\r\n":
            at -= 1
        if not found["word"] or at == start or not IN_A_NAME.fullmatch(text, at, start):
            return found[0]
    return None


HEAD = re.compile(r"\s*(?:(?:module|prelude)\b|(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?((?:«[^»]*»|[\w.'!?])+))")
ROOT = pathlib.Path(__file__).resolve().parents[2]
JUDGE = pathlib.Path(__file__).resolve().with_name("judge.lean")
sys.path.insert(0, str(ROOT))
from tools.open_door import constants, exceptions, listing, more_forms, naming, sealed, shapes, shifted, stack_guard, states, stubs, trap_ends, variables, vectors  # noqa: E402
from tools.walk_gen.encodings import PROTECTION  # noqa: E402
from tools.walk_gen.safety.certification import BOUNDS  # noqa: E402


def function(data, name, asked=(), callees=()):
    """Address and 32-bit words of one function, read with the standard library only (ELF64, little-endian)."""
    if shifted.movable(data):
        try:
            if asked:
                file, at, words = shifted.raw_function(data, name)
                found = constants_of(data, asked, [(name, at, len(words))])
                shifted.alone(name, words, at, [(c.at, len(c.raw)) for c in found], file)
                return at, words
            return shifted.function(data, name, callees=callees)
        except ValueError as why:
            raise SystemExit(f"ERROR: {why}") from None
    if data[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<HH", data, 16) != (2, 183):
        raise SystemExit("ERROR: not a little-endian ELF64 program for AArch64 with fixed addresses")
    start, = struct.unpack_from("<Q", data, 40)
    size, count = struct.unpack_from("<HH", data, 58)
    heads = [struct.unpack_from("<IIQQQQIIQQ", data, start + i * size) for i in range(count)]
    found = set()
    for head in heads:
        if head[1] != 2:
            continue
        names = heads[head[6]][4]
        for at in range(head[4], head[4] + head[5], 24):
            label, info, _, section, value, length = struct.unpack_from("<IBBHQQ", data, at)
            text = data[names + label:data.index(b"\0", names + label)]
            if text == name.encode() and info & 15 == 2 and 0 < section < count:
                found.add((section, value, length))
    if isinstance(name, naming.Named):
        found = {naming.choose(data, name)[:3]}
    if len(found) != 1:
        raise SystemExit(f"ERROR: the program file has {len(found) or 'no'} function{'s' if len(found) > 1 else ''} named {name}")
    section, value, length = found.pop()
    if not length:
        raise SystemExit(f"ERROR: {naming.no_length(name)}")
    head = heads[section]
    if head[1] != 1 or not head[2] & 4 or length % 4 or not head[3] <= value <= value + length <= head[3] + head[5]:
        raise SystemExit(f"ERROR: {name} does not lie in one code section")
    offset = head[4] + value - head[3]
    words = list(struct.unpack_from(f"<{length // 4}I", data, offset))
    try:
        constants.code(data, name, value, words)
    except ValueError as why:
        raise SystemExit(f"ERROR: {why}") from None
    return value, words


def imports(text):
    """The modules that a Lean file imports. Like Lean, this reads only the head of the file, up to the first other word,
    and passes over comments, which can be nested."""
    plain, depth, at = [], 0, 0
    while found := re.compile(r"/-|-/" if depth else r"«[^»]*»|/-|--[^\n]*").search(text, at):
        if not depth:
            plain += [text[at:found.start()], found[0] if found[0][0] == "«" else " "]
        depth += {"/-": 1, "-/": -1}.get(found[0], 0)
        at = found.end()
    plain, names, at = "".join(plain) + ("" if depth else text[at:]), [], 0
    while found := HEAD.match(plain, at):
        names += [re.sub(r"«([\w.']*)»", r"\1", found[1])] if found[1] else []
        at = found.end()
    return names


# Lake is asked for these without their names, or they come with Lean, or `only_own` looks at them.
KNOWN = ("OpenDoor", "CertiFFI", "Init", "Std", "Lean", "Lake")
EXPORT = pathlib.Path(__file__).resolve().with_name("as_text.lean")
CLOSED = ("SEALED: while Lean works on these files, code in them has no network, can't start another process, can read only them, Lean, the library and the system's own libraries, and can write only "
          "into a new empty folder.")
OPEN = "NOT SEALED, as you asked with --not-sealed: Lean runs the code in these files with all your rights. Do this only with files that you trust."


def current_library(files=()):
    """Stop unless the compiled library belongs to the sources of this checkout. `lake env` builds nothing, so without
    this an old library would be used in silence, for example after an update. `--no-build` only looks. The default target
    holds all of CertiFFI. Of the projects below it, it holds only what CertiFFI uses. So lake is asked for what `files` import, too."""
    def ask(*modules):
        done = subprocess.run(["lake", "build", "--no-build", *modules], cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        return done.returncode, done.stdout[-3000:]
    status, said = ask()
    if status == 3:               # What lake answers if it would have to build something.
        raise SystemExit('ERROR: The library is not built, or not up to date. Run the last four commands under "Building" in docs/BUILDING.md '
                         "first. Only what has changed is built again; the first time this can take hours.")
    if status != 0:
        raise SystemExit("ERROR: lake build --no-build failed in this checkout:\n" + said)
    more = sorted({m for file in files for m in imports(file.read_text(encoding="utf-8"))
                   if m.split(".")[0] not in KNOWN})
    status, said = ask(*more) if more else (0, "")
    if status == 3:
        raise SystemExit("ERROR: Your files import modules that are not built, or not up to date. Run this first: lake build " + " ".join(more))
    if status != 0:
        errors = "\n".join(line for line in said.splitlines() if line.startswith("error:"))
        raise SystemExit(f"ERROR: lake can't check the modules that your files import ({', '.join(more)}). Is each name right? "
                         f"lake says: {errors or said}")


def lean_command(folder, files=()):
    """The lean of this checkout and the folders of its built library."""
    current_library(files)
    done = subprocess.run(["lake", "env", "printenv", "LEAN", "LEAN_PATH"], cwd=ROOT, text=True, capture_output=True)
    if done.returncode != 0 or len(done.stdout.split()) != 2:
        raise SystemExit("ERROR: lake env failed in this checkout:\n" + done.stderr)
    lean, path = done.stdout.split()
    return lean, path.split(":")


def asked(command, folder):
    """The program behind --lean and its folders of compiled modules, without DIR. The command itself, for example `lake env lean`, starts other programs, and in
    the seal nothing can do that. So it runs once, here, on a file of this tool, and says what it would start."""
    done = subprocess.run([*command, "--run", str(EXPORT)], cwd=ROOT, text=True, capture_output=True, stdin=subprocess.DEVNULL)
    lines = done.stdout.splitlines()
    if done.returncode or len(lines) < 2:
        raise SystemExit("ERROR: the command after --lean does not run lean:\n" + (done.stdout + done.stderr)[-3000:])
    places = [(ROOT / place).resolve() for place in lines[-1].split(":") if place]
    return lines[-2], [str(place) for place in places if place != folder]


class Lean:
    """Lean on files of somebody else: sealed, or with --not-sealed as an ordinary program. `path`: the library, never DIR."""
    def __init__(self, program, path, closed=True, minutes=60, memory=12000):
        self.program, self.path, self.closed, self.seconds, self.memory = program, path, closed, 60 * minutes, memory

    def outside(self):
        """The command for the judging program. It has the library on its path and no file of the author."""
        # PURGE_DELAY: Lean gives memory back at once. For a long proof that is more than a gigabyte less.
        return ["env", f"LEAN_PATH={':'.join(self.path)}", "MIMALLOC_PURGE_DELAY=0", self.program]

    def start(self, folder, read, args, goal=None, names=()):
        """Lean with `args(out)`, where `out` is a file in a new folder. It can read `folder` and `read`. If it ends well, the files `names` go beside `goal`."""
        with tempfile.TemporaryDirectory() as new:
            given = args(str(pathlib.Path(new) / goal.name) if goal else None)
            if self.closed:
                try:
                    status, said = sealed.run(self.program, given, folder, new, [folder, *read], [*self.path, folder], self.seconds, self.memory,
                                              {k: os.environ[k] for k in ("LEAN_NUM_THREADS",) if k in os.environ})
                except sealed.NotSealed as why:
                    raise SystemExit(f"NOT CHECKED: this computer can't seal Lean: {why}.\nLean runs code in a proof file while it compiles the file, so it was not "
                                     "started. If you trust these files, for example because they are your own, add --not-sealed.") from None
            else:
                done = subprocess.run(["env", f"LEAN_PATH={':'.join([*self.path, str(folder)])}", self.program, *given], cwd=folder, stdin=subprocess.DEVNULL,
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                status, said = done.returncode, sealed.plain(done.stdout.decode("utf-8", "replace"))
            if goal and not status:
                try:
                    sealed.take(new, names, goal.parent)
                except sealed.NotSealed as why:
                    raise SystemExit(f"NOT CHECKED: Lean left something behind that is no compiled file: {why}") from None
            return status, said



def run(command, folder, file, *more):
    if isinstance(command, Lean):
        goal, rest = None, list(more)
        if "-o" in rest:
            at = rest.index("-o")
            goal = pathlib.Path(rest[at + 1])
            del rest[at:at + 2]
        return command.start(folder, [file], lambda out: [str(file), *rest, *(["-o", out] if goal else [])], goal, [goal.stem + end for end in COMPILED] if goal else ())
    done = subprocess.run([*command, str(file), *more], cwd=folder, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.returncode, done.stdout


def quoted(text):
    """Words of Lean, each line with a mark in front: a message can hold any text of the author."""
    return "\n".join("  | " + line for line in text.strip("\n").split("\n"))


def as_text(command, folder, modules, goal):
    """Write the constants of these compiled modules to `goal`, as text."""
    if isinstance(command, Lean):
        status, said = command.start(folder, [EXPORT], lambda out: ["--run", str(EXPORT), out, *modules], goal, [goal.name])
    else:
        status, said = run([*command, "--run"], folder, EXPORT, str(goal), *modules)
    if status:
        raise SystemExit(f"NOT CHECKED: Lean can't load the compiled files together:\n{quoted(said[-3000:])}")


def imported(command, folder, file):
    """The modules that a file imports, as Lean itself reads its head. This loads nothing and runs nothing of the file."""
    status, text = run(command, folder, file, "--deps-json")
    try:
        answer, = json.loads(text.strip().splitlines()[-1])["imports"]
        names = [row["module"] for row in answer["result"]["imports"]]
        if status or answer["errors"]:
            raise ValueError
    except (IndexError, KeyError, TypeError, ValueError):
        raise SystemExit(f"NOT CHECKED: Lean can't say what {file.relative_to(folder)} imports:\n{quoted(text[-3000:])}")
    return names


def for_judge(command, folder, modules, place, imports_of=None):
    """What judge.lean reads in the folder `place`: the text of these modules, and what each imports."""
    said = imports_of or {m: imported(command, folder, folder.joinpath(*m.split(".")).with_suffix(".lean")) for m in modules}
    (place / "imports").write_text("".join(" ".join([m, *said[m]]) + "\n" for m in modules), encoding="utf-8")
    as_text(command, folder, modules, place / "text")


def passed_over(lines, i):
    """Whether line i of Paths.lean or a further file is the one macro line that `paths` writes, with an `open` behind it, as `paths` writes it. It lets Lean
    prove a bound by calculation, ends with its file, and changes no statement. A line behind it with `|`, also behind a comment, would add to it."""
    return lines[i] == BOUNDS and next((line for line in lines[i + 1:] if line.strip()), "").startswith("open ")


def proof_files(folder, name):
    """Proof.lean, Example.lean and the further files of the author that they import, also through each other, each behind what it imports."""
    base, done, way = folder / "OpenDoor" / name, [], []

    def visit(part):
        file = base / f"{part}.lean"
        if file in done:
            return
        if part in way:
            raise SystemExit(f"NOT CHECKED: these files import each other in a circle: {' -> '.join([*way[way.index(part):], part])}. Nothing was compiled")
        if not file.is_file():
            raise SystemExit(f"ERROR: missing: {file.relative_to(folder)}")
        way.append(part)
        for module in imports(file.read_text(encoding="utf-8")):
            other = module.removeprefix(f"OpenDoor.{name}.")
            if other == module or other in ("Paths", "Memory", "Model"):        # only_own says whether it may be imported.
                continue
            if other not in ("Proof", "Example"):
                if not re.fullmatch(r"[A-Za-z0-9_]+", other):
                    raise SystemExit(f"NOT CHECKED: {file.relative_to(folder)} imports {module}. The name of a further file has letters, digits and _ only")
                if same := next((x for x in (*RESERVED, *(f.stem for f in done), *way) if x != other and x.lower() == other.lower()), None):
                    raise SystemExit(f"NOT CHECKED: {file.relative_to(folder)} imports {module}. That differs from {same} only in capitals. Choose another name")
            visit(other)
        way.pop()
        done.append(file)
    visit("Proof")
    visit("Example")
    return done


def further(folder, name, files):
    """The names of the further files of this function among `files`."""
    return [file.stem for file in files if file.parent == folder / "OpenDoor" / name and file.stem not in RESERVED]


def shared_name(module):
    """X for `OpenDoor.Shared.X`, else None. X can be anything here."""
    front = f"OpenDoor.{SHARED}."
    return module.removeprefix(front) if module.startswith(front) else None


def shared_files(folder, files, functions):
    """The files OpenDoor/Shared/X.lean that `files` import, also through each other, each behind what it imports. `functions`: those of this check. If one of them has the
    name `Shared`, the folder is its own, and there are no shared files."""
    if SHARED in functions:
        return []
    base, done, way = folder / "OpenDoor" / SHARED, [], []

    def visit(name, by):
        place, file = by.relative_to(folder), base / f"{name}.lean"
        if file in done:
            return
        if not re.fullmatch(r"[A-Za-z0-9_]+", name):
            raise SystemExit(f"NOT CHECKED: {place} imports OpenDoor.{SHARED}.{name}. The name of a shared file has letters, digits and _ only")
        if name in way:
            raise SystemExit(f"NOT CHECKED: these shared files import each other in a circle: {' -> '.join([*way[way.index(name):], name])}. Nothing was compiled")
        if same := next((x for x in (*RESERVED, *(f.stem for f in done), *way) if x.lower() == name.lower()), None):
            raise SystemExit(f"NOT CHECKED: {place} imports OpenDoor.{SHARED}.{name}. " + (f"{same} is a file of a function, so no shared file can have this name" if same in RESERVED else f"That differs from {same} only in capitals") + ". Choose another name")
        if not file.is_file():
            raise SystemExit(f"ERROR: missing: {file.relative_to(folder)}, which {place} imports")
        text = file.read_text(encoding="utf-8")
        if word := refused(text) or refused("\n".join(x for x in text.split("\n") if x not in WRITTEN), IN_HELPERS):
            raise SystemExit(f"NOT CHECKED: {file.relative_to(folder)} contains `{word}`. A shared file may hold only definitions and theorems: every statement that imports it must read it in the same way. "
                             "This check refuses the word, also in a comment. If it is a name of your own, rename it.")
        way.append(name)
        for module in imports(text):
            other = shared_name(module)
            if other is not None:
                visit(other, file)
            elif module.split(".")[0] == "OpenDoor":
                raise SystemExit(f"NOT CHECKED: {file.relative_to(folder)} imports {module}. A shared file may import only the library and other shared files, or it could mean something else in another check")
        way.pop()
        done.append(file)
    for file in files:
        for module in imports(file.read_text(encoding="utf-8")):
            if (name := shared_name(module)) is not None:
                visit(name, file)
    return done


def size_of_line(result):
    """The warning about `sizeOf` in a condition. For linked memory shapes.py has said it already, beside the numbers of the nodes."""
    if not result.get("size_of") or (result.get("shape") or {}).get("size_of"):
        return ""
    return ("\nATTENTION: A condition (`allowed`) uses `sizeOf`. In Lean that is not a number of bytes: for a list or a structure it also adds up the numbers that stand in it. "
            "So a limit on it can leave out a call only because a large number stands in its memory. Count with `length`. "
            "If `sizeOf` stands there only as the measure by which Lean sees that a recursion ends, `sizeOf` itself leaves out nothing.\n")


def unread(folder, name, files):
    """The Lean files in the folder of this function that are not among `files`."""
    return [str(file.relative_to(folder)) for file in sorted((folder / "OpenDoor" / name).rglob("*.lean")) if file not in files]


def sources(folder, name, parts=PARTS, gaps=False):
    """The files of a function, in the order in which Lean compiles them; Memory.lean of the command `memory` behind Paths.lean, if there is one. This is
    the only list: the refused words, the compiling and the judging program take the files from it.
    An assumed callee has only the first two, and one that is assumed by its description (no `parts`) Memory.lean and Model.lean.
    `gaps`: `sorry` is let through (--form-only), in Proof, Example and further files."""
    base = folder / "OpenDoor"
    files = [base / f"{name}.lean", *(base / name / f"{part}.lean" for part in parts if part not in ("Proof", "Example"))]
    memory = base / name / "Memory.lean"
    if not parts:           # Assumed by its description.
        files = [memory, base / name / "Model.lean"]
    if len(parts) > 1:
        files += [*([memory] if memory.is_file() else []), *proof_files(folder, name)]
    more = further(folder, name, files)
    for file in files:
        if not file.is_file():
            raise SystemExit(f"ERROR: missing: {file.relative_to(folder)}")
        # NAME.lean is compared with what `listing` writes. Of the macro line that `paths` writes, only the whole line is passed over.
        lines = file.read_text(encoding="utf-8").split("\n")
        steps = file.parent == base / name and file.stem in ("Paths", *more)
        # The other one is the tactic `flat_NAME` of `states`, only in Paths.lean and only if its whole part is as `states` writes it.
        flat = states.flat_line("\n".join(lines), name) if steps and file.stem == "Paths" else None
        text = "\n".join(line for i, line in enumerate(lines) if i != flat and not (steps and passed_over(lines, i)))
        if (file != files[0] or not parts) and (word := refused(text, but=("sorry",) if gaps and file.parent == base / name and file.stem not in ("Paths", "Memory") else ())):
            advice = " If it is a name of your own, rename it. That changes nothing in what you prove."
            if word == "macro_rules" and BOUNDS in text.split("\n"):
                advice = (" The macro line that `paths` writes stands here in a place where it isn't allowed. Put it directly in front of a line that begins with `open `." if steps else
                          " The macro line that `paths` writes is allowed only in Paths.lean and in further files that you import, not here.")
            if word == "macro" and 'macro "flat_' in text:
                advice = (" The line with the tactic that `states` writes is allowed only in Paths.lean, once, and only if everything behind the heading of `states` stands "
                          f"there as the command writes it. Take it out of other files, and run `python3 -B -m tools.open_door.states --function {name} --out DIR` again, with the folder that you gave with --dir.")
            raise SystemExit(f"NOT CHECKED: {file.relative_to(folder)} contains `{word}`. This check refuses the word, also in a comment.{advice}")
        if file != files[0] and file.stem in HELPERS and (word := refused("\n".join(x for x in text.split("\n") if x not in WRITTEN), IN_HELPERS)):
            what = "an attribute that `paths` does not write" if word in ("attribute", "@[") else f"the word `{word}`"
            only = ONLY if parts else ONLY.replace("what `paths` and `states` write, and theorems", "definitions and theorems")
            raise SystemExit(f"NOT CHECKED: {file.relative_to(folder)} contains {what}. {only}")
    return files


def described(files, name, assumes=None):
    """The description in the head of Memory.lean, the file that this check compiles alone for it, and what a reader must know about its arrays. None without this file.
    `assumes`: what memory_ways.assumed_calls found of the functions that it assumes, or the name of such a function's own file."""
    for file in files:
        if file.name == "Memory.lean" and file.parent.name == name:
            from tools.open_door import memory
            text = file.read_text(encoding="utf-8")
            try:
                lines, alone = memory.compared(name, text, assumes)
                m = memory.read(memory.source_in(text))
                return lines, alone, [*memory.behind_null(m), *memory.signed_lengths(m)]
            except SystemExit as why:
                raise SystemExit(f"NOT CHECKED: OpenDoor/{name}/Memory.lean: {str(why).removeprefix('ERROR: ')}") from None
    return None


def assumed_by_description(folder, name, given):
    """The functions behind `assumes` in the description of NAME's Memory.lean, in its order. [] without such a file or such a word."""
    file = folder / "OpenDoor" / name / "Memory.lean"
    if not file.is_file():
        return []
    from tools.open_door import memory
    try:
        assumes = memory.assumes_of(file.read_text(encoding="utf-8"))
    except SystemExit as why:
        raise SystemExit(f"NOT CHECKED: OpenDoor/{name}/Memory.lean: {str(why).removeprefix('ERROR: ')}") from None
    if assumes and list(given) != assumes:
        raise SystemExit(f"NOT CHECKED: the description of {name} says `assumes {' '.join(assumes)}`. Give {' '.join('--assumed ' + c for c in assumes)}, "
                         "in this order and nothing else, so that everybody sees on the command line what is only assumed")
    return assumes


def strangers(folder):
    """Compiled modules that could stand in for one of Lean or of the library."""
    return [p for p in folder.rglob("*.olean*") if p.relative_to(folder).parts[0] != "OpenDoor"]


def only_own(command, folder, files, whole=()):
    """Stop before Lean compiles anything, unless `files` import only each other and modules that don't stand in DIR. Loading a compiled
    module can run code of its author. Lean itself says what a file imports: --deps-json reads the head and loads nothing.
    `whole`: the assumed functions whose Memory.lean `described` has compared to the last character. Only such a function's own Model.lean may import it.
    Returns what each module imports. The judging program needs that, and must not take it from a compiled file."""
    if found := strangers(folder):
        raise SystemExit(f"NOT CHECKED: {found[0]} is a compiled file outside OpenDoor/. Remove it")
    own = {file.relative_to(folder).with_suffix("").parts for file in files}
    found = {}
    for file in files:
        names = found[".".join(file.relative_to(folder).with_suffix("").parts)] = imported(command, folder, file)
        for name in names:
            # A part in «» can hold a dot or a slash: `OpenDoor.«f.0»` and `OpenDoor.f.«0»` are two files.
            parts = tuple(a or b for a, b in re.findall(r"«([^»]*)»|([^.«»]+)", name))
            if parts not in own and parts[:2] == ("OpenDoor", SHARED) and parts[:2] not in own:
                raise SystemExit(f"NOT CHECKED: {file.relative_to(folder)} imports {name}. Shared descriptions go only with --joint, and only into Proof, Example, further files and other shared files. Nothing was compiled")
            if parts not in own and (parts[:1] in ((), ("OpenDoor",)) or "«" in name or folder.joinpath(*parts[:-1], parts[-1] + ".olean").exists()):
                raise SystemExit(f"NOT CHECKED: {file.relative_to(folder)} imports {name}, which is not one of the files of this check. Nothing was compiled")
            described_by = file.stem == "Model" and file.parent.name in whole and parts == ("OpenDoor", file.parent.name, "Memory")
            if file.stem in HELPERS and file.parent != folder / "OpenDoor" and len(parts) > 2 and parts in own and parts[-1] not in HELPERS and not described_by:
                raise SystemExit(f"NOT CHECKED: {file.relative_to(folder)} imports {name}. {ONLY}")
            # `current_library` asks lake only for what `imports` finds. A module that it misses could be an old one.
            if parts[0] not in KNOWN and name not in imports(file.read_text(encoding="utf-8")):
                raise SystemExit(f"NOT CHECKED: {file.relative_to(folder)} imports {name} in a form that this check can't read. Write it as `import {name}`, on a line of its own")
    return found


def through_registers(data, name, asked=(), callees=()):
    """The instructions of a function that call or jump to an address in a register (BLR, BR), by number."""
    _, words = function(data, name, asked, callees)
    rows, _ = listing.rows_of(name, words)
    return [i for i, row in enumerate(rows) if row is not None and row.tag in ("br", "blr")]


CLAIMS = "CertiFFI.Card.Entry.CallSafety.Claim."
# These claims say: there is a run with this result. Any other name gets the careful words, also a new one: `Memory.EveryRun`
# says more, `Memory.WhenInterrupted` is about interrupted calls, and a `Satisfiable` says nothing of a run.
ONE_RUN = frozenset(CLAIMS + n for n in (
    "Scalar", "Exact", "Frame", "Calls", "Array", "ArrayLoop", "NumberLoop", "Tables", "TwoArrays", "Search", "SearchTwo", "Records",
    "InPlace", "Writes", "Updates", "Overlap", "ArrayCalls", "ReadsBlocks", "Memory.Works", "Memory.Chained", "Memory.Certified", "Memory.ShapeCertified", "Memory.WorksWith", "Memory.CertifiedWith", "Memory.WorksGuarded", "Memory.CertifiedGuarded", "Guarded",
    "Memory.WorksVector", "Memory.CertifiedVector", "FrameSigned", "Memory.WorksSigned", "Memory.WorksVars", "Memory.CertifiedVars", "Joint.CertifiedJoint"))
SIGNED = frozenset(CLAIMS + n for n in ("FrameSigned", "Memory.WorksSigned"))
VECTOR = frozenset(CLAIMS + n for n in ("Memory.WorksVector", "Memory.CertifiedVector"))
RESULTS = ("none", "integer", "pointer")


def uses_vectors(data, name, asked=(), callees=()):
    """The numbers of the instructions that use vector registers."""
    return [i for i, row in enumerate(listing.rows_of(name, function(data, name, asked, callees)[1])[0]) if listing.is_vector(row)]


def ask_for_result(name, used):
    who = (f"{name} uses vector registers" if name in used else f"{name} reaches {listed(used)}, and there vector registers are used" if used else
           f"the statement about {name} is the library's claim for functions with vector registers")
    raise SystemExit(f"NOT CHECKED: {who}. C returns double, float and vectors in v0, and the library's claims say "
                     "nothing about v0, so a wrong result would not be seen. Look at its declaration and add --result none, "
                     f"--result integer or --result pointer. If {name} returns double, float, a vector or a struct made of these, "
                     "it can't be checked here.")


def order_lines(codes):
    """The agreed sentences about instructions that order accesses for other threads, and about prefetches, for each function that has one.
    `codes`: {name: its instruction words}."""
    out = []
    for f, words in codes.items():
        rows = listing.rows_of(f, words)[0]
        if said := more_forms.sentences(row.form for row in rows if vectors.is_single(row)):
            out += [f"ABOUT THE INSTRUCTIONS OF {listing.printed(f)}. Say this in your answer, too:", *(f"- {text}" for text in said)]
    return out


def vector_lines(claim, used, result):
    """What a proof about a function with vector registers does not cover (D4580). `used`: the functions that use them. The library's other
    claims promise that V0 to V31 are as before, and that is then proved."""
    if claim not in VECTOR and (claim or not used):
        return []
    own = claim not in VECTOR
    return ["VECTOR REGISTERS. Say this in your answer, too:",
            ("- Your statement is not the library's claim for vector registers. Read in it what it asks and promises about them. The library's claim says:"
             if own else "- The program must be allowed to run vector instructions. Ordinary Linux programs are, most kernel code is not."),
            "- After the call only the lower halves of v8 to v15 (d8 to d15) are sure to be as before. v0 to v7, v16 to v31 and the upper halves "
            "of v8 to v15 may hold anything.",
            "- Nothing is said about the registers FPCR and FPSR. For example, a comparison of doubles where one is a NaN can set a bit in FPSR.",
            "- Copies of the data can stay in these registers after the return, also of secret data.",
            f"- The theorem does not say what v0 holds, so if the C function returns double, float, a vector or a struct made of these, this result says nothing about it. You said with --result: {result}. "
            "Nobody has checked this against the declaration of the function.",
            "- A function that calls this one needs a statement that allows for changed vector registers." if own else
            "- As a rule, a function that calls this one needs this claim text, too."]


def limits(claim, assumed=(), shown=False, signed=False, room=(), system=(), exits=(), ends=(), never=False):
    """What a proof by hand does not cover (D4482). `claim`: the name of the library's claim that the statement applies, or "".
    `shown`: the judge has checked that the conditions can hold together; "but_assumed": all but those about assumed functions.
    `room`: assumed functions at a fixed place, for which the example of the joint claim shows only that some instruction stands there. `system`: assumed functions that may make system calls.
    `exits`: functions at whose first instruction the statement may end. `ends`: called functions that may end the program instead of coming back. `never`: no call comes back, each one ends at one of `exits`."""
    lines = ["WHAT THIS DOES NOT COVER. Say it in your answer, too:"]
    if claim.startswith(CLAIMS) and claim.endswith("Satisfiable"):
        lines.insert(0, "This statement says only that a start state exists. It says nothing about what the function does.")
    if claim in ONE_RUN:
        end = f"to {' or '.join(exits)}, with what the statement says there" if never else f"to the return, with this result, or to {' or '.join(exits)}, with what the statement says there" if exits else "to the return, with this result"
        end += f", or to a call of {' or '.join(ends)} that does not come back" if ends else ""
        there = (f"there is a run from the first instruction {end}, whatever {listed(system)} answer{'s' if len(system) == 1 else ''} within {'its description' if len(system) == 1 else 'their descriptions'}, and without an interruption in the code "
                 "that was compared." if system else f"there is a run without interruption from the first instruction {end}.")
        lines += [f"- {'If the assumptions above hold, the' if assumed else 'The'} theorem says: for every call that meets its conditions {there} "
                  "It does not say that every run goes this way."
                  + (" Shown is that at least one start state meets the other conditions. That the assumption can hold in such a state isn't shown." if shown == "but_assumed" else
                     " Shown is that at least one start state meets the conditions. It can be a special one, such as an empty array." if shown else "")
                  + (f" For {listed(room)} it shows only that some instruction stands at the start of each: not that it is the real code, and not that the assumption holds in this call." if room else ""),
                  "- Interrupted calls. On Linux an interrupt can come at any time. For a call that is stopped by an interrupt, a page "
                  f"fault or a signal{' in the code that was compared' if system else ''}, this check shows nothing. That is a limit of the proof, not a fault found in the function."]
    else:
        lines += [f"- Every run. {'What the statement says is shown only if the assumptions above hold. ' if assumed else ''}"
                  "If your statement says only that there is a run with this result, then it does not say that every run goes this way.",
                  "- Interrupted calls. On Linux an interrupt can come at any time. If your statement does not speak of them itself, this "
                  "check shows nothing for a call that is stopped by an interrupt, a page fault or a signal. That is a limit of the "
                  "proof, not a fault found in the function."]
    return lines + [
        "- Anything that the statement does not say. If it does not say that a register or some memory is unchanged, don't say so either.",
        "- Time. A number of instructions is not a time. Nothing here shows that the function is constant-time.",
        "CONDITIONS. " + ("The theorem says something about a call only if these hold, and this command does not check them. "
                          if claim in ONE_RUN else
                          "The library's claims say something about a call only if these hold. A statement of your own may ask for "
                          "more or less: read its premises. This command does not check the conditions. ")
        + "They are only a selection: read \"What a pass means and assumes\" in docs/MATRIX.md.",
        "- The program does not run in a virtual machine, as on many rented servers.",
        "- The processor has FEAT_LSE2 and not FEAT_MTE2. On Linux, look at the line Features in /proc/cpuinfo: if uscat is missing "
        "or mte is there, this condition does not hold.",
        "- No interrupt is waiting when the function starts, and no debugger is active.",
        "- The code is in memory at its address, with exactly the bytes in the file. All pages that the call uses are in memory "
        "when it begins, and those that it writes are writable.",
        "- All memory that the statement names ends at or below address 2^55, and so does the stack if the function may use it. The return address lies below it, too. "
        "So a call is not covered if the return address, or a pointer to such memory, has a tag in its top byte.",
        "- No other thread, other process, signal handler or device changes the code, or memory that the function reads or writes. "
        "If another thread changes other memory during the call, 'as before' means only that this function did not change it. That is how to read the result; it is not proved."] + (
        [f"- {'The function, or one that it calls,' if signed and (claim in SIGNED or claim in (CLAIMS + 'Memory.CertifiedGuarded', CLAIMS + 'Joint.CertifiedJoint')) else 'The function' if claim in SIGNED else 'A called function'} signs its return address. The chip signs with the method QARMA3, not with QARMA5 or a method of its maker, and neither the "
         "system nor the firmware stops these instructions. Read \"Branch protection\" in docs/MATRIX.md.",
         "- The return address is an ordinary one: all bits above the address space of the program are 0."] if claim in SIGNED or signed else [])


def register_lines(data, names, asked=(), callees=()):
    return [f"Instruction {i} of {n} calls or jumps to an address in a register. The tool does not know where it leads, "
            "and no code was compared for it." for n in names for i in through_registers(data, n, asked, callees)]


def shown_lines(result):
    """Below the example: what shows that the conditions can hold together, and for which conditions nothing does."""
    by = result.get("shown_by")
    if not by:
        return []
    return [f"Shown by {'the theorem itself' if by == 'certified' else 'Example.can_hold'}: at least one start state of the library's model meets all "
            f"conditions of the statement together{', except those named here' if by == 'without' else ''}. A condition inside its end isn't covered.",
            *(["NOT SHOWN: that these conditions can hold, alone or together with the others: " + "; ".join(result["left_out"])
               + ". If they can't, the theorem says nothing about any call."] if by == "without" else []),
            "What the example above says is not checked. Read it."]


CONDITIONAL = 4        # The exit code. 3 means PROVISIONAL in the tool for passes.
# 7: the function can arrive at a trap (trap_ends.CODE).
FORM_ONLY = 5          # The exit code of --form-only if the form fits. Its first and last line, in place of a verdict:
OWN_STATEMENT = 6      # The exit code if the statement is not one of the library's claims, with an assumption or without.
NOTHING_PROVED = "FORM ONLY: nothing is proved"
REPEATED = "If the example above rests on the same assumption, it doesn't show that such a run exists."
NOT_THIS_FILE = "This doesn't show that what is assumed is true for your program file."


class Own(int):
    """The exit code for a statement that the user has written. `conditional`: it rests on an assumption."""

    def __new__(cls, conditional):
        code = super().__new__(cls, OWN_STATEMENT)
        code.conditional = bool(conditional)
        return code

    def lines(self):
        """The origin of the statement and the verdict. They say where the statement comes from, not how good it is."""
        return ("STATEMENT: written by the user, not one of the forms of CertiFFI. Lean accepts its proof for the compared code"
                + (", under the assumptions named above." if self.conditional else "."),
                f"VERDICT: statement by the user, {'conditional' if self.conditional else 'checked'}")


def call_lines(name, gone, book={}):
    """What a reader must know of the calls whose code was not compared. `gone` is the third result of paths.reached."""
    out = [f"{'The function' if fn == name else 'The callee ' + fn} calls "
           + (f"itself at instruction {i}." if naming.called(dict(names=other.split(" or "), address=at), [fn], book) else f"{other} at instruction {i}. Its code was not compared.")
           for (fn, i), (other, at) in sorted(gone.items(), key=lambda x: (x[0][0] != name, x[0]))]
    if out:
        out.append("The statement says something about runs that come to such a call only if it names the code of the called function "
                   "or assumes what that function does. Look for this in the statement. "
                   "The statement says nothing about an input that its conditions leave out, not even that the program stops.")
    return out


CONTRACTS = ("memcpy", "memset", "memcmp")


def library_calls(elf, name, chosen):
    """The assumed library functions {name: (contract, address, how the program file names it, BLs by number)}. `chosen` holds
    NAME or NAME=CONTRACT. Refused: what the program file doesn't show, and what the assumption can't mean."""
    wanted = {}
    for text in chosen:
        given, _, contract = text.partition("=")
        contract = contract or given
        if contract not in CONTRACTS:
            raise SystemExit(f"ERROR: --library {text}: the library has contracts for {', '.join(CONTRACTS)} only. If {given} is one of them "
                             f"under another name, write --library {given}={CONTRACTS[0]}")
        if given in wanted:
            raise SystemExit(f"ERROR: --library {given} is given twice")
        wanted[given] = contract
    if not wanted:
        return {}
    data = elf.read_bytes()
    sections, segments = listing.tables(data)
    entries, picked, found = {}, {}, {}
    listing.linked._symbols(data, sections, set(), entries, picked)
    address, words = function(data, name)
    calls = listing.describe(elf, name)[0]["calls"]
    for call in calls:
        at = call["address"]
        # A second name at the stub does not count. For a function of another library the name comes from the entry for the loader. For an IFUNC the entry
        # gives the address of its chooser, and the symbol table the name.
        names, stub = entries.get(at, set()), listing.linked._stub(data, sections, segments, picked, at)
        other = stubs.name(constants.Fixed(data), at) if constants.with_loader(data) and not stub else None
        if other is not None and (mine := sorted(wanted.keys() & {other, *names})):
            raise SystemExit(f"ERROR: --library {mine[0]}: instruction {call['index']} of {name} calls the stub of {other}, a function of another library. This claim does not support that. The joint claim takes this: check --joint, see docs/by-hand/joint-claim.md")
        mine = sorted(wanted.keys() & (set(stub) or names))
        if not mine:
            continue
        if len(mine) > 1:
            raise SystemExit(f"ERROR: --library: {' and '.join(mine)} are names of one address. Give one of them")
        given = mine[0]
        if call["tail"]:
            raise SystemExit(f"ERROR: instruction {call['index']} of {name} goes to {given} by a plain branch (a tail call). That isn't supported here. The joint claim takes this: check --joint, see docs/by-hand/joint-claim.md")
        if address <= at < address + 4 * len(words):
            raise SystemExit(f"ERROR: {given} lies inside {name}")
        try:
            listing.in_memory(data, sections, segments, given, at, bool(stub))
        except ValueError as why:
            raise SystemExit(f"ERROR: --library {given}: {why}") from None
        how = "a function with this name" if not stub else "the linker's stub of an IFUNC with this name: the program picks the code when it starts"
        old = found.setdefault(given, (wanted[given], at, how, []))
        if old[1] != at:
            raise SystemExit(f"ERROR: {name} calls {given} at two addresses, {old[1]:#x} and {at:#x}. That isn't supported here")
        old[3].append(call["index"])
    for given in wanted:
        if given not in found:
            far = [f"instruction {c['index']} calls {c['address']:#x}" for c in calls if not entries.get(c["address"])]
            raise SystemExit(f"ERROR: --library {given}: the program file shows no call of {given} in {name}" + (
                f". These calls go to addresses without a name: {', '.join(far)}. If the program is linked dynamically, the first such call may run "
                "the loader, and then the assumption is false. Link it with -static" if far else ""))
    return found


def listed(names):
    return " and ".join(filter(None, [", ".join(names[:-1]), names[-1]]))


def nobody_proved(names):
    """What stands in the first line of a result that rests on assumptions, behind NOT A PASS."""
    return (f". Nobody has proved the assumption about {names[0]}. If it is false" if len(names) == 1 else
            f". Nobody has proved the assumptions about {listed(names)}. If one of them is false") + ", this result says NOTHING."


SYSTEM = ("mrs", "msr", "msrImm", "sb")      # Not the read of the thread register: this is a single instruction, see more_forms.py.
MOST_FUNCTIONS = 400        # that `look` reads behind one assumed function


def branch(start, i, word):
    """Where a conditional branch goes: b.cond, bc.cond, cbz, cbnz, tbz, tbnz. None for any other instruction. `start`: the address of the function, `i`: the number of the instruction."""
    if word & 0xFF000000 == 0x54000000 or word & 0x7E000000 == 0x34000000:
        return start + 4 * (i + (word >> 5 & ((1 << 19) - 1)) - ((word >> 5 & (1 << 18)) << 1))
    if word & 0x7E000000 == 0x36000000:
        return start + 4 * (i + (word >> 5 & 0x3FFF) - ((word >> 5 & 0x2000) << 1))
    return None


def look(elf, name, stack, system=False, stop=lambda name: False, seen_all=None, own_memory=False):
    """What a plain look at the code of an assumed function, and of all that it calls, shows against the assumption. It never refuses,
    and it can't see everything: finding nothing proves nothing. `system`: the assumption allows system calls. `stop`: names of functions that the look
    does not enter. `seen_all`: a dict that gets `found`, {kind: places}, and `whole`: whether the look has read everything that it came to.
    `own_memory`: the assumption lets the function have memory of its own (OWN MEMORY in the answer of --joint)."""
    data = elf.read_bytes()
    tables = listing.tables(data)
    entries = {}
    listing.linked._symbols(data, tables[0], set(), entries, {})
    found, todo, seen, unread = {}, [name], set(), []

    def note(kind, fn, i):
        found.setdefault(kind, []).append(f"instruction {i} of {fn}")

    takes, calls = {}, {}
    while todo and len(seen) < MOST_FUNCTIONS:
        fn = todo.pop()
        if fn in seen:
            continue
        seen.add(fn)
        try:
            address, words = function(data, fn)
        except SystemExit:
            unread.append(fn)
            continue
        own, below = 0, calls.setdefault(fn, set())
        for i, word in enumerate(words):
            if word & 0xFFE0001F == 0xD4000001:
                note("system", fn, i)
            elif word & 0xFFF00000 in (0xD5300000, 0xD5100000):
                note("register", fn, i)
            elif word & 0xFFFFFC1F in (0xD61F0000, 0xD63F0000) or word & 0xFEDFF800 == 0xD61F0800:      # br, blr, and those with a signature
                note("jump", fn, i)
            elif word & 0x9F000000 in (0x90000000, 0x10000000) or word & 0x3B000000 == 0x18000000:      # adrp, adr, ldr of a literal
                note("data", fn, i)
            elif word & 0xFF8003FF == 0xD10003FF:                             # sub sp, sp, #imm
                own += (word >> 10 & 0xFFF) << (12 if word >> 22 & 1 else 0)
            elif word & 0xFFC003E0 in (0xA98003E0, 0x6D8003E0) and word >> 21 & 1:    # stp ..., [sp, #-n]!
                own += 8 * (128 - (word >> 15 & 0x7F))
            elif word & 0xFFC003E0 == 0xAD8003E0 and word >> 21 & 1:          # stp q, q, [sp, #-n]!
                own += 16 * (128 - (word >> 15 & 0x7F))
            elif word & 0xFFE00FE0 in (0xF8000FE0, 0xFC000FE0) and word >> 20 & 1:    # str ..., [sp, #-n]!
                own += 512 - (word >> 12 & 0x1FF)
            elif word & 0xFFE00FE0 == 0x3C800FE0 and word >> 20 & 1:           # str q, [sp, #-n]!
                own += 512 - (word >> 12 & 0x1FF)
            elif word & 0xFFE003FF == 0xCB2003FF:                             # sub sp, sp, xN
                note("amount", fn, i)
            off = None
            if word >> 26 in (0b100101, 0b000101):                            # bl, b
                off = (word & 0x3FFFFFF) - ((word & 0x2000000) << 1)
            elif word & 0xFF000000 == 0x54000000 or word & 0x7E000000 == 0x34000000:      # b.cond, bc.cond, cbz, cbnz
                off = (word >> 5 & ((1 << 19) - 1)) - ((word >> 5 & (1 << 18)) << 1)
            elif word & 0x7E000000 == 0x36000000:                             # tbz, tbnz
                off = (word >> 5 & 0x3FFF) - ((word >> 5 & 0x2000) << 1)
            if off is not None:
                at = address + 4 * (i + off)
                if address <= at < address + 4 * len(words):
                    if word >> 26 == 0b100101:
                        below.add(fn)
                else:
                    names = sorted(entries.get(at, ()))
                    if names and any(map(stop, names)):
                        continue
                    if names:
                        todo.append(names[0])
                        below.add(names[0])
                    else:
                        note("nameless", fn, i)
        takes[fn] = own
    if seen_all is not None:
        seen_all.update(found=found, whole=not unread and not todo and not {"jump", "nameless"} & {*found})
    if unread and name in unread:
        return [f"{name} has no code that this look can read."]
    def deep(fn, above=()):
        """The stack of `fn` and of the longest way of calls below it. None if a function comes back to itself."""
        if fn in above:
            return None
        if fn not in sums:
            under = [deep(g, (*above, fn)) for g in sorted(calls.get(fn, ()))]
            sums[fn] = None if None in under else takes.get(fn, 0) + max(under, default=0)
        return sums[fn]
    sums = {}
    total = deep(name)
    said = {"system": "a system call. The assumption allows that" if system else "a system call. The assumption says that there is none. For each call that comes there it is false",
            "register": "reads or writes a system register, for example the one behind which `errno` lies. The assumption says that no such place changes",
            "data": "takes the address of data in the program file. " + ("The assumption is false if the function changes data there that its description doesn't name and that isn't its OWN MEMORY, see above, or if data there makes it answer something that the description does not allow" if own_memory else
                                                                       "If it changes data there that the description does not name, or if data there makes it answer something that the description does not allow, the assumption is false"),
            "jump": "jumps or calls through a register. This look can't follow it",
            "amount": "takes an amount of stack that stands in a register. This look can't add it up",
            "nameless": "calls or jumps to code without a name. This look can't follow it"}
    lines = [f"{said[kind][0].upper()}{said[kind][1:]}: {', '.join(at[:3])}{f' and {len(at) - 3} more' if len(at) > 3 else ''}." for kind in said if (at := found.get(kind))]
    if total is None:
        lines.append("A function comes back to itself through its calls. This look can't add up the stack that they take.")
    elif total > stack:
        lines.append(f"The instructions of {name} that take stack, and those of what it calls, add up to {total} bytes along the longest way of calls, and its description allows {stack}. "
                     "If it writes below the allowed bytes, the assumption is false.")
    if len(seen) == MOST_FUNCTIONS and todo:
        lines.append(f"This look stopped after {MOST_FUNCTIONS} functions.")
    if unread:
        lines.append(f"Not read: {', '.join(sorted(unread)[:5])}{' and others' if len(unread) > 5 else ''}.")
    lines = lines or ["It shows none of these: system calls, system registers, addresses of program data, jumps and calls through a register, code without a name, "
                      "more stack along the calls than the description allows, an amount of stack that stands in a register."]
    return [f"This look read {len(seen)} function{'s' if len(seen) > 1 else ''}. " + lines[0], *lines[1:]]


# Behind the claim if a called function is assumed by a description: `EndedLibrary` promises less than `Ended`.
LESS_SAID = ("This statement says less than that section. NOT said: that X18, V0 to V7, V16 to V31, the upper halves of V8 to V15, FPCR, FPSR, DIT, SSBS "
             "and the thread pointers are as before, and which data the assumed functions read. "
             "If your function returns a double, a float or a vector, this statement says nothing about that value.")


def described_lines(elf, name, found):
    """The part of the verdict about functions that are assumed by a description. `found`: the judge's answer about them."""
    out = []
    for x in found:
        f, sites = x["function"], [(at - x["start"]) // 4 for at in x["sites"]]
        out += [f"ASSUMED, NOT PROVED: {f} at {x['address']:#x} does what OpenDoor.{f}.model says, in each call that {name} makes (instruction{'s' if len(sites) > 1 else ''} {', '.join(map(str, sites))}):",
                *("  " + line for line in x["model"].splitlines()),
                f"  Assumed as well: {f} comes back (so no C++ exception leaves it). It makes no system call. It keeps the registers that every function has to keep. Outside its own stack it changes only what its description "
                f"lets it write, so nothing like `errno` or a counter of its own. Padding between the fields stays as it was. Its answer depends only on the arguments that its description names, and on the described contents. "
                f"It changes at most {x['stack']} bytes below the stack pointer. Many real functions break this, and no proof here notices.",
                f"  A PLAIN LOOK AT THE CODE of {f}, and of what it calls. This is a remark, not a check:",
                *("    " + line for line in look(elf, f, x["stack"]))]
    return out


def follow(elf, assumed, given, never=(), book={}):
    """{assumed function: (the functions it reaches, the registers that they write, whether they use data)}. Of x19 to x30
    only those that a function writes and never loads back from the stack: the others are saved and restored. An assumption
    promises more than a result: V0 to V31, FPCR and other registers are as before, and nothing runs but the codes that it names.
    So this stops if the code of an assumed function, or of one that it reaches, can break this or can't be followed. What it
    can't see: a wrong value, a stack that is too small, an address that comes from an argument or from memory."""
    def stop(c, g, i, why):
        raise SystemExit(f"ERROR: --assumed {c}: instruction {i} of {g}: {why} If an assumption is false, the statement says nothing.")

    found, raw = {}, elf.read_bytes()
    for c in assumed:
        reached, writes, data, todo = [], set(), False, [c]
        while todo:
            g = todo.pop()
            if g in reached:
                continue
            reached.append(g)
            try:
                report, _ = listing.describe(elf, g)
            except ValueError as exc:
                raise SystemExit(f"ERROR: {g}: {exc}") from None
            back = {r for row in report["instructions"] if (d := row.get("data")) and not d["store"] and d["base"] in ("sp", "x29") for r in d["registers"]}
            for row in report["instructions"]:
                i, op = row["index"], row["op"]
                signs = PROTECTION.get(int(row["word"], 16), "bti")
                if not signs.startswith("bti"):                     # bti changes nothing that a claim speaks of, and needs no condition.
                    stop(c, g, i, f"this is {signs}, so {g} signs or checks its return address. The assumption promises that {c} comes back "
                                  "with x30 as before. With this instruction that holds only under the conditions in docs/MATRIX.md, "
                                  "\"Branch protection\", and no claim that can be assumed here has a place for them.")
                if op is None:
                    why, = [gap["why"] for gap in report["gaps"] if gap["index"] == i and gap["blocks"] == "listing"]
                    stop(c, g, i, f"{why}. Nobody can see here whether it changes something that the assumption promises to keep, for example V0 to V31.")
                if op.startswith(vectors.PREFIX):
                    stop(c, g, i, "it uses a vector register. The assumption can promise that V0 to V31 are as before, and that is false if they are "
                                  "changed. Without the right to run vector instructions the call does not even return. Assumed functions with vector "
                                  "registers are not supported yet: prove this one, and give it with --callee.")
                if op.startswith(vectors.SINGLE):
                    stop(c, g, i, f"assumed functions with this instruction ({op.removeprefix(vectors.SINGLE)}) are not supported yet: prove this one, and give it with --callee.")
                if op in SYSTEM:
                    stop(c, g, i, f"this is a system instruction ({op}). The assumption promises a run without such an instruction, so it would be false.")
                if op in ("br", "blr"):
                    stop(c, g, i, "this jump or call goes to an address in a register. Nobody can see here what runs there.")
                if op in ("adr", "adrp"):
                    stop(c, g, i, "it takes the address of something in the program file. The assumption can't allow the function to use data there. If the "
                                  "function uses any, the assumption is false.")
                if row["reads"] is None:
                    stop(c, g, i, f"the library does not say which registers this instruction ({op}) writes. Nobody can see here whether it "
                                  "changes something that the assumption promises to keep.")
                # What a called function writes is read from its own code, not from the calling convention.
                changed = {r for r in row["writes"] if r != "sp"} if op != "bl" else {"x30"}
                writes |= {int(r[1:]) for r in changed if int(r[1:]) <= 18 or r not in back}
                data |= row["data"] is not None
            for call in report["calls"]:
                names = call["names"]
                if any(n in names or n == f"{call['address']:#x}" for n in never):
                    stop(c, g, call["index"], f"it calls {' or '.join(names) or hex(call['address'])}, which is given with --never. Nobody proves for an "
                                              "assumed function that no run comes there.")
                # A call without a name, or by a jump at the end, is refused by paths.reached. Nothing is `given` beside a description.
                if not (goes := naming.called(call, given, book)[:1]) and names and given:
                    naming.ask(raw, c, call, given)
                todo += goes or names[:1]
            # The claims speak of runs that come back to the caller: some way must lead to `ret` through x30. A way that leaves
            # the function at its end or through another register is none.
            rows, seen, ways = report["instructions"], set(), [0]
            while ways:
                if (i := ways.pop()) not in seen and 0 <= i < len(rows):
                    seen.add(i)
                    ways += [i + 1] if rows[i]["op"] == "bl" else rows[i]["next"]
            for i in sorted(seen):
                if rows[i]["op"] == "ret" and rows[i]["fields"] != [30]:
                    stop(c, g, i, "it returns through another register than x30. The assumption promises a return to the caller, and nobody can see "
                                  "here where this one goes.")
                if i + 1 == len(rows) and rows[i]["op"] not in ("jump", "ret"):
                    stop(c, g, i, "this is the last instruction of the function, and it is no return and no jump. So the function may run on behind it. "
                                  "Nobody can see here what runs there.")
            if not any(rows[i]["op"] == "ret" for i in seen) and not any(call["tail"] for call in report["calls"]):
                raise SystemExit(f"ERROR: --assumed {c}: no way through {g} leads to a return. The assumption promises that the function returns, so it "
                                 "would be false. If an assumption is false, the statement says nothing.")
        found[c] = reached[1:], sorted(writes), data
    return found


def reports(elf):
    """What `describe` says of a function of this file, or None if it can't read it. Each function is read only once."""
    @functools.cache
    def read(_, fn):
        try:
            return listing.describe(elf, fn)[0]
        except ValueError:
            return None
    return lambda fn: read(naming.spelled(fn), fn)      # An own name can be the name of another function, too.


def no_way_back(report, fn, path=()):
    """Why no recorded run of the library can go into `fn` and come back, or None if this check sees no reason. `Recorded` asks of each
    instruction that runs that the library has a name for it and that it is no system instruction (Retired.lean). Only such an
    instruction on every way counts here, not one for which only a ready step is missing."""
    if (known := report(fn)) is None:
        return None
    rows, stops, leaves = known["instructions"], {}, set()
    for row in rows:
        if row["op"] is None or row["op"] in SYSTEM:
            stops[row["index"]] = f"instruction {row['index']} of {fn} is " + (f"a system instruction ({row['op']})" if row["op"] else
                                                                               f"{int(row['word'], 16):#010x}, for which the library has no name")
        elif row["op"] in ("ret", "br"):
            leaves.add(row["index"])
    for call in known["calls"]:
        inner = no_way_back(report, call["names"][0], (*path, fn)) if call["names"] and call["names"][0] not in (*path, fn) else None
        if inner:
            stops[call["index"]] = f"instruction {call['index']} of {fn} calls {call['names'][0]}, and {inner}"
        elif call["tail"]:
            leaves.add(call["index"])
    met, seen, ways = [], set(), [0]
    while ways:
        if (i := ways.pop()) in seen:
            continue
        seen.add(i)
        if i in stops:
            met.append(i)
        elif i in leaves or not 0 <= i < len(rows):       # Nobody can see here what runs behind the last instruction.
            return None
        else:
            ways += [i + 1] if rows[i]["op"] in ("bl", "blr") else rows[i]["next"]
    if not met:
        return f"no way through {fn} leads to a return"
    return stops[min(met)] + (f", and every way through {fn} meets it" if len(met) == 1 else f", and every way through {fn} meets this one or another such instruction")


DEEP, SHOWN = 200, 5           # So many functions below the called ones are read at most, and so many get a line of their own.


def end_lines(report, name, order, book={}):
    """What a reader must know if the last instruction of a function can go on to the address behind it. `order`: its callees. `report`: see `reports`."""
    out = []
    for fn in (name, *order):
        if end := (report(fn) or {}).get("runs_on"):
            there = " or ".join(end["names"]) or f"{end['address']:#x}"
            out.append(f"Instruction {end['index']} is the last one of {fn}"
                       + (f", a call. If the called function returns, {fn} runs on into {there}." if end["call"] else f" and can run on into {there}.")
                       + ("" if naming.called(end, (name, *order), book) else " That code was not compared.")
                       + f" The statement says nothing about a run of {fn} that goes on there, unless it speaks of that code itself.")
    return out


def deeper(report, name, gone, never):
    """Functions that `name` reaches only through a called one, and that can't come back in a recorded run: [(names, function
    that calls it, the way, why)], the nearest first, and whether all were read. It doesn't look behind such a function. The calls of a
    function with an instruction without a name aren't known (`describe`), so this list can be too short."""
    # The names here are those of the program file, also for a function that has a name with `from`.
    seen, queue, found = {n.symbol if isinstance(n, naming.Named) else n for n in (name, *(n for n, _ in gone))}, [], []
    first = [(i, fn, other.split(" or ")) for (fn, i), (other, _) in sorted(gone.items())]
    seen |= {n for _, _, names in first for n in names}
    for i, fn, names in first:
        if not {*names} & {*never} and names[0] not in [g for g, _ in queue] and not no_way_back(report, names[0]):
            queue.append((names[0], (f"instruction {i} of {fn} calls {names[0]}",)))
    for at, (g, way) in enumerate(queue):
        if at == DEEP:
            return found, False
        for call in (report(g) or {"calls": []})["calls"]:
            if not call["names"] or seen & {*call["names"]}:
                continue
            seen |= {*call["names"]}
            fn = call["names"][0]
            there = (*way, f"instruction {call['index']} of {g} calls {fn}")
            if why := no_way_back(report, fn):
                found.append((" or ".join(call["names"]), g, there, why))
            else:
                queue.append((fn, there))
    return found, True


def deeper_lines(report, name, gone, never):
    found, whole = deeper(report, name, gone, never)
    lines = [f"ATTENTION: {c} can't come back in such a run (`Recorded`): {why}. {name} reaches it through other functions: {', and '.join(way)}. "
             f"An assumption that {c} comes back in such a run is false for this program file. This alone doesn't show that an assumption about {g} is false: "
             f"there may be a way through {g} without {c}." for c, g, way, why in found[:SHOWN]]
    if more := [c for c, _, _, _ in found[SHOWN:]]:
        lines.append(f"ATTENTION: further functions that {name} reaches only through others can't come back in such a run: {', '.join(more)}.")
    return lines + ([] if whole else [f"This check has read {DEEP} functions below the called ones, and no more. There can be others that can't come back."])


def own_assumptions(elf, name, found, gone, never, registers):
    """The lines on premises of the statement that say what some code does. Stops if they can't be true for this program file."""
    if not found:
        return []
    calls = {}
    for (fn, i), (other, _) in sorted(gone.items()):
        if other not in never:
            calls.setdefault(other, []).append(f"{i}" if fn == name else f"{i} of {fn}")
    report = reports(elf)
    stuck = {c: why for c in calls if (why := no_way_back(report, c.split(" or ")[0]))}
    if stuck and len(stuck) == len(calls) and not registers and any(x["recorded"] for x in found):
        which = next(x["theorem"] for x in found if x["recorded"])
        raise SystemExit(f"NOT CHECKED: {which} assumes a run (`Recorded`) of code that this check has not compared. No function that {name} calls can come "
                         "back in such a run. " + " ".join(f"{c}, called at instruction {', '.join(calls[c])}: {why}." for c, why in stuck.items())
                         + f" If the assumption is about {'one of them' if len(stuck) > 1 else next(iter(stuck))}, it is false for this program file, and a "
                         "theorem with a false assumption says nothing.")
    lines = [f"ASSUMED, NOT PROVED: {x['premise']}" + ("" if x["theorem"] == f"OpenDoor.{name}.result" else f"\n  This stands in {x['theorem']}.") for x in found]
    lines.append("Such a premise says what some code does. This check has not compared that code with the program file. An example with other code in its place shows only that "
                 "the premises can hold together, not that they hold for the code in this file. If you can prove the called function, give it with "
                 "--callee. If one of the claims for --assumed fits, use that: then its code is compared.")
    return lines + [f"ATTENTION: {c}, called at instruction {', '.join(calls[c])}, can't come back in such a run (`Recorded`): {why}. An assumption with `Recorded` "
                    f"about {c} is false for this program file." for c, why in stuck.items()] + (
                        deeper_lines(report, name, gone, never) if any(x["recorded"] for x in found) else [])


def written(elf, name, loose=(), asked=(), **more):
    """What listing.py writes for this function, and the alignment of each access in it. `more`: never, places and exits, see listing.describe."""
    try:
        _, text = listing.describe(elf, name, loose, asked, **more)
    except ValueError as exc:
        raise SystemExit(f"ERROR: {exc}") from None
    if text is None:
        raise SystemExit("ERROR: the library has no name for an instruction of this function, so there is no listing")
    rows, _ = listing.rows_of(name, listing.read(elf, name, asked, **more)[2])
    return text, listing.alignments(rows, listing.any_address(rows, loose))


def loose_load(text):
    """--any-address: N for the function itself, or (FUNCTION, N) from FUNCTION:N."""
    fn, _, number = text.rpartition(":")
    return (fn, int(number)) if fn else int(number)


def claims_open():
    """The names in `claimsOpen` of judge.lean: claims beside the joint one that not every version supports."""
    return set(re.findall(r"`(\w+)", re.search(r"^def claimsOpen : List Name := \[(.*)\]$", JUDGE.read_text(encoding="utf-8"), re.M)[1]))


def claim_open(claim, what):
    if claim not in claims_open():
        raise SystemExit(f"ERROR: {what}: this check does not support that claim yet")


def constants_of(data, asked, codes):
    """The constants given with --constant, read from the program file. `codes`: as for constants.read."""
    if not asked:
        return []
    wanted = []
    try:
        file = constants.opened(data)
        for text in asked:
            form = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_.$]*)(?:=(0x[0-9a-fA-F]+|\d+):(\d+))?", text, re.A)
            if not form:
                raise SystemExit(f"ERROR: --constant {text}: write NAME, or NAME=ADDRESS:BYTES, for example price=0x10000780:8")
            name, at, size = form.groups()
            wanted.append((name, *((int(at, 0), int(size)) if at else constants.symbol(file, name))))
        if (size := sum(n for _, _, n in wanted)) > MOST_BYTES:
            raise SystemExit(f"ERROR: --constant: the constants have {size} bytes together. This check compares at most {MOST_BYTES}")
        return constants.read(data, wanted, codes)
    except ValueError as why:
        raise SystemExit(f"ERROR: --constant: {why}") from None


def variables_of(data, asked, codes):
    """The variables given with --variable, read from the program file."""
    try:
        return variables.read(data, [variables.asked(text) for text in asked], codes) if asked else []
    except ValueError as why:
        raise SystemExit(f"ERROR: --variable: {why}") from None


def same_constants(data, files, name, found, exact=True):
    """The constants that the description in Memory.lean names are those given with --constant (in the same order when `exact`, or a subset for a
    proved callee), and each one stands where the description says. The judge compares only the bytes: a wrong name in the description would stay in the answer."""
    from tools.open_door import memory
    file = next((f for f in files if f.name == "Memory.lean" and f.parent.name == name), None)
    if file is None:
        return
    said, stop = memory.named_constants(file.read_text(encoding="utf-8")), f"NOT CHECKED: OpenDoor/{name}/Memory.lean: "
    if exact:
        if len(said) != len(found):
            raise SystemExit(f"{stop}the description names {len(said)} constant{'s' if len(said) != 1 else ''} behind `constants`, and --constant gives {len(found)}. "
                             "Give --constant once for each of them, in the same order")
        for (own, _, at, raw), c in zip(said, found):
            if (at, bytes(raw)) != (c.at, bytes(c.raw)):
                raise SystemExit(f"{stop}{own} has {len(raw)} bytes at {at:#x} there, and --constant {c.name} gives {len(c.raw)} bytes at {c.at:#x}"
                                 + (" with other contents. If the program file is a new one, run `memory` again" if (at, len(raw)) == (c.at, len(c.raw))
                                    else ". Give the constants in the same order as the description"))
    else:
        for own, _, at, raw in said:
            if not any((at, bytes(raw)) == (c.at, bytes(c.raw)) for c in found):
                other = next((c for c in found if (at, len(raw)) == (c.at, len(c.raw))), None)
                if other is not None:
                    raise SystemExit(f"{stop}{own} has {len(raw)} bytes at {at:#x} there, and --constant {other.name} gives other contents. If the program file is a new one, run `memory` again")
                raise SystemExit(f"{stop}the callee reads {own} ({len(raw)} bytes at {at:#x}), which is not among the constants given with --constant")
    for own, source, at, raw in said:
        if isinstance(source, int):
            if source != at:
                raise SystemExit(f"{stop}the description says that {own} stands at {source:#x}, and the statement takes the bytes at {at:#x}")
            continue
        try:
            place = constants.symbol(constants.opened(data), source)
        except ValueError as why:
            raise SystemExit(f"{stop}{own}: {why}. Write its address in the description: `constants {own} = {at:#x} : ...`") from None
        if place != (at, len(raw)):
            raise SystemExit(f"{stop}in the program file {source} stands at {place[0]:#x} and has {place[1]} bytes, and the statement takes {len(raw)} bytes at "
                             f"{at:#x} for {own}")


def _format_bytes(raw):
    if len(raw) <= 64:
        return " ".join(f"{b:02x}" for b in raw)
    head = " ".join(f"{b:02x}" for b in raw[:16])
    tail = " ".join(f"{b:02x}" for b in raw[-4:])
    return f"{head} ... {tail} (sha256 {hashlib.sha256(raw).hexdigest()})"


def constant_lines(found, asked, moved=False):
    """What the theorem says about bytes of the program file, and what it leaves to the call."""
    if not found:
        return []
    if not moved:
        return ["CONSTANTS OF THE PROGRAM FILE. This script read these bytes from the file, and the kernel has compared them with the statement:",
                *(f"  {c.name} at {c.at:#x}, {len(c.raw)} byte{'s' if len(c.raw) > 1 else ''}" + (" (you gave the name, the address and the length)" if "=" in text else "")
                  for c, text in zip(found, asked, strict=True)),
                "The theorem says something about a call only if these bytes still stand there when the function is called, and can be read. Linux maps them "
                "so that the program can't write to them. The program itself, its start code or a debugger can change that, and this command does not check it."]
    return ["CONSTANTS OF THE PROGRAM FILE. This script read these bytes from the file, and the kernel has compared them with the statement:",
            *(f"  {c.name} at distance {c.at:#x} (in memory: base + {c.at:#x}), {len(c.raw)} byte{'s' if len(c.raw) > 1 else ''}"
              + (" (you gave the name, the address and the length)" if "=" in text else "")
              + f": {_format_bytes(c.raw)}"
              for c, text in zip(found, asked, strict=True)),
            "Linux and the loader place the whole file moved by one distance (a multiple of 4,096) and don't write to the page of a constant: "
            "constants.py has checked that no segment that can be written, no RELRO memory and no relocation touches its 64 KiB page.",
            "The theorem says something about a call only if these bytes still stand there when the function is called, and can be read. Linux maps them "
            "so that the program can't write to them. The program itself, its start code or a debugger can change that, and this command does not check it."]


def data_line(elf, name, compared=False, asked=(), slot=None, places=False):
    """A line for every function that computes the address of data in the program file, or None. It depends on the
    instructions only, so a proof cannot make it disappear."""
    report, _ = listing.describe(elf, name, asked=asked)
    return address_line([row["index"] for row in report["instructions"] if row["op"] in ("adr", "adrp")], compared, slot, places)


def addresses(words):
    """The instructions that compute an address in the program file: ADR and ADRP."""
    return [i for i, word in enumerate(words) if word & 0x1F000000 == 0x10000000]


def address_line(found, compared=False, slot=None, places=False, links=False, moved=True):
    """The text of `data_line` for the instructions `found`. `links`: the statement names places of the loader. `moved`: the file is loaded at any address, so the loader writes the place of the guard."""
    if not found:
        return None
    found = [str(i) for i in found]
    where = f"instruction {found[0]}" if len(found) == 1 else f"instructions {', '.join(found[:-1])} and {found[-1]}"
    return f"The code takes addresses in the program file ({where}). " + (
        ("Of the variables named above, only place and size were compared, not what they contain. " + ("Besides, only the constants named above were compared." if compared else
                                                                                                    "No data bytes were compared.")) if places else
        "Of the data there, only the constants named above were compared." if compared else "No data bytes were compared.") + (
        f" Of the place at {slot:#x} the kernel has compared where it stands, not {'what the loader writes there' if moved else 'what the file holds there'}." if slot is not None else "") + (
        " Of each place of the loader named above the kernel has compared where it stands and which address the file asks for, not what the loader writes there." if links else "")


def landing_lines(data):
    """The first lines of the answer if the file is built for BTI."""
    if not shifted.bti(data):
        return []
    return ["WHICH CALLS THIS COVERS: only a direct call (BL). This file is built for BTI, so Linux guards the pages of its code. For a call through a "
            "function pointer or through the loader's table (PLT) this result says NOTHING. "
            + ("That is how other files usually call a function of a shared library." if shifted.library(data) else
               "That is how a library calls a function that it gets as a pointer, for example the comparison for qsort.")]


def not_covered(data):
    """What other code in the same process can do to the code that was compared. Every answer has this line once."""
    others = ("Start functions of the program and its libraries, files from LD_PRELOAD or LD_AUDIT, and a debugger could do that." if shifted.starts_loader(data) or shifted.library(data) else
              "Start functions of the program and a debugger could do that.")
    return f"Not covered: a process in which other code makes the pages of this function writable and changes them. {others}"


def loader_lines(data, name):
    """What else is trusted for a program with fixed addresses that uses shared libraries."""
    if not constants.with_loader(data):
        return []
    return [f"SHARED LIBRARIES. This program has fixed addresses, and Linux starts the loader before it. TRUSTED FOR THIS, not proved: {constants.LOADED} If another file takes over the "
            f"name {name}, a library that calls it by name can run other code, and this result is not about that."]


def moved_lines(data, name, address, slot=None, joint=False):
    """What is said and trusted besides, if Linux chooses the address of the file."""
    if not shifted.movable(data):
        return []
    loader = shifted.File(data).loader
    # Another file can only take over the name in the program, not your own one. A range has none there, but for those that `ranges.choose` lets through: without a type or without a length.
    called = [f'"{naming.shown(text)}"' for text in (*(text for text, _ in name.same), *(text for at, text in name.marks if at == name.at))] if isinstance(name, naming.Span) else [f'"{naming.shown(name.symbol)}"' if isinstance(name, naming.Named) else name]
    taken = f", or if another file takes over the name {' or '.join(called)}" if called else ""
    return [f"FOR EVERY LOAD ADDRESS. Linux chooses where this file lies. The statement holds for every distance `base` that is a multiple of 4096 and below 2^54; "
            f"Linux places programs far below that. {address:#x} is the address in the file, and in memory it is base + {address:#x}.",
            f"TRUSTED FOR THIS, not proved: {shifted.TRUST}",
            (f"The file names the loader {loader}." if loader else "The file names no loader. A library is loaded by the loader of the program that uses it, and in a static program the start code of the program itself does this work.")
            + f" If Linux starts another loader{',' if taken else ', or'} if the loader takes another library of the same name{taken}, a call can run other code, and this result is not about it.",
            *(["Example.can_hold shows that the conditions can hold for ONE load address, 0x10000000, which this script chose. It is an example, not a proof for all."]
              if slot is None and not joint else [])]


def guards(data, edges, code):
    """(the slot, if one of the functions reads the stack guard; the functions that read it; {function: all functions that it reaches, each once}).
    `code`: {function: (address, words)}, the function itself first, and each one before those that it calls. `edges`: what paths.reached says."""
    reaches = {}
    for fn in reversed(code):
        reaches[fn] = list(dict.fromkeys(r for d in edges.get(fn, ()) for r in (*reaches[d], d)))
    if not shifted.movable(data):
        return None, [], reaches
    file = shifted.File(data)
    reading = [fn for fn, (at, words) in code.items() if stack_guard.used(file, at, words) is not None]
    return stack_guard.slot(file) if reading else None, reading, reaches


class NoAnswer(SystemExit):
    """Never a yes, but no judgment on the proof either: the last line says `not judged`. Only for three cases: the judging program ended without its answer,
    Lean's kernel gave up in it (also when it checks the author's own proof again), or the seal stopped Lean at a limit while it compiled a file. Everything else stays `refused`."""


AGAIN = "This is no judgment on the proof. Possible reasons: it crashed, something ended it, or the computer had too little memory. Run it again. If it ends the same way, one theorem may be too slow here although your file compiles quickly: " \
        "docs/by-hand/slow-proofs.md, cause 7, says how to find it. If that finds nothing, report it with this line."


def how_it_ended(status):
    """The exit status, or the name of the signal: SIGKILL, SIGSEGV and SIGABRT say different things."""
    if status < 0:
        return f"by signal {-status}" + (f" ({signal.Signals(-status).name})" if -status in {*signal.Signals} else "")
    return f"with exit status {status}" + (f", which often stands for signal {status - 128}" if 128 < status < 160 else "")


def judge(command, folder, name, address, words, widths, callees=(), library={}, followed={}, moved=False, given=(), modelled={}, alone={}, added={}, slot=None, guard_reads=(), callee_reaches={}, places=(), joint=None, imports_of=None, cores=1, shared=()):
    if found := strangers(folder):
        raise SystemExit(f"NOT CHECKED: {found[0]} is a compiled file outside OpenDoor/. Remove it")
    more = [f"{c}:{a}:{','.join(map(str, ws))}:{','.join(map(str, xs))}:"
            + ("proved" if p else "code" if joint else "assumed:{}:{}:{}".format(*(",".join(map(str, x)) for x in followed[c][:2]), "data" if followed[c][2] else "no-data"))
            for c, a, ws, xs, p in callees]
    more += [f"library:{contract}:{at}:{','.join(str(address + 4 * i) for i in sites)}" for contract, at, _, sites in library.values()]
    more += ["anywhere"] if moved else []
    if slot is not None:
        more.append(f"guard:{slot}")
        if callees:
            more.append(f"guard-reads:{','.join(guard_reads or (name,))}")
            for c, *_ in callees:
                more.append(f"callee-reaches:{c}:{','.join(callee_reaches.get(c, ()))}")
    for f, (at, sites, writer) in modelled.items():
        returns = f"{writer.m.returns[1]}.{writer.m.returns[0]}" if writer.m.returns else "void"
        more.append(f"described:{f}:{at}:{writer.m.stack}:{returns}:{','.join(map(str, sites))}")
    more += [f"constant:{c.at}:{','.join(map(str, c.raw))}" for c in given]
    more += [f"variable:{v.name}:{v.at}:{v.size}:{'rw' if v.can_write else 'ro'}" for v in places]
    more += [joint] if joint else []
    more += ["in-parts"] if cores > 1 else []
    more += [f"--alone:{fn}:{part}:{file}" for (fn, part), file in alone.items()]
    more += [f"files:{fn}:{','.join(names)}" for fn, names in added.items() if names]
    more += [f"--shared:{name}:{file}" for name, file in shared]
    modules = [f"OpenDoor.{SHARED}.{name}" for name, _ in shared]
    modules += [f"OpenDoor.{f}.{part}" for f in modelled for part in ("Memory", "Model")]
    for fn, whole in (*((c, p) for c, *_, p in callees), (name, True)):
        memory = (folder / "OpenDoor" / fn / "Memory.olean").is_file()
        if memory and whole and (fn, "Memory") not in alone:
            raise SystemExit(f"NOT CHECKED: the description in OpenDoor/{fn}/Memory.lean was not compiled alone")
        parts = ["Paths", *(["Memory"] if memory else []), *added.get(fn, ()), "Proof", "Example"] if whole else ["Paths"]
        modules += [f"OpenDoor.{fn}", *(f"OpenDoor.{fn}.{part}" for part in parts)]
    with tempfile.TemporaryDirectory() as place:
        for_judge(command, folder, modules, pathlib.Path(place), imports_of)
        status, text = run([*(command.outside() if isinstance(command, Lean) else command), *([f"-j{cores}"] if cores > 1 else []), "--run"], ROOT, JUDGE, name, place, str(address),
                           ",".join(map(str, words)), ",".join(map(str, widths)), *more)
    try:
        result = json.loads(text.strip().splitlines()[-1])
    except (IndexError, ValueError):
        result = None
    if not isinstance(result, dict) or status and "failed" not in result:
        raise NoAnswer(f"NOT CHECKED: the judging program ended {how_it_ended(status)}, without an answer. {AGAIN}" + (f"\nIts last words:\n{quoted(sealed.plain(text[-3000:]))}" if text.strip() else ""))
    if "failed" in result:
        raise (NoAnswer if str(result["failed"]).startswith("NO ANSWER: ") else SystemExit)("NOT CHECKED: " + marked(result["failed"]))
    return marked(result)


def compile_file(command, folder, file):
    status, text = run(command, folder, file, "-o", str(file.with_suffix(".olean")))
    print(f"{'FAILED' if status else 'ok    '} {file.relative_to(folder)}", flush=True)
    if status:
        print(f"What Lean says. Words of the file can be among it:\n{quoted(text)}")
        # Both together come only from the seal, which kills Lean and then writes this line behind Lean's own words.
        if status == -signal.SIGKILL and (stopped := re.search(r"\nLean was stopped: ([^\n]*)\.\n\Z", text)):
            raise NoAnswer(f"NOT CHECKED: Lean was stopped while it compiled this file: {stopped[1]}. This is no judgment on the proof. "
                           "--most-minutes and --most-memory set these limits.")
        writer = {"Paths": "paths", "Memory": "memory"}.get(file.stem) if file.parent != folder / "OpenDoor" else None
        raise SystemExit("NOT CHECKED: Lean does not accept this file" + (
            f". If `{writer}` wrote it with an older version of the library, your proof need not be at fault: run `{writer}` again"
            " with the same options." if writer else ""))


def compile_shared(command, folder, files, own):
    """Compile the shared files, before any other file of the author, in a folder in which only they stand. So nothing in the files of this function can change how Lean reads them. Then the
    compiled files go to `folder`, where the others import them. Returns the name of each and the place of a text of its constants, for the judging program."""
    place, texts = own / "shared", []
    for file in files:
        copy = place / file.relative_to(folder)
        copy.parent.mkdir(parents=True, exist_ok=True)
        copy.write_bytes(file.read_bytes())
    for file in files:
        copy = place / file.relative_to(folder)
        compile_file(command, place, copy)
        text = place / f"{file.stem}.text"
        as_text(command, place, [f"OpenDoor.{SHARED}.{file.stem}"], text)
        texts.append((file.stem, text))
    for file in files:
        for end in COMPILED:
            made = (place / file.relative_to(folder)).with_suffix(end)
            if made.is_file():
                file.with_suffix(end).write_bytes(made.read_bytes())
    return texts


def compile_all(command, folder, files, memories, modelled, own, shared=()):
    """Compile all files. Behind the listings, and before Lean reads any other file of the author, each description of a memory is compiled alone, those of
    called functions first. For an assumed function a stand-in with the type of its model follows. While this happens the compiled files must stand where
    Lean looks for these modules. A text of each goes to the folder `own`, and the compiled files are deleted. Returns the places of the texts, for the judging program."""
    listings = [file for file in files if file.parent == folder / "OpenDoor"]
    for file in listings:
        compile_file(command, folder, file)
    texts = {}
    for fn, said in memories.items():
        if said:
            texts[fn, "Memory"] = said[1]
        if fn in modelled:
            from tools.open_door import memory
            texts[fn, "Model"] = memory.stand_in(fn, modelled[fn][2])
    alone = {}
    for (fn, part), text in texts.items():
        source = own / "OpenDoor" / fn / f"{part}.lean"         # With --root the module has the name of the author's, and so do names that Lean makes.
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_text(text, encoding="utf-8")
        alone[fn, part] = own / "OpenDoor" / fn / f"{part}.text"
        status, said = run(command, folder, source, f"--root={own}", "-o", str(folder / "OpenDoor" / fn / f"{part}.olean"))
        if status:
            raise SystemExit(f"NOT CHECKED: Lean does not accept the description of the memory of {fn}:\n{quoted(said[-3000:])}")
    for (fn, part), text in alone.items():
        as_text(command, folder, [f"OpenDoor.{fn}.{part}"], text)
    for fn, part in alone:
        for end in COMPILED:
            (folder / "OpenDoor" / fn / f"{part}{end}").unlink(missing_ok=True)
    for file in files:
        if file not in listings and file not in shared:
            compile_file(command, folder, file)
    return alone


IN_PARTS = ("\nIN PARTS: Lean's kernel checks the theorems of this proof at the same time, on up to {} cores (--cores). Our own code in judge.lean makes sure that each one is checked, "
            "in place of Lean's own.")


def judged(opts, folder, files, name, address, words, widths, callees, memories, modelled={}, shared=(), **more):
    """The part of a check in which Lean runs. Each way through `check` comes here, also the one of joint.py: nothing else starts Lean on files of the author, so none can forget the seal.
    `shared`: those of `files` that stand in OpenDoor/Shared, each behind what it imports. `more`: for `judge`."""
    given_dir = opts.dir.resolve()
    if found := strangers(given_dir):
        raise SystemExit(f"NOT CHECKED: {found[0]} is a compiled file outside OpenDoor/. Remove it")
    command = Lean(*(asked(opts.lean.split(), given_dir) if opts.lean else lean_command(folder, files)), not opts.not_sealed, opts.most_minutes, opts.most_memory)
    print(OPEN if opts.not_sealed else CLOSED, flush=True)
    if opts.cores > 1:
        print(IN_PARTS.format(opts.cores), flush=True)
    with tempfile.TemporaryDirectory() as new:
        # Lean sees only this copy of the files that are checked. So nothing that an earlier run left behind counts, and DIR stays as it is.
        work, own = pathlib.Path(new).resolve() / "proof", pathlib.Path(new).resolve() / "alone"
        copies = [work / file.relative_to(folder) for file in files]
        for file, copy in zip(files, copies, strict=True):
            copy.parent.mkdir(parents=True, exist_ok=True)
            copy.write_bytes(file.read_bytes())
        imports_of = only_own(command, work, copies, tuple(modelled))
        common = [work / file.relative_to(folder) for file in shared]
        texts = compile_shared(command, work, common, own)
        alone = compile_all(command, work, copies, memories, modelled, own, common)
        return judge(command, work, name, address, words, widths, callees, modelled=modelled, alone=alone, imports_of=imports_of, **more, cores=opts.cores, shared=texts)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--elf", required=True, type=pathlib.Path)
    parser.add_argument("--function", required=True)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--any-address", action="append", default=[], type=loose_load, metavar="N", help="the same numbers as for listing and paths. With --joint also FUNCTION:N, for a called function")
    parser.add_argument("--callee", action="append", default=[], metavar="NAME",
                        help="a function that this one reaches, with its own proof by hand in DIR; the deepest first. With --joint also one that only a pointer reaches")
    parser.add_argument("--never", action="append", default=[], metavar="NAME", help="the same names as for paths")
    parser.add_argument("--assumed", action="append", default=[], metavar="NAME",
                        help="a function that this one calls and that nobody has proved. If the description of your function says `assumes`, give the same names in the same order. Otherwise its claim is a premise of `result`, which must be Scalar, Calls or ArrayCalls")
    parser.add_argument("--library", action="append", default=[], metavar="NAME",
                        help="memcpy, memset or memcmp of the C library, whose contract the statement assumes; NAME=memcpy for another name")
    parser.add_argument("--exit", action="append", default=[], metavar="NAME",
                        help="a function that the code jumps into or calls, and at whose first instruction the statement may end (`exits` in the header), in the order of the statement; NAME, or 'NAME at 0xADDRESS' if the file has no name for it; only with --joint")
    parser.add_argument("--constant", action="append", default=[], metavar="NAME",
                        help="a table or text of the program file that the statement names, in its order; NAME=ADDRESS:BYTES without a symbol")
    parser.add_argument("--outer", action="append", default=[], metavar="NAME",
                        help="a variable that the loader finds by its name, such as stderr, or a function whose address the code loads as a number; the same names as for paths")
    parser.add_argument("--program", metavar="FILE",
                        help="a program that uses this library. If the result assumes that no other file takes over a name of the library, look whether that is so when the loader starts this one program; only with --joint. The program is not started")
    parser.add_argument("--trap", action="append", default=[], metavar="N", type=int,
                        help="a brk of the function itself, by the number of the instruction, as an end of the statement (`exits` and `traps` in the header), in the order of the statement, behind those of --exit. Only with --joint. Exit code 7")
    parser.add_argument("--thread", action="append", default=[], metavar="NAME=DISTANCE:SIZE",
                        help="a variable that each thread has for itself: a block at `.thread DISTANCE`, so many bytes behind the thread register. NAME is compared with the program file if the file says where it stands. Only with --joint")
    parser.add_argument("--variable", action="append", default=[], metavar="NAME",
                        help="a variable of the program that the statement names, in its order; NAME=ADDRESS if the file has several of that name")
    parser.add_argument("--joint", action="store_true",
                        help="the statement is Claim.Joint.CertifiedJoint, the one claim that takes everything together. For a file at any address not needed beside --library, --variable, or --constant with --callee: there no other claim will do")
    parser.add_argument("--form-only", action="store_true",
                        help="read only the form of the statement, before there is a proof: write `sorry` as the proof of `result`. With --joint only. It proves nothing: exit code 5 if the form fits, 1 if it is refused")
    parser.add_argument("--result", choices=RESULTS, help="what the function returns by its declaration; needed if it uses vector registers")
    parser.add_argument("--lean", help="a command that runs lean with the library on its search path, in place of lake. It only says which lean and which library: options, programs and limits in it have no effect on the run. Put programs such as taskset or nice in front of python3")
    parser.add_argument("--not-sealed", action="store_true", help="run the code in these files with all your rights; only for files that you trust")
    parser.add_argument("--most-minutes", type=int, default=60, metavar="N", help="in the seal, stop Lean after this time for one file; 60 if not given")
    parser.add_argument("--most-memory", type=int, default=12000, metavar="MB", help="in the seal, the memory that Lean can take for one file; 12000 if not given")
    parser.add_argument("--cores", type=int, default=1, choices=range(1, 65), metavar="N", help="let Lean's kernel check the theorems of the proof at the same time, on up to N cores; 1 if not given. More cores can need more memory")
    opts = parser.parse_args()
    if opts.form_only:
        if not opts.joint:
            parser.error("--form-only is only for the joint claim. Give --joint, too")
        print(NOTHING_PROVED, flush=True)
    with tempfile.TemporaryDirectory() as new:
        return checked(opts, pathlib.Path(new).resolve())


def kept(source, folder, names):
    """Copy to `folder` the Lean files of these functions that stand below `source`. Everything after this reads the copy, so a file that changes meanwhile
    can't be tested in one version and compiled in another."""
    for name in names:
        base = source / "OpenDoor"
        for file in [base / f"{name}.lean", *sorted((base / name).rglob("*.lean"))]:
            if file.is_file():
                copy = folder / file.relative_to(source)
                copy.parent.mkdir(parents=True, exist_ok=True)
                try:
                    copy.write_bytes(file.read_bytes())
                except OSError as why:
                    raise SystemExit(f"NOT CHECKED: {file.relative_to(source)} can't be read: {why.strerror}") from None


def checked(opts, place):
    """The check itself. `place` is a new folder for the copies."""
    given_dir, folder = opts.dir.resolve(), place / "given"
    data = opts.elf.read_bytes()
    opts.elf = place / "program" / opts.elf.name
    opts.elf.parent.mkdir()
    opts.elf.write_bytes(data)
    folder.mkdir()
    chosen = naming.descriptions(data, opts.assumed, (opts.function, *opts.callee)) if opts.joint else opts.assumed          # `NAME at 0xADDRESS`, `NAME from "SYMBOL"`: only the joint claim has room for them.
    name, opts.callee, plain, book = naming.take(data, opts.function, opts.callee, [n for n in chosen if not naming.by_address(n)], [n for n in chosen if naming.by_address(n)])
    plain = iter(plain)
    opts.assumed = [n if naming.by_address(n) else next(plain) for n in chosen]
    for one in (name, *opts.callee, *opts.assumed):
        if isinstance(one, naming.Span):
            if opts.joint and one not in opts.assumed:
                continue
            raise SystemExit(f"ERROR: {naming.spelled(one)}: check supports a range of addresses only with --joint, for --function and --callee. Nothing was checked.")
        # Without --joint a name with `from` for --assumed stays closed there: what those answers say of such a function rests on its name in the program file.
        if isinstance(one, naming.Named) and not naming.by_address(one) and one in opts.assumed and shifted.movable(data):
            raise SystemExit(f"ERROR: {naming.spelled(one)}: check doesn't support a name with `from` for --assumed in a file that is loaded at any address yet. Nothing was checked.")
    kept(given_dir, folder, dict.fromkeys([name, *opts.callee, *opts.assumed, SHARED]))
    from tools.open_door import joint
    if opts.joint or shifted.movable(data) and "anywhere" in joint.opened() and joint.needed(opts):
        return joint.answer(opts, folder, data, name, book)
    if named := [f"{x[0]}:{x[1]}" for x in opts.any_address if isinstance(x, tuple)]:
        raise SystemExit(f"ERROR: --any-address {named[0]}: a load in a called function can be given only together with --joint")
    if opts.outer:
        raise SystemExit("ERROR: --outer needs --joint: only the joint claim has room for a variable or function that the loader finds by its name")
    if opts.program:
        raise SystemExit("ERROR: --program needs --joint: only the joint claim has room for a name that another file may take over")
    if opts.trap:
        raise SystemExit("ERROR: --trap needs --joint: only the joint claim has room for a run that ends at a brk")
    if opts.thread:
        raise SystemExit("ERROR: --thread needs --joint: only the joint claim has room for a variable of the thread")
    if opts.exit:
        raise SystemExit("ERROR: --exit needs --joint: only the joint claim has room for a function that may leave for good")
    modelled = assumed_by_description(folder, name, opts.assumed)
    if modelled and (opts.callee or opts.library or opts.constant or opts.never):
        raise SystemExit(f"ERROR: {name} assumes {listed(modelled)} by a description. That doesn't go together with --callee, --library, --constant or --never yet")
    # `memory` and assumed_calls look for the names behind `assumes` in the program file: that could be another function than the chosen one.
    if modelled and (chosen := [c for c in opts.assumed if isinstance(c, naming.Named)]):
        raise SystemExit(f"ERROR: {name} assumes {chosen[0]} by a description. That doesn't go together with a name with `from` for {chosen[0]} yet")
    given = [(c, True) for c in opts.callee] + [(c, False) for c in opts.assumed if not modelled]
    names = [c for c, _ in given]
    for c in names:
        if c == name or names.count(c) > 1:
            raise SystemExit(f"ERROR: --callee or --assumed {c}: letters, digits and _ only, once, and not the function itself")
    # The order of paths: what each one reaches comes before it.
    from tools.open_door import paths
    moved = shifted.movable(data)
    if moved and (opts.assumed or modelled or opts.library):
        raise SystemExit("ERROR: --assumed and --library are not supported yet for a file that is loaded at any address")
    if moved and opts.constant and opts.callee:
        raise SystemExit("ERROR: --constant together with --callee is not supported yet for a file that is loaded at any address")
    if stack_guard.FAIL in opts.callee:
        raise SystemExit(f"ERROR: --callee {stack_guard.FAIL}: {stack_guard.FAIL} cannot be given with --callee; use --never {stack_guard.FAIL}")
    if moved and opts.never:
        claim_open("CertifiedGuarded", "--never is not supported yet for a file that is loaded at any address")
    if opts.variable:
        claim_open("CertifiedVars", "--variable")
    if moved:
        paths.only_guard(opts.never)
    if opts.variable and (opts.callee or opts.assumed or opts.library or opts.never):
        raise SystemExit("ERROR: --variable doesn't go together with --callee, --assumed, --library or --never yet")
    if opts.constant and (opts.assumed or opts.library):
        raise SystemExit("ERROR: --constant doesn't go together with --assumed or --library yet")
    if opts.constant and opts.callee and opts.never:
        raise SystemExit("ERROR: --constant doesn't go together with --callee and --never at once yet")
    try:
        shifted.File(data) if moved else listing.tables(data)
    except ValueError as why:
        if moved:
            raise SystemExit(f"ERROR: {why}") from None
        raise SystemExit(f"ERROR: {why}. This check must be sure what the loader writes into this program. A program linked with -static -no-pie needs no loader") from None
    followed = follow(opts.elf, opts.assumed, names, opts.never, book)
    traps = []
    if modelled:
        from tools.open_door import memory_ways
        try:
            _, _, modelled = memory_ways.assumed_calls(opts.elf, name, folder, modelled)
            for c, (at, *_) in modelled.items():              # Nobody reads its code. So this is the only place where its pages are looked at.
                listing.in_memory(data, *listing.tables(data), c, at, False)
        except ValueError as why:
            raise SystemExit(f"ERROR: {name}: {why}") from None
        order, gone, edges = [], {}, {}
        paths.reached(opts.elf, name, [], (), list(modelled), traps=traps)       # Only for the lines about a BRK.
    else:
        modelled = {}
        edges = {}
        order, _, gone = paths.reached(opts.elf, name, names, opts.never, opts.assumed, opts.constant, book=book, edges=edges, traps=traps)
    if opts.library and names:
        raise SystemExit("ERROR: --library doesn't go together with --callee or --assumed yet")
    used = [f for f in [name, *names] if uses_vectors(data, f, opts.constant, order)]
    if used and not opts.result:
        ask_for_result(name, used)
    library = library_calls(opts.elf, name, opts.library)
    gone = {at: other for at, other in gone.items() if at[1] not in {i for *_, sites in library.values() for i in sites}}
    for func, (_, at, _, sites) in library.items():
        print(f"ASSUMED, NOT PROVED: what {func} at {at:#x} does. {name} calls it at instruction {', '.join(map(str, sites))}.", flush=True)
    unknown = call_lines(name, gone, book) + end_lines(reports(opts.elf), name, order, book)
    if unknown:
        print("\n".join(unknown) + "\n", flush=True)
    chosen = naming.lines(data, [name, *order])
    if chosen:
        print("\n".join(chosen) + "\n", flush=True)
    callees, files = [], []
    proved = dict(given)
    memories = {}
    for c in order:
        at, ws = function(data, c, callees=order)
        some = sources(folder, c, PARTS if proved[c] else PARTS[:1])
        own, xs = written(opts.elf, c)
        if some[0].read_text(encoding="utf-8") != own:
            raise SystemExit(f"NOT CHECKED: {some[0].relative_to(folder)} is not what `listing` writes for this program file. Run `listing` again for this file"
                             ", without --any-address: that option is for the function itself, not for the functions it calls")
        callees.append((c, at, ws, xs, proved[c]))
        memories[c] = described(some, c)
        files += some
    for c in modelled:
        some = sources(folder, c, ())
        memories[c] = described(some, c, "assumed")
        files += some
    address, words = function(data, name, opts.constant, order)
    slot, direct_guarders, reaches_of = guards(data, edges, {name: (address, words), **{c: (at, ws) for c, at, ws, _, _ in reversed(callees)}})
    if slot is not None:
        claim_open("CertifiedGuarded", "a function that reads the stack guard")
    all_codes = [(name, address, len(words)), *((c, at, len(ws)) for c, at, ws, _, _ in callees)]
    given_bytes = constants_of(data, opts.constant, all_codes)
    places = variables_of(data, opts.variable, all_codes)
    mine = sources(folder, name)
    files += mine
    memories[name] = described(mine, name, modelled or None)
    if memories[name]:
        same_constants(data, mine, name, given_bytes)
        from tools.open_door import memory_variables
        memory_variables.same_variables(data, mine, name, places)
    for c, *_, p in callees:
        if p and memories[c]:
            same_constants(data, files, c, given_bytes, exact=False)
    text, widths = written(opts.elf, name, opts.any_address, opts.constant)
    if mine[0].read_text(encoding="utf-8") != text:
        same_opts = "--any-address and --constant" if opts.constant else "--any-address"
        raise SystemExit(f"NOT CHECKED: {mine[0].relative_to(folder)} is not what `listing` writes for this program file. Run `listing` again, and give both the same {same_opts}")
    full = [name, *(c for c in order if proved[c])]      # Those with a proof here.
    added = {fn: further(folder, fn, files) for fn in full}
    result = judged(opts, folder, files, name, address, words, widths, callees, memories, modelled, library=library, followed=followed, moved=moved, given=given_bytes, added=added,
                    slot=slot, guard_reads=direct_guarders, callee_reaches={c: reaches_of.get(c, ()) for c, *_ in callees}, places=places)
    if [x["function"] for x in result.get("described", ())] != list(modelled):
        raise SystemExit("NOT CHECKED: the judging program did not answer for each function given with --assumed")
    if len(result.get("variables", ())) != len(places):
        raise SystemExit("NOT CHECKED: the judging program did not answer for each variable given with --variable")
    if len(result.get("library", ())) != len(library):
        raise SystemExit("NOT CHECKED: the judging program did not answer for each function given with --library")
    own = own_assumptions(opts.elf, name, result.get("own", []), gone, opts.never, through_registers(data, name, opts.constant, order))
    several = len(result.get("own", [])) > 1
    mine_too = f"{'assumptions' if several else 'an assumption'} in its own statement"
    false = f"Nobody has proved {'these assumptions. If one of them' if several else 'this assumption. If it'} is false, this result says NOTHING."
    if result["claim"] in VECTOR and not opts.result:
        ask_for_result(name, used)
    for line in landing_lines(data):
        print(f"\n{line}")
    print(f"\nTHE STATEMENT, OpenDoor.{name}.result:\n{result['statement']}")
    for line in traps:
        print(f"\n{line}")
    if result.get("shape"):
        print("\n" + "\n".join(shapes.lines(result["shape"], (result.get("may_leave_out") or {}).get("allowed"))))
    elif result["claim"] == CLAIMS + "Memory.ShapeCertified":
        raise SystemExit("NOT CHECKED: the judging program did not answer for the linked memory")
    definitions = result["definitions"]
    for fn, said in memories.items():
        if said:
            lines, _, more = said
            print(f"\nTHE MEMORY of {fn}, as described. Memory.lean is what `memory` writes for these lines:\n  " + "\n  ".join(lines))
            print("The definitions that Lean has checked stand below, under WHAT IT USES FROM THE FILES. They count, not these lines. In the model an address "
                  "in a field with `position` is the number of an element, counted from the start of the array at the call.")
            for sentence in more:
                print(sentence)
    for second in result.get("positions", []):
        print(f"\nTHE SECOND STATEMENT, {second['theorem']}, checked in the same way. It says that each position that the model gives is one in its array, "
              f"or right behind its end:\n{second['statement']}")
    print("\nWHAT IT USES FROM THE FILES:")
    print("\n".join(definitions) or "none")
    for fn in full:
        if added[fn]:
            print(f"\nFURTHER FILES of {fn}, checked like its Proof.lean: {', '.join(added[fn])}")
        for file in unread(folder, fn, files):
            print(f"\nNOT CHECKED, because neither Proof nor Example of {fn} imports it: {file if file.isprintable() else ascii(file)}")
    for other in result.get("callees", []):
        print(f"\nTHE STATEMENT OF A CALLEE, {other['theorem']}, checked in the same way:\n{other['statement']}")
        if other.get("shown_by") == "without":
            print("NOT SHOWN: that these conditions of it can hold, alone or together with the others: " + "; ".join(other["left_out"]) + ".")
    print(f"\nTHE EXAMPLE, {result.get('example_name', f'OpenDoor.{name}.Example.runs')}:\n{result['example']}")
    if result.get("meanings"):
        print(f"\nATTENTION: The author has given signs or numbers a meaning of their own: {', '.join(result['meanings'])}. The text above may not show where. "
              "Read these definitions before you trust the statement.")
    print(size_of_line(result), end="")
    # With --library and --assumed the lines behind the verdict say it, with the assumptions.
    if not library and not result.get("assumed") and not modelled:
        for line in shown_lines(result):
            print(line)
        if own and result.get("shown_by"):
            print(NOT_THIS_FILE)
    conditional = bool(library or result.get("assumed") or own or modelled)
    if library or own:             # With --assumed the example is the library's own form, and the judge reads it.
        print(REPEATED)
    print(f"\nAXIOMS: {', '.join(result['axioms']) or 'none'}")
    claim = (f"The statement applies {result['claim']} of the library. It holds only under the conditions of that claim. "
             "Read \"What a pass means and assumes\" in docs/MATRIX.md." if result["claim"] else
             "The user wrote this statement. What it says is printed above, whole.\nTO LOOK UP in the statement: does it say that the function returns? That other memory is as before? What is in the registers that a caller relies on?")
    strange = strange_registers(result.get("registers") or {})
    leaves = strange + leave_out_lines(result.get("may_leave_out") or {}, result["claim"] == CLAIMS + "Memory.CertifiedGuarded")
    guard = [] if slot is None else stack_guard.lines(name, slot, result["guard"]["signs"], direct_guarders)
    if library:
        on = " and ".join(f"{func} at {at:#x}" for func, (_, at, _, _) in library.items())
        print(f"\nCHECKED, CONDITIONAL on {on}, NOT A PASS{nobody_proved(list(library))}{strange}\n"
              "A new kernel accepts the proof of the statement above, which rests on the assumptions below.")
        for func, (contract, at, how, sites) in library.items():
            one, = [x for x in result["library"] if x["address"] == at]
            print(f"ASSUMED, NOT PROVED: {one['premise']}\n"
                  f"  In words: each call of {func} at instruction {', '.join(map(str, sites))} does what the contract {contract} in "
                  "CertiFFI/Card/Entry/CallSafety/LibraryCalls.lean says, with no system call and no interrupt on the way.\n"
                  f"  The program file has at {at:#x} {how}. The name comes from the symbol table of this file. Nobody has compared it with the code. These are all BL instructions of {name} to this address. A call through a register isn't among them, `listing` names it. Nobody has shown the assumption for that code.\n"
                  f"  Bytes below the stack pointer that may be different when it returns: {one['room']}. A small number assumes more. How much stack it uses on the way isn't said."
                  + "".join(f"\n    Condition on it: {x}" for x in one["about_room"]))
        for x in result["machine"]:
            print(f"A further condition of the statement, on the machine or its memory plan: {x}")
        print("Shown by Example.can_hold: a state exists in which all assumptions, and all conditions before the end of the statement, hold together. "
              "A condition inside the end isn't covered. "
              "It does not show that the assumptions hold for the code in this program file.")
        print(f"Nobody has compared the statement with the request.\n{claim}\nThe kernel has compared "
              f"OpenDoor.{name}.code with the {len(words)} instructions at {address:#x}, and each assumption's address and calls, with the program file, "
              f"sha256 {hashlib.sha256(data).hexdigest()}.")
        for line in [*loader_lines(data, name), *register_lines(data, [name])]:
            print(line)
    elif modelled:
        print(f"\nCHECKED, CONDITIONAL on {listed(list(modelled))}, NOT A PASS{nobody_proved(list(modelled))}{leaves}\n"
              "A new kernel accepts the proof of the statement above, which rests on what is assumed below. If an assumption is false for this program file, "
              "Lean can't notice it. Read it as carefully as the statement.")
        print("\n".join(described_lines(opts.elf, name, [{**x, "start": address} for x in result["described"]])))
        print("Proved about each assumption: for each single call that meets its conditions there are values of the registers and bytes of the memory that are as assumed. "
              "NOT proved: that a complete state of the machine with them exists, that a run gets there, and that one piece of code can do it for all calls.\n"
              "Shown by the certificate: one ordinary call meets all other conditions of the statement, and leaves room for the code of the assumed functions.")
        print(f"Nobody has compared the statement with the request.\n{claim} {LESS_SAID}\nThe kernel has compared OpenDoor.{name}.code with the {len(words)} instructions at {address:#x}, and the address "
              f"and all calls of each assumed function, with the program file, sha256 {hashlib.sha256(data).hexdigest()}.")
        for line in [*loader_lines(data, name), *register_lines(data, [name])]:
            print(line)
    elif not callees:
        print((f"\nCHECKED, CONDITIONAL on {mine_too}, NOT A PASS. {false}{leaves}\nA new kernel accepts the proof of the statement above, which rests on what "
               "is assumed below. Nobody has compared the statement with the request.\n" if own else
               f"\nCHECKED, NOT A PASS: a new kernel accepts the proof of the statement above. Nobody has compared the statement with the request.{leaves}\n") + "".join(x + "\n" for x in own) + f"{claim}\nThe statement names OpenDoor.{name}.code. The kernel has compared this code with the "
              f"{len(words)} instructions at {address:#x} that this script read from the program file, sha256 {hashlib.sha256(data).hexdigest()}.")
        for line in [*constant_lines(given_bytes, opts.constant, moved), *guard, *variables.lines(places, result.get("variables", ())), *moved_lines(data, name, address, slot), *loader_lines(data, name), *register_lines(data, [name], opts.constant)]:
            print(line)
    else:
        if result.get("assumed"):
            names = [c for c, *_, p in callees if not p]
            on = listed(names)
            print(f"\nCHECKED, CONDITIONAL on {on}, NOT A PASS" + (
                ": a new kernel accepts the proof of the statement above. The statement names the assumptions below." if result.get("can_hold") else
                nobody_proved(names) + "\nA new kernel accepts the proof of the statement above, which rests on the assumptions below."))
            if leaves:
                print(leaves[1:])
            print("Shown in Example.can_hold: the assumptions are true for the code compared below, and a state exists in which all "
                  "conditions hold. So the statement holds without these assumptions. Give the callee with --callee to get it checked "
                  "that way." if result.get("can_hold") else
                  "Nobody has shown that the assumptions can be true.")
            print("A condition inside the end of the statement isn't covered.")
            for premise in result["assumed"]:
                print(f"{'ASSUMED, shown in Example.can_hold' if result.get('can_hold') else 'ASSUMED, NOT PROVED'}: {premise}")
            if own:
                print(f"IT RESTS ALSO on {mine_too}. {false}")
        elif own:
            print(f"\nCHECKED, CONDITIONAL on {mine_too}, NOT A PASS. {false}{leaves}\nA new kernel accepts the proof of the statement above, which rests on what is assumed below.")
        else:
            print(f"\nCHECKED, NOT A PASS: a new kernel accepts the proof of the statement above.{leaves}")
        if own:
            print("\n".join(own))
        print(f"Nobody has compared the statement with the request.\n{claim}\nThe kernel has compared the code of these "
              f"functions with the program file, sha256 {hashlib.sha256(data).hexdigest()}:")
        for c, at, ws, _, p in [(name, address, words, widths, True), *callees]:
            print(f"  {c} at {at:#x}" + (f" in the file, base + {at:#x} in memory" if moved else "") + f", {len(ws)} instructions" + ("" if p else
                  ", ASSUMED, shown in Example.can_hold" if result.get("can_hold") else ", ASSUMED: its proof is not here"))
        for line in [*constant_lines(given_bytes, opts.constant, moved), *guard, *moved_lines(data, name, address, slot), *loader_lines(data, name),
                     *register_lines(data, [name, *(c for c, *_ in callees)], callees=order)]:
            print(line)
        print("A statement can also speak of code in other ways. That code was not compared. Read the statement.")
    for fn in (name, *(c for c, *_ in callees)):
        if line := data_line(opts.elf, fn, bool(given_bytes), opts.constant if fn == name else (), slot if fn in direct_guarders else None, bool(places)):
            print(line if fn == name else line.replace("The code takes", f"The code of {fn} takes", 1))
    if unknown:
        print("\n".join(unknown))
    if conditional or gone:                         # Else only compared code runs, and the statement says that it comes back.
        compared = {fn: (at, ws) for fn, at, ws, *_ in [(name, address, words), *callees]}
        for line in exceptions.lines(data, compared, {compared[fn][0] + 4 * i: other for (fn, i), other in ((k, v if isinstance(v, str) else v[0]) for k, v in gone.items()) if fn in compared}.get):
            print(line)
    if chosen:
        print("\n".join(chosen))
    if opts.any_address:
        print(f"Loads at any address: {', '.join(map(str, sorted(set(opts.any_address))))}. Nothing is said about the alignment of these accesses.")
    if opts.not_sealed:
        print(OPEN)
    if opts.lean:
        print("With --lean, this script can't know whether the compiled library is up to date. If it is not, the result can rest on old parts of it.")
    print(not_covered(data))
    print("\n".join(order_lines({f: function(data, f, opts.constant, order)[1] for f in (name, *names)}) + vector_lines(result["claim"], used, opts.result) + limits(
        result["claim"], result.get("assumed") or library or own or modelled, result.get("shown_by") in ("can_hold", "certified") or result.get("shown_by") == "but_assumed" and "but_assumed",
        any(c.get("claim") in SIGNED or c.get("signs") for c in result.get("callees", ())) or bool((result.get("guard") or {}).get("signs")))))

    return Own(conditional) if not result["claim"] else CONDITIONAL if conditional else 0


def area_lines(found):
    """The lines on calls in which two areas share memory, a list, empty if the claim covers all of them. `found`: `areas` of what judge.lean says about conditions."""
    if not found:
        return []
    start = "AREAS MUST LIE APART: the statement says nothing about a call in which "
    if found == "unknown":
        return [start + "an area that the function writes shares a byte with another area of the statement. The exceptions, if there are any, stand in `meet`. Two areas that are only read may overlap. This check could not read which areas these are. Say it in your answer, too."]
    names = ["the stack that the function uses"] + [("" if x["name"].startswith(("each ", "another ", "the ")) and not x["name"].startswith("the address ") else "the memory at ") + x["name"] for x in found["areas"]]
    writes = [found["stack"]] + [x["writes"] for x in found["areas"]]
    there = [i for i in range(len(names)) if i or found["stack"]]
    free = {(m["first"], m["second"]): m["same"] for m in found["meet"]}
    pairs = [(i, j) for i in there for j in there if i < j and (writes[i] or writes[j]) and free.get((i, j), True)]      # Not in it: what may overlap in any way.
    written = [i for i in there if writes[i] and (any(i in p for p in pairs) or i and found["tables"])]
    if not written:
        return []
    lines = [start + f"an area that the function writes ({listed([names[i] for i in written])}) shares a byte with another area of the statement"
             + (", also with a table or a variable of the program" if found["tables"] else "") + ". Two areas that are only read may overlap."]
    if any(i and (i, j) not in free for i, j in pairs) and not any(x["name"].startswith("each ") for x in found["areas"]):
        lines.append("  So a call that gives the same pointer, other than NULL, for two of them, one of them written, is not covered" + (", but for these pairs:" if free else "."))
    lines += [f"  {names[i]} and {names[j]} may {'be one and the same area, but not overlap in another way' if same else 'overlap in any way'}." for (i, j), same in free.items()]
    return [*lines, "  Say it in your answer, too."]


def count_lines(found, limits=()):
    """The lines on arrays whose length is counted with all 64 bits of registers, a list. `found`: for each such array its name in words and the registers. `limits`: the same for texts of which a register gives only the greatest length."""
    if found == "unknown":
        return ["LENGTH: this check could not read with which registers the statement counts its arrays. Where it takes all 64 bits of a register and the C type is shorter, such as int, a caller may leave anything in the upper half, and then the statement says nothing about that call."]
    return [f"{what[0].upper() + what[1:]}: its length is counted with all 64 bits of {listed([f'x{r}' for r in dict.fromkeys(registers)])}. If the C type is shorter, such as int, a caller may leave anything in the upper half, and then the statement says nothing about that call."
            for what, registers in found or () if registers] + [
            f"{what[0].upper() + what[1:]}: its greatest length is counted with all 64 bits of {listed([f'x{r}' for r in dict.fromkeys(registers)])}. If the C type is shorter, such as int, a caller may leave anything in the upper half. Then the statement takes the whole number as the limit, and covers that call only if an end mark comes before it, or if the memory really is that long."
            for what, registers in limits or () if registers]


def null_lines(found):
    """The line on pointers that must not be NULL, a list, empty if there are none. `found`: `not_null` of what judge.lean says about conditions."""
    if not found:
        return []
    if found == "unknown":
        return ["NULL: this check could not read which pointers of the caller may be NULL. Look at `null` and `nullable` in the statement, and say it in your answer."]
    never, empty = found["never"], [n for n in found["empty"] if n not in found["never"]]
    said = [*([f"A call in which {' or '.join(never)} is NULL (0) is not covered."] if never else []),
            *([f"A call in which {' or '.join(empty)} is NULL (0) is covered at most if that array has no elements."] if empty else []),
            *([f"A call in which {' or '.join(found['buffers'])} is NULL (0) is covered only if that struct has no buffer there, or one of 0 bytes."] if found.get("buffers") else [])]
    return ["NULL: " + " ".join(said) + " The statement does not say what the function does then. Say it in your answer, too."] if said else []


def strange_registers(found):
    """The lines directly below the verdict if the statement speaks of registers that a caller in C does not expect there. `found`: what judge.lean says about the results of
    the claims from x2 on and about `Kept` with 20 or more, or with what is no number, in the author's own words. The two numbers that no claim may have are refused there."""
    lines = []
    if results := found.get("results"):
        names = listed([f"x{r}" for r in results])
        lines.append(f"The statement speaks of {names} as a result. A C function returns its result in x0, or x0 and x1. So what it says of {names} says nothing about what a caller in C gets.")
    for k in found.get("kept") or []:
        lost = {20: "x19", 21: "x19 and x20"}.get(k, f"x19 to x{min(k, 30) - 1}")
        lines.append(f"The statement uses `Kept` with {k} in words of its own. That says nothing about {lost}. x19 to x29 belong to the caller.")
    for text in found.get("unread") or []:
        lines.append(f"The statement uses `Kept` in words of its own with a number that `check` can't read: {text}. With 20 or more it says nothing about x19, which belongs to the caller.")
    return "".join("\n" + line for line in lines)


def leave_out_lines(found, guarded=False, joint=False, errno=False, never=False):
    """The lines directly below the verdict if the statement can leave out inputs. `found`: what judge.lean says about `allowed`, `inputs` and the fields of `blocks`.
    `guarded`: the claim is Memory.CertifiedGuarded, whose conditions get the argument registers and not the whole state."""
    named = {"allowed": "", "inputs": "limits for bits of the argument registers: ", "fields": "limits for fields that the caller gives: "}
    parts = [(lead + found[key]).replace("\n", "\n  ") for key, lead in named.items() if found.get(key)]
    apart = null_lines(found.get("not_null")) + area_lines(found.get("areas")) + count_lines(found.get("counts"), found.get("limits"))
    if not parts:
        return "".join("\n" + line for line in apart)
    several = len(parts) > 1
    lines = [f"MAY LEAVE OUT INPUTS: the statement says nothing about a call that does not meet {'all of these conditions' if several else 'this condition'}, not even that the function {'gets to one of its exits' if never else 'returns'}:",
             *("  " + part for part in parts)]
    if any("Claim.arg" in part for part in parts):
        lines.append("  Here `Claim.arg 64 s 0` is the number in x0 when the function is called, all 64 bits of it; `Claim.arg 32 s 1` is the lower half of x1.")
    # Only the form that `memory` writes for tab[idx], printed with or without the argument that Lean leaves out. With anything more beside it the author may say something about the slot itself.
    if re.fullmatch(r"\(Claim\.arg 64 s ([0-7])\)\.toNat < \d+ ∧\s+\(Claim\.arg 64 s \1\)\.toNat = ↑(OpenDoor\.\w+\.Selection\.ix|\(@OpenDoor\.\w+\.Selection\.ix inst✝?\))", found.get("allowed") or ""):
        lines.append("  `Selection.ix` stands for any slot of the table, and the theorem holds for each one. So the part behind ∧ leaves out no index that is a slot of the table; the part before it does leave out calls.")
    if guarded and found.get("allowed"):
        lines.append("  The first variable of `allowed` stands for the argument registers. If its name is x, `x 0` is the number in x0 when the function is called, all 64 bits of it, and so on up to `x 7`.")
    if joint and found.get("allowed"):
        lines.append("  `allowed` gets first the arguments, then the contents of the memory" + (", the value of `errno` at the start among them (`errno`)" if errno else "") + ": with the first variable c, `c.x 0` is the number in x0 when the function is called, all 64 bits of it, and `c.v` the numbers in v0, v1, ... .")
    return "\n" + "\n".join([*lines, "Say in your answer, in plain words, which inputs that leaves out.", *apart])


ENDS = "\n\r\v\f\x1c-\x1e\x85\u2028\u2029"        # what some program may take for the end of a line
FOREIGN = re.compile(rf"(?:^|(?<=[{ENDS}]))(?=[^\S{ENDS}]*VERDICT:)")


def marked(answer):
    """The answer of the judging program without control characters, and with a mark in front of each line that looks like a verdict. A name in the text that it reads can
    hold any sign, also the end of a line."""
    if isinstance(answer, str):
        return re.sub(r"(?m)^(?=\s*(?:CHECKED|VERDICT)\b)", "> ", sealed.plain(answer))
    if isinstance(answer, list):
        return [marked(x) for x in answer]
    return {k: marked(x) for k, x in answer.items()} if isinstance(answer, dict) else answer


class Marked(io.TextIOBase):
    """stdout for `main`. Messages of Lean and statements hold text of the author. If a line of it begins with `VERDICT:`, it gets a
    mark in front. So only the line of `command` begins that way, also if this program is killed before it can write that line."""
    def __init__(self, out):
        self.out, self.rest = out, ""

    def write(self, text):
        lines, end, self.rest = (self.rest + text).rpartition("\n")
        self.out.write(FOREIGN.sub("> ", lines + end))
        return len(text)

    def flush(self):
        self.out.flush()

    def finish(self):
        if self.rest:
            self.write("\n")
        self.flush()


def command():
    """`main`, and behind everything else one line for scripts, however `main` ends. Wrong options and --help end without it."""
    out = Marked(sys.stdout)
    why, answered = None, True
    try:
        with contextlib.redirect_stdout(out):
            code = main()
    except SystemExit as stop:
        if not isinstance(stop.code, str):
            out.finish()
            raise
        why, answered = stop.checked if isinstance(stop, naming.Differ) else stop.code, not isinstance(stop, NoAnswer)
    except BaseException:
        why = traceback.format_exc()
    out.finish()
    if why is not None:
        print(FOREIGN.sub("> ", why), file=sys.stderr, flush=True)
        code = 1
    if code in (0, CONDITIONAL, OWN_STATEMENT, trap_ends.CODE):
        print("Nobody has compared the statement with the request. Do that before you rely on this result.")
    if code == OWN_STATEMENT:
        print("\n".join(code.lines()), flush=True)
        return code
    print(NOTHING_PROVED if code == FORM_ONLY else "VERDICT: " + (code.words if code == trap_ends.CODE else {0: "checked", CONDITIONAL: "conditional", 1: "refused" if answered else "not judged"}[code]), flush=True)
    return code


if __name__ == "__main__":
    # joint.py and others import this file. This copy only starts the imported one, or there would be two of everything here, and `command` would not know a `NoAnswer` of joint.py.
    from tools.open_door import check
    sys.exit(check.command())
