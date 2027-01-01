# SPDX-License-Identifier: Apache-2.0
"""`check --cores`: forged proofs that judge.lean must refuse, also if the kernel checks the theorems in parts. Slow, so not part of the unit tests.

    python3 -B -m tools.open_door.handbook --out BOOK --only text_size given view_at
    python3 -B -m tools.open_door.tricks_parts --elf F --dir DIR --book BOOK --work NEW --lean COMMAND --library COMMAND [--rounds N] [TRICK ...]

The options are those of `tricks`; COMMAND has {dir}. All trials of `tricks` run with four threads, and those that only a check in parts could let through. `--rounds`: so often each
of these, for the order of the parts is another one each time. "the kernel directly": parts_test.lean gives both ways the same constants and compares the answers. "joint": the whole `check --joint` on examples of the handbook, with and without
--cores: the same exit code and the same text but for the line IN PARTS; and with a false lemma in Proof.lean it is refused. --library is the `--lean` of `check`, without {dir}.
"the kernel runs out of time in a part": the honest proof, and a copy of judge.lean whose kernel gets only one step for each proof that it checks in a part. The answer must be NO ANSWER."""
import argparse
import pathlib
import shlex
import shutil
import subprocess
import sys
from unittest import mock

from tools.open_door import check, handbook, tricks, tricks_common, tricks_examples

HEAD = """
def leaves : Nat → Nat → Bool | 0, a => Nat.ble 0 a | n + 1, a => leaves n (2 * a) && leaves n (2 * a + 1)
def Long : Prop := leaves 60 1 = true
noncomputable def flips (n : Nat) : Bool := Nat.rec (motive := fun _ => Bool) true (fun _ r => Bool.rec true false r) n
def Deep : Prop := flips 3000000 = true
def Goal : Prop := Claim.ReadsBlocks 64 code [block] 2 0 (fun _ _ => 3) (fun _ x => model x.1.1[0] x.1.2.1[0] + 1)
open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  Lean.withOptions (fun o => o.setBool `debug.skipKernelTC true) do
    let goal := (← getConstInfo ``Goal).value!
    let put (n : Name) (type value : Expr) : CoreM Unit := Lean.addDecl (.thmDecl { name := `OpenDoor.sum_ab ++ n, levelParams := [], type, value })
    let made (n : Name) : Expr := mkConst (`OpenDoor.sum_ab ++ n)
    let yes := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``true)
    let after (type : Expr) (n : Name) (value : Expr) : Expr := .app (.lam `x type value .default) (made n)
"""
LONG, FALSE, INTRO = "(mkConst ``Long)", "(mkConst ``False)", "(mkConst ``True.intro)"
END = "    put `result goal (mkApp2 (mkConst ``False.elim [levelZero]) goal (made `bad))\n"
# What stands in place of the proof, and what the refusal must say. `Long` has no end: a judge that waits for it never answers.
FORGED = {
    "each proves the other": ("    put `one goal (made `two)\n    put `two goal (made `one)\n    put `result goal (made `one)\n", "unknown constant"),
    "proves itself": ("    put `result goal (made `result)\n", "unknown constant"),
    "rests on a false lemma": (f"    put `bad {FALSE} {INTRO}\n" + END, "sum_ab.bad"),
    "a false lemma beside a check without end": (f"    put `long {LONG} yes\n    put `bad {FALSE} {INTRO}\n" + END, "sum_ab.bad"),
    "a definition without end behind a false lemma": (f"    put `bad {FALSE} {INTRO}\n    Lean.addDecl (.defnDecl {{ name := `OpenDoor.sum_ab.late, levelParams := [], type := mkConst ``Nat, hints := .opaque, safety := .safe, "
                                                      f"value := after {FALSE} `bad (.letE `h {LONG} yes (mkRawNatLit 1) false) }})\n" + END, "sum_ab.bad"),
    "a definition out of a false lemma": (f"    put `bad {FALSE} {INTRO}\n    Lean.addDecl (.defnDecl {{ name := `OpenDoor.sum_ab.late, levelParams := [], type := mkConst ``Nat, hints := .opaque, safety := .safe, "
                                          "value := mkApp2 (mkConst ``False.elim [Level.one]) (mkConst ``Nat) (made `bad) })\n" + END, "sum_ab.bad"),
    "a statement that has no type": (f"    put `odd (mkApp (mkConst ``True) (mkConst ``True)) {INTRO}\n    put `bad {FALSE} (after (mkConst ``True) `odd {INTRO})\n" + END, "sum_ab.odd"),
    "a lemma too deep for the kernel": ("    put `deep (mkConst ``Deep) yes\n", "NO ANSWER: Lean's kernel ran out of depth"),
}


def change(text, name):
    body, _ = FORGED[name]
    if name.startswith("a lemma too deep"):       # In front of the honest proof, which stays.
        at = text.index(tricks.MAIN)
        return text[:at] + HEAD + body + "\n" + text[at:]
    return tricks.cut(text, HEAD + body)


PARTS = {name: ("Proof", lambda t, name=name: change(t, name), wanted) for name, (_, wanted) in FORGED.items()}
DIRECT = "the kernel directly"
# Only the proofs of theorems get the limit, not the statements and definitions, which the kernel checks at once. Many parts can fail then; the reason must be the limit, not that the others were stopped.
# Which one comes first is open: Lean also puts lemmas of its own about definitions of the library into the author's file.
TIME = "the kernel runs out of time in a part"
ASKED, TIRED = "match env.addDeclCore 0 0 d (some shared.stop) with", "match env.addDeclCore (if d matches .thmDecl _ then 1 else 0) 0 d (some shared.stop) with"
PARTS[TIME] = ("Proof", lambda t: t, "NO ANSWER: Lean's kernel ran out of time when it checked the proof again (while replaying declaration '")
# A function of a library, a called function with a proof, a file at any address.
JOINT = {f"joint: {function}": function for function in ("text_size", "given", "view_at")}
LEMMA = """
open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  Lean.withOptions (fun o => o.setBool `debug.skipKernelTC true) do
    Lean.addDecl (.thmDecl { name := `OpenDoor.NAME.bad, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
"""


def tired(work):
    """The file of a judge that gives up in every part."""
    text = check.JUDGE.read_text(encoding="utf-8")
    if text.count(ASKED) != 1:
        raise SystemExit(f"NOT TRIED: this stands no longer once in the file: {ASKED}")
    work.mkdir(parents=True, exist_ok=True)
    file = work.resolve() / "judge_tired.lean"
    file.write_text(text.replace(ASKED, TIRED), encoding="utf-8")
    return file


def directly(opts):
    folder = opts.work.resolve() / "directly"
    folder.mkdir(parents=True)
    command = opts.lean.replace("{dir}", str(folder)).split()
    for name, more in (("judge", ["-o", str(folder / "judge.olean")]), ("parts_test", ["-j4"])):
        file = shutil.copy(check.JUDGE.with_name(f"{name}.lean"), folder)
        status, text = check.run(command, folder, file, *more)
        if status:
            return f"BAD: {text[-1500:]}"
    lines = [line for line in text.splitlines() if line.startswith(("ok ", "BAD "))]
    return f"ok, {len(lines)} answers" if len(lines) == 27 and all(line.startswith("ok ") for line in lines) else f"BAD: {text[-3000:]}"


def whole(opts, function):
    """`check --joint` as today, in parts, and in parts with a false lemma that nothing uses. The last one without the list of refused words: judge.lean alone must refuse it."""
    elf, _, options, _, end = handbook.RUNS[function]
    said = {}
    for way, start, more in (("today", ["-m", "tools.open_door.check"], []), ("parts", ["-m", "tools.open_door.check"], ["--cores", "4"]),
                             ("false", ["-c", tricks_examples.NO_WORDS], ["--cores", "4"])):
        folder = opts.work.resolve() / f"{function}-{way}"
        shutil.copytree(opts.book / function, folder, ignore=shutil.ignore_patterns("*.olean*", "*.ilean", "*.ir*"))
        if way == "false":
            with open(folder / "OpenDoor" / function / "Proof.lean", "a", encoding="utf-8") as file:
                file.write(LEMMA.replace("NAME", function))
        done = subprocess.run([sys.executable, "-B", *start, "--elf", str(opts.book / "programs" / elf), "--function", function, "--dir", str(folder), *shlex.split(options), "--lean", opts.library, *more],
                              cwd=check.ROOT, text=True, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        said[way] = done.returncode, done.stdout
    line = check.IN_PARTS.format(4) + "\n"
    faults = []
    if said["today"][0] != {"checked": 0, "conditional": 4}[end] or line in said["today"][1]:
        faults.append(f"today: exit {said['today'][0]}: {said['today'][1][-1500:]}")
    if said["parts"][1].count(line) != 1 or (said["parts"][0], said["parts"][1].replace(line, "")) != said["today"]:
        faults.append(f"in parts: exit {said['parts'][0]}, another answer: {said['parts'][1][-1500:]}")
    if said["false"][0] != 1 or f"while replaying declaration 'OpenDoor.{function}.bad'" not in said["false"][1]:
        faults.append(f"false lemma: exit {said['false'][0]}: {said['false'][1][-1500:]}")
    return "BAD: " + "\n".join(faults) if faults else f"ok, {end} both ways, with the same text; the false lemma is refused"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--elf", required=True, type=pathlib.Path)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--work", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--book", type=pathlib.Path, help="needed for the trials of the joint claim")
    parser.add_argument("--library", help="needed for the trials of the joint claim")
    parser.add_argument("--rounds", type=int, default=3)
    every = [DIRECT, *JOINT, *PARTS, *tricks.TRICKS]
    parser.add_argument("trick", nargs="*", default=every)
    opts = parser.parse_args()
    if set(JOINT) & set(opts.trick) and not (opts.book and opts.library):
        parser.error("the trials of the joint claim need --book and --library")
    address, words = check.function(opts.elf.read_bytes(), tricks.NAME)
    _, widths = check.written(opts.elf, tricks.NAME)
    tricks.TRICKS.update(PARTS)
    work, bad = opts.work, 0
    for trick in opts.trick:
        for turn in range(opts.rounds if trick in PARTS else 1):
            opts.work = work / str(turn)
            with mock.patch.object(check, "JUDGE", tired(opts.work) if trick == TIME else check.JUDGE):
                said = directly(opts) if trick == DIRECT else whole(opts, JOINT[trick]) if trick in JOINT else tricks.attempt(opts, trick, address, words, widths, cores=4)
            bad += not said.startswith("ok")
            print(f"{trick}: {said}", flush=True)
    print(tricks_common.last_line([] if opts.trick is every else opts.trick, every, bad))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
