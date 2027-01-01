# SPDX-License-Identifier: Apache-2.0
"""An axiom that only an example theorem uses. With the joint claim `check` may ask for one theorem more: `Example.gives_NAME`, `Example.moves_NAME`, `Example.told_NAME`, `Example.hands_N`.
Each trial takes a finished example of the handbook, keeps its right theorem under another name, and proves the theorem that is asked for with an axiom of its own. All else is right, so the judge must refuse it for the axiom and name the theorem.
In a file of an author `check` refuses the word `axiom` before it starts Lean. So here that list of words is switched off: what refuses is judge.lean alone.
Slow (Lean), so not part of the unit tests: seven whole runs of `check`.

    python3 -B -m tools.open_door.handbook --out BOOK --only copy_text more enlarge
    python3 -B -m tools.open_door.tricks_examples --book BOOK --work NEW --lean COMMAND [--wrap COMMAND]

BOOK is the folder that the first command has made: programs, listings, paths and proofs. NEW gets a copy for each trial."""
import argparse
import pathlib
import re
import shlex
import shutil
import subprocess
import sys

from . import check, handbook

TRIALS = {"copy_text": ["gives_malloc"], "more": ["moves_realloc"], "more_array": ["moves_reallocarray"], "size_of": ["lent_find"], "copy_size": ["lent_find", "told_make"], "enlarge": ["told_grow", "hands_0"]}
# In a header with a function that lends memory the form without `Lending` says too little: {example: {theorem: the form that `check` must name}}. The theorem is true, so only its statement is wrong.
PLAIN = {"copy_size": {"told_make": "ExampleTold"}}
# `check` as it is, but for its list of refused words.
NO_WORDS = "import re, sys; from tools.open_door import check; check.refused.__defaults__ = (re.compile('(?P<word>(?!))'), ()); sys.exit(check.main())"


def with_axiom(text, function, theorem):
    """Example.lean with `theorem` proved by an axiom. The right one stays beside it, and gives the statement."""
    text, found = re.subn(rf"^theorem (Example\.)?{theorem} :", rf"theorem \g<1>{theorem}_right :", text, flags=re.M)
    if found != 1:
        raise ValueError(f"NOT TRIED: this trial no longer fits the example {function}")
    whole = f"OpenDoor.{function}.Example.{theorem}"
    return f"{text}\naxiom OpenDoor.{function}.anything (p : Prop) : p\ntheorem {whole} : type_of% {whole}_right := OpenDoor.{function}.anything _\n"


def in_plain_form(text, function, theorem, form):
    """Example.lean with `theorem` about `form`, proved from the right one about `formLending`, which stays beside it."""
    start = re.search(rf"^theorem {theorem} : (.*) := by$", text, flags=re.M)
    if not start or start[1].count(f".{form}Lending ") != 1 or (end := text.find("\nend OpenDoor.", start.end())) < 0:
        raise ValueError(f"NOT TRIED: this trial no longer fits the example {function}")
    plain = f"\ntheorem {theorem} : {start[1].replace(form + 'Lending ', form + ' ')} := {theorem}_right.imp fun _ e => e.plain\n"
    return text[:start.start()] + start[0].replace(f"theorem {theorem} :", f"theorem {theorem}_right :") + text[start.end():end] + plain + text[end:]


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--book", required=True, type=pathlib.Path)
    ap.add_argument("--work", required=True, type=pathlib.Path)
    ap.add_argument("--lean", required=True)
    ap.add_argument("--wrap", default="")
    opts = ap.parse_args(argv)
    opts.work.mkdir()
    bad = 0
    for function, theorems in TRIALS.items():
        elf, _, options, _, end = handbook.RUNS[function]
        for theorem, form in [(None, None), *((t, None) for t in theorems), *PLAIN.get(function, {}).items()]:
            name = f"{function}: " + (f"{theorem} about `{form}`" if form else f"{theorem} with an axiom" if theorem else "as in the handbook")
            work = opts.work / f"{function}-{theorem or 'right'}{'-plain' if form else ''}"
            shutil.copytree(opts.book / function, work, ignore=shutil.ignore_patterns("*.olean*", "*.ilean", "*.ir*"))
            file = work / "OpenDoor" / function / "Example.lean"
            if theorem:
                text = file.read_text(encoding="utf-8")
                file.write_text(in_plain_form(text, function, theorem, form) if form else with_axiom(text, function, theorem), encoding="utf-8")
            done = subprocess.run([*shlex.split(opts.wrap), sys.executable, "-B", "-c", NO_WORDS, "--elf", str(opts.book / "programs" / elf), "--function", function, "--dir", str(work),
                                   *shlex.split(options), "--lean", opts.lean], cwd=check.ROOT, text=True, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            (opts.work / f"{work.name}.txt").write_text(done.stdout, encoding="utf-8")
            if theorem:
                said = f"Use `Header.{form}Lending`." if form else f"axioms beyond the standard ones in OpenDoor.{function}.Example.{theorem}: [OpenDoor.{function}.anything]"
                good = done.returncode == 1 and said in done.stdout
            else:
                good = done.returncode == {"checked": 0, "conditional": 4}[end]
            bad += not good
            print(f"{'ok ' if good else 'BAD'} {name}: exit {done.returncode}" + ("" if good else f"\n{done.stdout[-1500:]}"), flush=True)
    print("as expected" if not bad else f"BAD: {bad}")
    return bool(bad)


if __name__ == "__main__":
    sys.exit(main())
