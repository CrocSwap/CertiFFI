# SPDX-License-Identifier: Apache-2.0
"""An axiom that only an example theorem uses. With the joint claim `check` may ask for one theorem more: `Example.gives_NAME`, `Example.moves_NAME`, `Example.told_NAME`, `Example.hands_N`.
Each trial takes a finished example of the handbook, keeps its right theorem under another name, and proves the theorem that is asked for with an axiom of its own. All else is right, so the judge must refuse it for the axiom and name the theorem.
In a file of an author `check` refuses the word `axiom` before it starts Lean. So here that list of words is switched off: what refuses is judge.lean alone.
Slow (Lean), so not part of the unit tests: seven whole runs of `check`.

    python3 -B -m tools.open_door.handbook --out BOOK --only copy_text --only more --only enlarge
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

TRIALS = {"copy_text": ["gives_malloc"], "more": ["moves_realloc"], "enlarge": ["told_grow", "hands_0"]}
# `check` as it is, but for its list of refused words.
NO_WORDS = "import re, sys; from tools.open_door import check; check.refused.__defaults__ = (re.compile('(?P<word>(?!))'),); sys.exit(check.main())"


def with_axiom(text, function, theorem):
    """Example.lean with `theorem` proved by an axiom. The right one stays beside it, and gives the statement."""
    text, found = re.subn(rf"^theorem (Example\.)?{theorem} :", rf"theorem \g<1>{theorem}_right :", text, flags=re.M)
    if found != 1:
        raise ValueError(f"NOT TRIED: this trial no longer fits the example {function}")
    whole = f"OpenDoor.{function}.Example.{theorem}"
    return f"{text}\naxiom OpenDoor.{function}.anything (p : Prop) : p\ntheorem {whole} : type_of% {whole}_right := OpenDoor.{function}.anything _\n"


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
        for theorem in [None, *theorems]:
            name = f"{function}: " + (f"{theorem} with an axiom" if theorem else "as in the handbook")
            work = opts.work / f"{function}-{theorem or 'right'}"
            shutil.copytree(opts.book / function, work, ignore=shutil.ignore_patterns("*.olean*", "*.ilean", "*.ir*"))
            file = work / "OpenDoor" / function / "Example.lean"
            if theorem:
                file.write_text(with_axiom(file.read_text(encoding="utf-8"), function, theorem), encoding="utf-8")
            done = subprocess.run([*shlex.split(opts.wrap), sys.executable, "-B", "-c", NO_WORDS, "--elf", str(opts.book / "programs" / elf), "--function", function, "--dir", str(work),
                                   *shlex.split(options), "--lean", opts.lean], cwd=check.ROOT, text=True, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            (opts.work / f"{work.name}.txt").write_text(done.stdout, encoding="utf-8")
            if theorem:
                said = f"axioms beyond the standard ones in OpenDoor.{function}.Example.{theorem}: [OpenDoor.{function}.anything]"
                good = done.returncode == 1 and said in done.stdout
            else:
                good = done.returncode == {"checked": 0, "conditional": 4}[end]
            bad += not good
            print(f"{'ok ' if good else 'BAD'} {name}: exit {done.returncode}" + ("" if good else f"\n{done.stdout[-1500:]}"), flush=True)
    print("as expected" if not bad else f"BAD: {bad}")
    return bool(bad)


if __name__ == "__main__":
    sys.exit(main())
