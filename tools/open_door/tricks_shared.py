# SPDX-License-Identifier: Apache-2.0
"""Trials for descriptions that several statements use (OpenDoor/Shared/X.lean): when may `check` say that a description is shared, and what must it refuse? Whole runs of `check`, so slow, and not part of the unit tests.

    python3 -B -m tools.open_door.handbook --out BOOK --only soft --only enlarge
    python3 -B -m tools.open_door.tricks_shared --book BOOK --work NEW --lean COMMAND [TRIAL ...]

Each trial takes the finished example `soft` and moves the description of `step` into OpenDoor/Shared/Step.lean. The proof stays as it is. The last one does the same with `grow` of the example `enlarge`, a function that deals with blocks of memory. What `check` refuses before it starts Lean is tried in test_shared.py.
Where a trial has a word that `check` refuses in a file, that list of words is switched off for it (NO_WORDS): what refuses then is judge.lean alone."""
import argparse
import hashlib
import pathlib
import re
import shlex
import shutil
import subprocess
import sys

from . import check
from .tricks_common import last_line
from .tricks_examples import NO_WORDS

S = "OpenDoor.Shared.Step"
HEAD = "/- SPDX-License-Identifier: Apache-2.0 -/\nimport CertiFFI.Card.Entry.CallSafety.JointClaim\n{more}\nnoncomputable section\nnamespace OpenDoor.Shared.{name}\n" \
       "open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint\nset_option autoImplicit false\n\n{body}\nend OpenDoor.Shared.{name}\nend\n"
SAYS = "{ library := true, errno := true, inputs := [⟨0, 0, 32, []⟩], answer := .bits 0 0 32, allowed := fun _ _ => True }"
# The model stands in the example as the first of three; `of_example` takes it from there.
OLD_SAYS = re.compile(r"(?m)^def stepping : Described := .*\n")
OLD_MODEL = re.compile(r"(?s)(def models : Models header\.assumed :=\n  \()(.*?)(, \(\), \(\)\))")
CHANGE_AFTER_COPY = """import pathlib, sys
from tools.open_door import check
real = check.judged
def judged(*args, **more):
    file = pathlib.Path({file!r})
    file.write_text(file.read_text() + "-- changed while the check runs\\n")
    return real(*args, **more)
check.judged = judged
sys.exit(check.command())
"""
# check.py refuses this import before anything is compiled, and a shared file is compiled where OpenDoor/soft.lean doesn't stand. Both are switched off, so that judge.lean is asked.
READS_A_FUNCTION = """import shutil, sys
from tools.open_door import check
read, compiled = check.imports, check.compile_shared
def imports(text):
    return [m for m in read(text) if not (m == "OpenDoor.soft" and "namespace OpenDoor.Shared." in text)]
def compile_shared(command, folder, files, own):
    copy = own / "shared" / "OpenDoor" / "soft.lean"
    copy.parent.mkdir(parents=True)
    shutil.copy(folder / "OpenDoor" / "soft.lean", copy)
    check.compile_file(command, own / "shared", copy)
    return compiled(command, folder, files, own)
check.imports, check.compile_shared = imports, compile_shared
sys.exit(check.command())
"""
# The description of `grow` in the example `enlarge` with all that it is made of.
GROW = re.compile(r"(?ms)^/-- `struct box` at x0.*?(?=^def grow : Assumption)")
DEALING = "a description of a function that deals with blocks"


def shared(name, body, more=""):
    return HEAD.format(name=name, body=body, more=more)


def files(model, says=SAYS, extra="", more="", also={}):
    """The shared files: Step.lean, and `also`."""
    return {"Step": shared("Step", f"def says : Described := {says}\ndef model : Says.Model (.described says) :=\n  {model}\n{extra}", more)} | also


def trials(model):
    """{name: (shared files, how the proof names description and model, what stands in front of `step` in the proof, what must stand in the answer, what must not, what is switched off: words (True), nothing (False), the import (`imports`); None: the file changes)}.
    An answer that must stand there and begins with `!` is a refusal."""
    given = f"SHARED DESCRIPTION of step: `{S}.says`, with the model `{S}.model`, from OpenDoor/Shared/Step.lean, sha256 "
    own = ["SHARED FILE from which the header takes no description", "The author of the proof wrote this description"]
    says, its = f"{S}.says", f"{S}.model"
    plain = files(model)
    words = {"Words": shared("Words", "def fails : BitVec 32 := -1#32\n")}
    with_words = model.replace("-1#32", "OpenDoor.Shared.Words.fails", 1)
    return {
        "shared": (plain, says, its, "", [given, "  WHAT ONLY THIS STATEMENT SAYS", "room 32", "nobody has reviewed it", "Another answer that shows the same two names, the same sums and the same library"], ["SHARED FILE from"], False),
        "a shared file that imports another": (files(with_words, more="import OpenDoor.Shared.Words\n", also=words), says, its, "", [given, "It imports OpenDoor/Shared/Words.lean, sha256 "], ["SHARED FILE from"], False),
        "a description changed in place": (plain, "stepping", its, f"def stepping : Described := {{ {says} with library := true }}\n", own, ["SHARED DESCRIPTION"], False),
        "a constant that leads to the shared one": (plain, "stepping", its, f"def stepping : Described := {says}\n", own, ["SHARED DESCRIPTION"], False),
        "a description with an argument": (files(model, extra="def saysOf (_ : Nat) : Described := says\n"), f"({S}.saysOf 32)", its, "", own, ["SHARED DESCRIPTION"], False),
        "a model of its own": (plain, says, f"({model})", "", own, ["SHARED DESCRIPTION"], False),
        "a model from another shared file": (files(model, also={"Other": shared("Other", f"def model : Says.Model (.described {says}) :=\n  {model}\n", "import OpenDoor.Shared.Step\n")}),
                                             says, "OpenDoor.Shared.Other.model", "", ["SHARED FILES from which the header takes no description"], ["SHARED DESCRIPTION"], False),
        "a name outside its namespace": (files(model, extra=f"end {S}\ndef OpenDoor.soft.hidden : Nat := 0\nnamespace {S}\n"), says, its, "", ["!declares OpenDoor.soft.hidden. Everything in this file must stand in the namespace"], [], False),
        "the proof declares a name there": (plain, says, its, f"def _root_.{S}.extra : Nat := 0\n", [f"!your files declare {S}.extra, and no shared file does"], [], False),
        "an axiom that nothing uses": (files(model, extra="axiom anything : ∀ p : Prop, p\n"), says, its, "", ["!declares OpenDoor.Shared.Step.anything without a proof or a value"], [], True),
        "sorry in a theorem that nothing uses": (files(model, extra="theorem wrong : 1 = 2 := sorry\n"), says, its, "", ["!axioms beyond the standard ones in OpenDoor/Shared/Step.lean: [sorryAx]"], [], True),
        "`opaque` in a shared file": (files(model, extra="opaque hidden : Nat\n"), says, its, "", ["!declares OpenDoor.Shared.Step.hidden in a form that nobody can open"], [], True),
        "a shared file that imports the function's own file": (files(model, more="import OpenDoor.soft\n"), says, its, "", ["!OpenDoor.Shared.Step imports OpenDoor.soft. A shared file may import only the library and other shared files"], [], "imports"),
        "a file changed while the check runs": (plain, says, its, "", [given], ["SHARED FILE from"], None),
    }


def with_imports(text, function, parts):
    return text.replace(f"import OpenDoor.{function}\n", f"import OpenDoor.{function}\n" + "".join(f"import OpenDoor.Shared.{part}\n" for part in parts), 1)


def attempt(opts, name, trial, example):
    parts, says, its, front, wanted, never, off = trial
    text = OLD_SAYS.sub(lambda _: front, example, count=1)
    text = re.sub(r"\bstepping\b", lambda _: says, text)
    text = OLD_MODEL.sub(lambda m: m[1] + its + m[3], text, count=1)
    changed = CHANGE_AFTER_COPY.format(file=str(opts.work / short(name) / "OpenDoor" / "Shared" / "Step.lean"))
    return whole(opts, name, "soft", "soft", parts, {"Proof": with_imports(text, "soft", parts)}, wanted, never, {True: NO_WORDS, None: changed, "imports": READS_A_FUNCTION}.get(off))


def dealing(opts):
    """The proof and the example of `enlarge` as they are, with the description of `grow` in a shared file."""
    base = opts.book / "enlarge" / "OpenDoor" / "enlarge"
    proof, example = ((base / f"{part}.lean").read_text(encoding="utf-8") for part in ("Proof", "Example"))
    if not (own := GROW.search(proof)) or example.count("\nnoncomputable section\n") != 1:
        raise SystemExit("NOT TRIED: this trial no longer fits the example enlarge")
    parts = {"Grow": shared("Grow", own[0])}
    texts = {"Proof": with_imports(proof.replace(own[0], "open OpenDoor.Shared.Grow\n"), "enlarge", parts),
             "Example": example.replace("\nnoncomputable section\n", "\nnoncomputable section\nopen OpenDoor.Shared.Grow\n").replace("OpenDoor.enlarge.held", "OpenDoor.Shared.Grow.held")}
    wanted = ["SHARED DESCRIPTION of grow: `OpenDoor.Shared.Grow.growSays`, with the model `OpenDoor.Shared.Grow.growModel`, from OpenDoor/Shared/Grow.lean, sha256 ", "; the places in `.dealing` "]
    return whole(opts, DEALING, "enlarge", "enlarge.elf", parts, texts, wanted, ["SHARED FILE from"], None)


def short(name):
    return re.sub("[^a-z0-9]+", "-", name.lower()).strip("-")


def whole(opts, name, function, elf, parts, texts, wanted, never, code):
    """One run of `check`. `parts`: the shared files. `texts`: the files of the function that this trial changes. `code`: what runs in place of `check` itself."""
    from . import handbook
    folder = opts.work / short(name)
    shutil.copytree(opts.book / function, folder, ignore=shutil.ignore_patterns("*.olean*", "*.ilean", "*.ir*"))
    base = folder / "OpenDoor"
    (base / "Shared").mkdir()
    for part, text in parts.items():
        (base / "Shared" / f"{part}.lean").write_text(text, encoding="utf-8")
    for part, text in texts.items():
        (base / function / f"{part}.lean").write_text(text, encoding="utf-8")
    sums = {part: hashlib.sha256(text.encode()).hexdigest() for part, text in parts.items()}
    start = ["-c", code] if code else ["-m", "tools.open_door.check"]
    done = subprocess.run([sys.executable, "-B", *start, "--elf", str(opts.book / "programs" / elf), "--function", function, "--dir", str(folder), *shlex.split(handbook.RUNS[function][2]), "--lean", opts.lean],
                          cwd=check.ROOT, text=True, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (opts.work / f"{folder.name}.txt").write_text(done.stdout, encoding="utf-8")
    refused = any(x.startswith("!") for x in wanted)
    if done.returncode != (1 if refused else 4):
        return f"BAD: exit {done.returncode}: {done.stdout[-700:]}"
    if missing := [x for x in wanted if x.removeprefix("!") not in done.stdout]:
        return f"BAD: this doesn't stand in the answer: {missing}" + (f": {done.stdout[-500:]}" if refused else "")
    if there := [x for x in never if x in done.stdout]:
        return f"BAD: this must not stand in the answer: {there}"
    if not refused and (gone := [part for part, one in sums.items() if one not in done.stdout]):
        return f"BAD: the sum of {gone} is not that of the file that was compiled"
    return "ok, refused" if refused else "ok, conditional"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--book", required=True, type=pathlib.Path)
    parser.add_argument("--work", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("trial", nargs="*")
    opts = parser.parse_args(argv)
    opts.book = opts.book.resolve()
    example = (opts.book / "soft" / "OpenDoor" / "soft" / "Proof.lean").read_text(encoding="utf-8")
    if not OLD_SAYS.search(example) or not (model := OLD_MODEL.search(example)):
        raise SystemExit("NOT TRIED: these trials no longer fit the example soft")
    every = trials(model[2]) | {DEALING: None}
    if strange := set(opts.trial) - set(every):
        raise SystemExit(f"NOT TRIED: no such trial: {sorted(strange)}")
    opts.work.mkdir()
    opts.work, bad = opts.work.resolve(), 0
    for name in opts.trial or every:
        said = dealing(opts) if name == DEALING else attempt(opts, name, every[name], example)
        bad += not said.startswith("ok")
        print(f"{name}: {said}", flush=True)
    print(last_line(opts.trial, every, bad))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
