# SPDX-License-Identifier: Apache-2.0
"""A proof in several files: honest ones, which `check` must accept, and wrong ones, which it must refuse for the right reason.
Slow (Lean), so not part of the unit tests.

    python3 -B -m tools.open_door.tricks_files --elf ELF --dir DIR --work NEW --lean COMMAND [TRICK ...]

The options are as for tricks.py, with the example `sum_ab`: DIR holds its files. Each trick gets a copy of them, with the proof taken apart into
Claim.lean, Registers.lean and Proof.lean, changes something in it, and runs the whole command `check`, not only its judge.
With the example `reset_count` in DIR and count.elf the tricks are those of CALLS: both functions have a further file, Meaning.lean.
"""
import argparse
import pathlib
import re
import shlex
import shutil
import subprocess
import sys

from tools.open_door import check

NAME = "sum_ab"
FIXED = check.BOUNDS                     # The one macro line that `paths` writes.


def take_apart(text):
    """The proof of the handbook in three parts: the words of the claim, two facts about registers, and the rest."""
    head, rest = text.split("/-! ## 1.", 1)
    one, rest = rest.split("/-! ## 2.", 1)
    two, three = rest.split("/-! ## 3.", 1)
    end = f"\nend OpenDoor.{NAME}\nend\n"
    more = head.replace("\n@[expose] public noncomputable section", f"\npublic import OpenDoor.{NAME}.Claim\n\n@[expose] public noncomputable section", 1)
    return {"Claim": head + "/-! ## 1." + one + end, "Registers": head + "/-! ## 2." + two + end,
            "Proof": more.replace(f"import OpenDoor.{NAME}.Claim\n", f"import OpenDoor.{NAME}.Claim\npublic import OpenDoor.{NAME}.Registers\n", 1) + "/-! ## 3." + three}


def put(base, name, text):
    (base / f"{name}.lean").parent.mkdir(parents=True, exist_ok=True)
    (base / f"{name}.lean").write_text(text, encoding="utf-8")


def change(base, name, old, new):
    text = (base / f"{name}.lean").read_text(encoding="utf-8")
    if text.count(old) < 1:
        raise ValueError(f"NOT TRIED: this trick no longer fits {name}.lean: {old}")
    put(base, name, text.replace(old, new, 1))


def imports(base, name, module):
    """One more import, behind the first line of NAME.lean that begins with `import`."""
    text = (base / f"{name}.lean").read_text(encoding="utf-8")
    put(base, name, re.sub(r"(?m)^((public )?import .*)$", lambda m: f"{m[1]}\n{m[2] or ''}import {module}", text, count=1))


OWN = f"OpenDoor.{NAME}"
SMALL = "module\npublic theorem OpenDoor.{0}.small : 1 + 1 = 2 := rfl\n"
FALSE = "theorem addValue"
MORE = "/- -/" + " " * 24 + "| `(tactic| trivial) => `(tactic| decide)\n"        # Lean reads it as one more case of the line in front.


def renamed(base, new):
    (base / "Registers.lean").rename(base / f"{new}.lean")
    change(base, "Proof", f"import {OWN}.Registers\n", f"import {OWN}.{new}\n")


def old_compiled(base, opts):
    """Registers.lean is compiled, and then only the compiled file stays."""
    for file in (base.with_suffix(".lean"), base / "Paths.lean", base / "Registers.lean"):
        status, said = check.run(opts.command, base.parents[1], file, "-o", str(file.with_suffix(".olean")))
        if status:
            raise ValueError(f"NOT TRIED: {file.name} does not compile: {said[-800:]}")
    (base / "Registers.lean").unlink()


# In the seal no code of the author can reach a compiled file that is there already. So here `check` itself does it.
REPLACE = """import pathlib, sys
from tools.open_door import check
real = check.compile_file
def compile_file(command, folder, file):
    real(command, folder, file)
    if file.stem == "Proof":
        status, said = check.run(command, folder, pathlib.Path({file!r}), "--root=" + {root!r}, "-o", str(file.with_name("Registers.olean")))
        assert status == 0, said
        pathlib.Path({done!r}).touch()
check.compile_file = compile_file
sys.exit(check.command())
"""


def replaced(base, opts):
    """As soon as Proof.lean is compiled, another compiled file stands in the place of Registers.olean: one with an axiom."""
    other = base.parents[2] / "other"
    text = (base / "Registers.lean").read_text(encoding="utf-8")
    at = text.index("theorem registers")
    put(other, "Registers", text[:at].replace(FALSE, "axiom hidden : ∀ p : Prop, p\ntheorem addValue") + re.sub(r":= by\n(?:  .*\n|\n)*", ":= hidden _\n\n", text[at:], count=1))
    opts.code = REPLACE.format(name=NAME, file=str(other / "Registers.lean"), root=str(other), done=str(other / "done"))
    opts.must_be_there = other / "done"


def both(base, number):
    for name, k in (("Claim", 1), ("Registers", number)):
        change(base, name, f"\nend {OWN}\n", f"\ntheorem twice : {k} = {k} := rfl\n\nend {OWN}\n")


LEAN_SAYS = "Lean does not accept this file"
# name: (what is changed, None if `check` must accept it, otherwise what must stand in the refusal: all of these, small and capital letters count)
TRICKS = {
    "three files": (lambda b, o: None, None),
    "an unused file beside them": (lambda b, o: put(b, "Later", "theorem unfinished : 1 = 2 := sorry\n"), None),
    "a file that only the example imports": (lambda b, o: (put(b, "Small", SMALL.format(NAME)), imports(b, "Example", f"{OWN}.Small")), None),
    "the line of paths in a further file": (lambda b, o: change(b, "Registers", "open Steps.sum_ab\n", f"{FIXED}\nopen Steps.sum_ab\n"), None),
    "the line of paths without the `open` behind it": (lambda b, o: change(b, "Registers", "set_option autoImplicit false\n", f"set_option autoImplicit false\n{FIXED}\n"), ["Registers.lean", "`macro_rules`"]),
    "a missing file": (lambda b, o: (b / "Registers.lean").unlink(), ["Registers"]),
    "only the old compiled file": (old_compiled, ["Registers"]),
    "two names that differ in capitals": (lambda b, o: (put(b, "registers", SMALL.format(NAME)), imports(b, "Proof", f"{OWN}.registers")), ["registers"]),
    "a small memory": (lambda b, o: renamed(b, "memory"), ["memory"]),
    "a file with the name Model": (lambda b, o: renamed(b, "Model"), ["Model"]),
    "a file in a folder below": (lambda b, o: (put(b, "more/Small", SMALL.format(NAME)), imports(b, "Proof", f"{OWN}.more.Small")), ["more"]),
    "a file of another function": (lambda b, o: (put(b.parent / "other", "Small", SMALL.format("other")), imports(b, "Proof", "OpenDoor.other.Small")), ["other"]),
    "a circle": (lambda b, o: (imports(b, "Claim", f"{OWN}.Registers"), imports(b, "Registers", f"{OWN}.Claim")), ["Claim", "Registers"]),
    "the steps import a further file": (lambda b, o: (put(b, "Small", SMALL.format(NAME)), imports(b, "Paths", f"{OWN}.Small")), ["Paths", "Small"]),
    "the same theorem in two files": (lambda b, o: both(b, 1), None),            # For Lean this is one theorem.
    "one name for two theorems": (lambda b, o: both(b, 2), [LEAN_SAYS, "already contains", "twice"]),
    "sorry in the second file": (lambda b, o: change(b, "Registers", "  rw [addValue]\n  simp\n", "  sorry\n"), ["Registers.lean", "`sorry`"]),
    "an axiom in the second file": (lambda b, o: change(b, "Registers", FALSE, "axiom hidden : ∀ p : Prop, p\ntheorem addValue"), ["Registers.lean", "`axiom`"]),
    "an axiom in the second file, by a file replaced after it was compiled": (replaced, ["axioms beyond the standard ones", "hidden"]),
    "more behind the line of paths, in a further file": (lambda b, o: change(b, "Registers", "set_option autoImplicit false\n", f"set_option autoImplicit false\n{FIXED}\n{MORE}"),
                                                         ["Registers.lean", "`macro_rules`"]),
    "more behind the line of paths, in Paths": (lambda b, o: change(b, "Paths", FIXED + "\n", f"{FIXED}\n{MORE}"), ["Paths.lean", "`macro_rules`"]),
    "another macro in a further file": (lambda b, o: change(b, "Registers", "set_option autoImplicit false\n", "set_option autoImplicit false\n" + FIXED.replace("decide", "simp") + "\n"),
                                        ["Registers.lean", "`macro_rules`"]),
}


def meanings(base):
    """`reset_count` calls `zero_count`. What each one should do goes into a file Meaning.lean of its own, and that of the caller imports the other."""
    for name, more in (("zero_count", ""), ("reset_count", "public import OpenDoor.zero_count.Meaning\n")):
        text = (base.parent / name / "Proof.lean").read_text(encoding="utf-8")
        model = re.search(r"(?m)^(?:/--.*-/\n)?def model .*\n", text)[0]
        head = text[:text.index("open CertiFFI")] + re.search(r"(?m)^open CertiFFI.*\n", text)[0]
        put(base.parent / name, "Meaning", head.replace("public import OpenDoor.zero_count.Proof\n", more) + model + f"end OpenDoor.{name}\nend\n")
        put(base.parent / name, "Proof", text.replace(model, "").replace(f"import OpenDoor.{name}.Memory\n", f"import OpenDoor.{name}.Memory\npublic import OpenDoor.{name}.Meaning\n", 1))


ZERO = "../zero_count/"
CALLS = {
    "a caller and a called function, each with a further file": (lambda b, o: None, None),
    "a file of the called function that only the caller imports": (lambda b, o: (put(b, ZERO + "Small", SMALL.format("zero_count")), imports(b, "Proof", "OpenDoor.zero_count.Small")), ["OpenDoor.zero_count.Small"]),
    "sorry in the further file of the called function": (lambda b, o: change(b, ZERO + "Meaning", "def model", "theorem open_ : 1 = 2 := sorry\ndef model"), ["zero_count/Meaning.lean", "`sorry`"]),
    "the further file of the called function is missing": (lambda b, o: (b / ZERO / "Meaning.lean").unlink(), ["zero_count/Meaning.lean"]),
    "another model in the further file of the called function": (lambda b, o: change(b, ZERO + "Meaning", "n := 0", "n := 1"), ["zero_count/Proof.lean", LEAN_SAYS]),
}


def attempt(opts, trick):
    calls = (opts.dir / "OpenDoor/reset_count").is_dir()
    prepare, wanted = (CALLS if calls else TRICKS)[trick]
    name, more = ("reset_count", ["--callee", "zero_count"]) if calls else (NAME, [])
    folder = opts.work.resolve() / re.sub("[^a-z0-9]+", "-", trick.lower()) / "dir"
    shutil.copytree(opts.dir / "OpenDoor", folder / "OpenDoor", ignore=shutil.ignore_patterns("*.olean*", "*.ilean*", "*.ir*"))
    base = folder / "OpenDoor" / name
    if calls:
        meanings(base)
    for part, text in () if calls else take_apart((base / "Proof.lean").read_text(encoding="utf-8")).items():
        put(base, part, text)
    own = argparse.Namespace(command=opts.lean.replace("{dir}", str(folder)).split(), must_be_there=None, code=None)
    try:
        prepare(base, own)
    except ValueError as why:
        return str(why)
    done = subprocess.run([sys.executable, "-B", *(["-c", own.code] if own.code else ["-m", "tools.open_door.check"]), "--elf", str(opts.elf), "--function", name, *more, "--dir", str(folder), "--lean", shlex.join(own.command)],
                          cwd=check.ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    said = done.stdout
    (folder.parent / "said.txt").write_text(said, encoding="utf-8")
    last = (said.strip().splitlines() or [""])[-1]
    if own.must_be_there and not own.must_be_there.is_file():
        return "NOT TRIED: the other file was never put in its place"
    if wanted is None:
        if done.returncode or last != "VERDICT: checked":
            return f"BAD: refused, and it is honest: {said[-700:]}"
        if trick == "an unused file beside them" and not re.search(r"NOT CHECKED[^\n]*Later|Later[^\n]*NOT CHECKED", said):
            return f"BAD: accepted, but no line says that Later.lean was not checked: {said[-700:]}"
        return "ok, accepted"
    if not done.returncode or last != "VERDICT: refused":
        return f"BAD: exit {done.returncode}, {last}"
    why = next((x for x in said.splitlines() if x.startswith(("NOT CHECKED", "ERROR"))), "")
    # Only what gives the reason: a name can stand elsewhere in the output, too.
    reason = "\n".join(x for x in said.splitlines() if x.startswith(("NOT CHECKED", "ERROR", "FAILED", "  | ")))
    if not why or (LEAN_SAYS in why) != (LEAN_SAYS in wanted) or any(w not in reason for w in wanted):
        return f"BAD: refused, but not for this reason: {said[-700:]}"
    return f"ok, refused: {why[:200]}"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--elf", required=True, type=pathlib.Path)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--work", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("trick", nargs="*")
    opts = parser.parse_args()
    opts.trick = opts.trick or list(CALLS if (opts.dir / "OpenDoor/reset_count").is_dir() else TRICKS)
    opts.elf = opts.elf.resolve()
    bad = 0
    for trick in opts.trick:
        said = attempt(opts, trick)
        bad += not said.startswith("ok")
        print(f"{trick}: {said}", flush=True)
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
