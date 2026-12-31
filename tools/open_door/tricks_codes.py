# SPDX-License-Identifier: Apache-2.0
"""Statements that name the code of a called function, checked without --callee. `check` must refuse them: it has not compared that code with the program
file, so it can be the code of an old listing or of another program. And one that it must accept: a finished proof that names the right code, with --callee.
Without --callee the same files are refused before Lean starts, because one imports a file of the called function. Slow (some seconds for each, with Lean; the finished proof longer), so not part of the unit tests.

    python3 -B -m tools.open_door.tricks_codes --elf FILE --dir DIR --work NEW --lean COMMAND [TRICK ...]

NEW is a folder that does not exist yet. COMMAND is as for `check`, with {dir} for the folder of the proof. DIR holds the finished handbook example
`reset_count` with the function `zero_count` that it calls, FILE is its program.
"""
import argparse
import pathlib
import re
import shutil
import subprocess
import sys

from tools.open_door import check
from tools.open_door.test_check import RET, laid

ZERO = (0xB900001F, 0xB900041F, RET)
PROGRAMS = {"reset_count": {"zero_count": ZERO, "reset_count": (0xA9BF7BFD, 0x910003FD, ("bl", "zero_count"), 0xA8C17BFD, RET)},
            "clear_count": {"zero_count": ZERO, "clear_count": (0xA9BF7BFD, 0x910003FD, 0xA8C17BFD, 0x14000000 | (-6 & ((1 << 26) - 1)))}}     # b zero_count
# `other` stands at the address of zero_count, but it is only a `ret`. Each statement is true: a claim follows from itself.
PROOF = """import OpenDoor.{f}.Paths
import CertiFFI.Card.Entry.CallSafety.Claim
namespace OpenDoor.{f}
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk
noncomputable def text : Listing.Text := ⟨0, 1, fun _ => 0xD65F03C0, fun _ => .ret ⟨30⟩, fun i => (Listing.Op.ret ⟨30⟩).indices i⟩
noncomputable def other : Claim.Code := ⟨{at:#x}, text, fun _ => 1⟩
def Says (f : Claim.Code) (fs : List Claim.Code) : Prop := Claim.Scalar 64 f fs 18 0 (fun _ => 5) (fun s => Claim.arg 64 s 0)
{more}
theorem result : Says code {list} → Says code {list} := id
theorem Example.runs : True := trivial
end OpenDoor.{f}
"""
OTHER = "other, which was not compared with the program file. Give its function with --callee"
# name: (the calling function, more lines, the list of called codes, what the judge must say)
TRICKS = {
    "only a call": ("reset_count", "", "[]", "Example.runs does not use OpenDoor.reset_count.result"),       # Not refused for a code. This example is an empty one.
    "another code, a call": ("reset_count", "", "[other]", OTHER),
    "another code, a jump at the end": ("clear_count", "", "[other]", OTHER),
    "a field": ("reset_count", "structure Pair where\n  one : Claim.Code\nnoncomputable def pair : Pair := ⟨other⟩", "[pair.one]", OTHER),
    "a list": ("reset_count", "noncomputable def others : List Claim.Code := [other]", "others", OTHER),
    "a function": ("reset_count", "noncomputable def g (_ : Nat) : Claim.Code := other", "[g 0]", OTHER),
}
# name: (more options of `check`, its exit code, what it must say)
FINISHED = {
    "the right code, given with --callee": (("--callee", "zero_count"), 0, "VERDICT: checked"),
    "the same files without --callee": ((), 1, "NOT CHECKED: OpenDoor/reset_count/Memory.lean imports OpenDoor.zero_count.Memory, which is not one of the files of this check"),      # So nobody asks about the code.
}


def finished(opts, trick, folder):
    """The handbook example as it is. Only its sources are copied: `check` compiles them itself."""
    options, code, wanted = FINISHED[trick]
    shutil.copytree(opts.dir / "OpenDoor", folder / "OpenDoor", ignore=lambda at, names: [x for x in names if (pathlib.Path(at) / x).is_file() and not x.endswith((".lean", ".json"))])
    done = subprocess.run([sys.executable, "-B", "-m", "tools.open_door.check", "--elf", str(opts.elf), "--function", "reset_count", *options, "--dir", str(folder),
                           "--lean", opts.lean.replace("{dir}", str(folder))], cwd=check.ROOT, capture_output=True, text=True)
    said = done.stdout + done.stderr
    fits = wanted in said and "zero_count" in said and "FAILED" not in said
    return "ok" if done.returncode == code and fits else f"BAD: exit {done.returncode}: {said[-1500:]}"


def attempt(opts, trick):
    folder = opts.work / re.sub("[^a-z]+", "-", trick)
    if trick in FINISHED:
        return finished(opts, trick, folder)
    name, more, codes, wanted = TRICKS[trick]
    elf, base = folder / "pair.elf", folder / "OpenDoor"
    (base / name).mkdir(parents=True)
    elf.write_bytes(laid(PROGRAMS[name]))
    (base / f"{name}.lean").write_text(check.written(elf, name)[0], encoding="utf-8")
    (base / name / "Paths.lean").write_text(f"import OpenDoor.{name}\n", encoding="utf-8")      # `paths` writes none if every way comes to the call.
    at = check.function(elf.read_bytes(), "zero_count")[0]
    (base / name / "Proof.lean").write_text(PROOF.format(f=name, at=at, more=more, list=codes), encoding="utf-8")
    (base / name / "Example.lean").write_text(f"import OpenDoor.{name}.Proof\n", encoding="utf-8")
    done = subprocess.run([sys.executable, "-B", "-m", "tools.open_door.check", "--elf", str(elf), "--function", name, "--dir", str(folder),
                           "--lean", opts.lean.replace("{dir}", str(folder))], cwd=check.ROOT, capture_output=True, text=True)
    said = done.stdout + done.stderr
    # Only the judge's own words count: the line about the call says "was not compared", too.
    return "ok" if done.returncode and "FAILED" not in said and wanted in said.partition("NOT CHECKED: ")[2] else f"BAD: {said[-1500:]}"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("--elf", "--dir", "--work"):
        parser.add_argument(name, required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("trick", nargs="*", default=[*FINISHED, *TRICKS])
    opts = parser.parse_args()
    opts.elf, opts.dir, opts.work = opts.elf.resolve(), opts.dir.resolve(), opts.work.resolve()
    opts.work.mkdir(parents=True)
    bad = 0
    for trick in opts.trick:
        said = attempt(opts, trick)
        bad += said != "ok"
        print(f"{trick}: {said}", flush=True)
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
