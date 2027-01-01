# SPDX-License-Identifier: Apache-2.0
"""Trials for `check --joint --form-only`: it reads the form of a statement before there is a proof, and must never look like a verdict.

    python3 -B -m tools.open_door.tricks_form --function NAME --dir DIR -- OPTIONS OF CHECK

DIR holds a finished proof for the joint claim whose Example.lean has `theorem NAME.result : STATEMENT where` or `:= PROOF`, and OPTIONS are those with which `check` accepts it, without
--function and --dir. The statement must name `value`, a definition of the author's. Every trial is a whole run of `check` in a folder of its own."""
import argparse
import hashlib
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

from . import check
from .tricks_common import last_line

BEGIN = re.compile(r"^theorem result :\s", re.M)
PROOF = re.compile(r"\s+(?:where\n|:= )")


def gap(text, change=lambda statement: statement, proof="sorry"):
    """Example.lean up to the statement of `result`, with a gap for its proof and nothing behind it."""
    start = BEGIN.search(text).end()
    # The proof begins behind the last closing bracket: `(Choice := Unit)` in a statement is none.
    depth, end = 0, None
    for m in re.finditer(r"[(\[{⟨]|[)\]}⟩]|" + PROOF.pattern, text[start:]):
        depth += (m[0] in "([{⟨") - (m[0] in ")]}⟩")
        if depth == 0 and PROOF.fullmatch(m[0]):
            end = start + m.start()
            break
    return f"{text[:start]}{change(text[start:end])} := {proof}\n"


def other_value(before):
    """The statement with the definition `gapped` in place of `value`. `before`: `gapped` itself."""
    def change(text):
        whole = gap(text, lambda s: re.sub(r"\bvalue\b", "gapped", s))
        assert "gapped" in whole, "the statement doesn't name `value`"
        return BEGIN.sub(lambda m: f"{before}\n{m[0]}", whole, count=1)
    return change


# Name: (what becomes of Example.lean, is --form-only given, the exit code, what the answer must say)
TRIALS = {
    "finished proof": (lambda t: t, True, check.FORM_ONLY, "The form of this statement fits"),
    "statement with a gap": (gap, True, check.FORM_ONLY, "The form of this statement fits"),
    "a gap without the option": (gap, False, 1, "contains `sorry`"),
    "another refused word": (lambda t: gap(t, proof="by native_decide"), True, 1, "contains `native_decide`"),
    "a condition in front": (lambda t: gap(t, lambda s: "∀ base : BitVec 64, base = 0#64 → " + s), True, 1, "with nothing in front of it"),
    "two claims": (lambda t: gap(t, lambda s: f"({s}) ∧ (3 = 3)"), True, 1, "with nothing in front of it"),
    "a gap in what it says": (other_value("def gapped : type_of% value := sorry"), True, 1, "gapped, and `sorry` stands in it"),
    "a gap two definitions deep": (other_value("def deep : type_of% value := sorry\ndef gapped : type_of% value := deep"), True, 1, "deep, and `sorry` stands in it"),
    "a gap in the statement itself": (lambda t: gap(t, lambda s: re.sub(r"\bvalue\b", "(sorry : type_of% value)", s)), True, 1, "itself. With --form-only only the proof may be missing"),
    "only a small proof is missing": (other_value("theorem small : 0 < 3 := sorry\ndef pick (_ : Fin 3) : type_of% value := value\nabbrev gapped : type_of% value := pick ⟨0, small⟩"), True, check.FORM_ONLY, "The form of this statement fits"),
    "a header that isn't sound": (lambda t: gap(t, lambda s: re.sub(r"\) \d+ (none|\(some)", r") 8 \1", s, count=1)), True, 1, "can exist: `Header.sound` of the header with this `maxStack` is false"),          # No multiple of 16.
    "a definition, no theorem": (lambda t: gap(t).replace("theorem result :", "def result :", 1), True, 1, "it is not a theorem"),
}


def sums(folder):
    return {str(f.relative_to(folder)): hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted(folder.rglob("*")) if f.is_file()}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--function", required=True)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--only", action="append", default=[], choices=[*TRIALS])
    parser.add_argument("options", nargs="+")
    opts = parser.parse_args()
    bad, statements = 0, set()
    for name, (change, flag, code, words) in TRIALS.items():
        if opts.only and name not in opts.only:
            continue
        with tempfile.TemporaryDirectory() as place:
            folder, left = pathlib.Path(place) / "dir", pathlib.Path(place) / "left"
            shutil.copytree(opts.dir, folder, ignore=lambda _, names: [n for n in names if ".olean" in n or n.endswith(".ilean")])
            left.mkdir()
            example = folder / "OpenDoor" / opts.function / "Example.lean"
            example.write_text(change(example.read_text(encoding="utf-8")), encoding="utf-8")
            before = sums(folder)
            run = subprocess.run([sys.executable, "-B", "-m", "tools.open_door.check", "--joint", *["--form-only"] * flag, "--function", opts.function, "--dir", str(folder), *opts.options],
                                 capture_output=True, text=True, env=dict(os.environ, TMPDIR=str(left)))
            said, lines = run.stdout + run.stderr, run.stdout.strip().splitlines() or [""]
            wrong = [f"exit {run.returncode}, not {code}"] * (run.returncode != code) + [f"doesn't say: {words}"] * (words not in said)
            if flag and lines[0] != check.NOTHING_PROVED:
                wrong.append("the first line")
            if lines[-1] != (check.NOTHING_PROVED if code == check.FORM_ONLY else "VERDICT: refused"):
                wrong.append("the last line")
            if re.search(r"^(?:CHECKED|VERDICT: (?:checked|conditional))", said, re.M):
                wrong.append("a verdict")
            if sums(folder) != before or any(left.iterdir()):
                wrong.append("files left behind")
            if code == check.FORM_ONLY and "gapped" not in example.read_text(encoding="utf-8"):
                statements.add(said[said.find("THE STATEMENT"):said.find("WHAT IT USES")])
                if len(statements) > 1:
                    wrong.append("another statement than with the finished proof")
        bad += bool(wrong)
        print(f"{'BAD ' if wrong else 'ok  '} {name}" + (f": {', '.join(wrong)}\n{said[-1500:]}" if wrong else ""), flush=True)
    print(last_line(opts.only, TRIALS, bad))
    return bool(bad)


if __name__ == "__main__":
    sys.exit(main())
