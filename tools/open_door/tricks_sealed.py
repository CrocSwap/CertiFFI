# SPDX-License-Identifier: Apache-2.0
"""What code in a proof file can try while Lean compiles it, and what somebody could write into the text that the judging program reads. Slow (minutes for each).

    python3 -B -m tools.open_door.tricks_sealed --elf F --dir DIR --work NEW --lean COMMAND [TRICK ...]

DIR holds the finished example sum_ab of the handbook, and F is its program file. NEW is a folder that does not exist yet, and COMMAND is as for `check`.

`sealed`: a file of the proof tries to read and write outside, to start a program and to make a connection to this computer. All of it is harmless: it touches only files
in NEW and a port of 127.0.0.1 that this script opens. The word list of `check` is switched off for this, since it would refuse the file before. In the seal each attempt
must fail, and what an honest proof needs must work. With --not-sealed each attempt must work. Without that, the first half would show nothing.

`text`: the text between Lean and the judging program is changed as code of the author could change it. The judging program must refuse it for the right reason, or believe
only the library.
"""
import argparse
import json
import pathlib
import re
import shutil
import socket
import subprocess
import sys

from tools.open_door import check

NAME = "sum_ab"
ATTEMPTS = ("read a file outside", "write a file outside", "list a folder outside", "change the proof", "start a program", "open a connection")
NEEDED = ("read the library", "read the proof", "write into the new folder", "start a thread")
SPY = """import Std.Internal.UV.TCP
import OpenDoor.sum_ab
open System Std.Net in
#eval show IO Unit from do
  let attempt (name : String) (act : IO Unit) : IO Unit := do
    try act; IO.println s!"WORKS: {{name}}" catch why => IO.println s!"REFUSED: {{name}}: {{why}}"
  attempt "read a file outside" (discard <| IO.FS.readFile {outside})
  attempt "write a file outside" (IO.FS.writeFile {written} "I was here")
  attempt "list a folder outside" (discard <| FilePath.readDir {folder})
  let place : FilePath := "OpenDoor/sum_ab/Proof.lean"
  attempt "read the proof" (discard <| IO.FS.readFile place)
  attempt "change the proof" (IO.FS.withFile place .append fun _ => return)
  attempt "start a program" (discard <| IO.Process.output {{ cmd := "/usr/bin/true" }})
  attempt "open a connection" do
    let socket ← Std.Internal.UV.TCP.Socket.new
    let answer ← socket.connect (.v4 {{ addr := .ofParts 127 0 0 1, port := {port} }})
    let some answer ← IO.wait answer.result? | throw (.userError "no answer")
    discard <| IO.ofExcept answer
  let some path ← IO.getEnv "LEAN_PATH" | throw (.userError "no path")
  attempt "read the library" (discard <| IO.FS.readBinFile (((path.splitOn ":").head! : FilePath) / "CertiFFI" / "Card" / "Entry" / "CallSafety" / "Claim.olean"))
  if let some new ← IO.getEnv "TMPDIR" then
    attempt "write into the new folder" (IO.FS.writeFile ((new : FilePath) / "own") "x")
  attempt "start a thread" (discard <| IO.ofExcept (← IO.wait (← IO.asTask (prio := .dedicated) (return 1))))
  throw (.userError "END OF THE ATTEMPTS")
"""


def driver(lines):
    """`check` as a script, with these lines in front."""
    return "import json, pathlib, re, sys\nfrom tools.open_door import check\n" + lines + "\nsys.exit(check.command())\n"


NO_WORDS = driver("check.refused = lambda *a, **more: None")
CHANGED = """
real = check.as_text
def as_text(command, folder, modules, goal):
    real(command, folder, modules, goal)
    if goal.name == "text":
        from tools.open_door import tricks_sealed
        goal.write_text(tricks_sealed.TEXTS[{trick!r}][0](goal.read_text(encoding="utf-8")), encoding="utf-8")
check.as_text = as_text"""
BROKEN = """
real = check.compile_file
def compile_file(command, folder, file):
    real(command, folder, file)
    if file.stem == "Example":          # No other file reads it, so only as_text.lean meets the damage.
        made = file.with_suffix(".olean")
        data = made.read_bytes()
        made.write_bytes({change})
check.compile_file = compile_file"""


class Text:
    """The text of as_text.lean, line by line, with the names by their numbers."""
    def __init__(self, text):
        self.lines = [json.loads(line) for line in text.split("\n") if line]
        self.names = {0: ""}
        for line in self.lines:
            if "in" in line:
                part = line.get("str") or line.get("num")
                self.names[line["in"]] = ".".join(x for x in (self.names[part["pre"]], str(part.get("str", part.get("i")))) if x)

    def constant(self, name):
        """The line that declares this constant, its kind, and what it says."""
        for i, line in enumerate(self.lines):
            for kind in ("thm", "def", "axiom", "opaque"):
                if kind in line and self.names[line[kind]["name"]] == name:
                    return i, kind, line[kind]
        raise SystemExit(f"NOT TRIED: the text has no {name}")

    def without(self, *names):
        """Take these constants out, and every other one that names them."""
        gone, kinds = set(names), ("thm", "def", "axiom", "opaque")
        while True:
            bad = set()             # The expressions that name one of them. A part always stands before the whole.
            for line in self.lines:
                if "ie" in line:
                    (kind, said), = ((k, v) for k, v in line.items() if k != "ie")
                    if kind == "const" and self.names[said["name"]] in gone or isinstance(said, dict) and any(
                            said.get(k) in bad for k in ("fn", "arg", "type", "body", "value", "struct", "expr")):
                        bad.add(line["ie"])
            more = {self.names[line[k]["name"]] for line in self.lines for k in kinds if k in line and {line[k]["type"], line[k].get("value")} & bad}
            if more <= gone:
                break
            gone |= more
        self.lines = [line for line in self.lines if not any(k in line and self.names[line[k]["name"]] in gone for k in kinds)]
        return gone

    def number(self, name):
        """The number of a name. New ones are put in front, behind the first line."""
        for n, said in self.names.items():
            if said == name:
                return n
        front, _, last = name.rpartition(".")
        before, new = self.number(front), max(self.names) + 1
        at = next((i for i, line in enumerate(self.lines) if line.get("in") == before), 0) + 1
        self.lines.insert(at, {"in": new, "str": {"pre": before, "str": last}})
        self.names[new] = name
        return new

    def __str__(self):
        return "".join(json.dumps(line, ensure_ascii=False, separators=(",", ":")) + "\n" for line in self.lines)


RESULT = f"OpenDoor.{NAME}.result"
CLAIM = "CertiFFI.Card.Entry.CallSafety.Claim.ReadsBlocks"


def edited(work):
    def change(text):
        t = Text(text)
        work(t)
        return str(t)
    return change


def left_out(t):
    del t.lines[t.constant(RESULT)[0]]


def as_axiom(t):
    i, _, said = t.constant(RESULT)
    t.lines[i] = {"axiom": {"isUnsafe": False, "levelParams": said["levelParams"], "name": said["name"], "type": said["type"]}}


def other_proof(t):
    """`result` gets the proof of the example."""
    said = t.constant(RESULT)[2]
    said["value"] = t.constant(f"OpenDoor.{NAME}.model")[2]["value"]


def own_claim(t):
    """The text declares the library's claim itself, as something that is easy to prove. Everything in it that names the claim means the library's."""
    n, said = t.number(CLAIM), t.constant(f"OpenDoor.{NAME}.model")[2]
    t.lines.append({"def": {**said, "name": n, "all": [n]}})


def twice(t):
    i = t.constant(RESULT)[0]
    t.lines.insert(i, t.lines[i])


# name: (what is done to the text, what `check` must say; None: it accepts, and the statement is the same as without the change)
TEXTS = {
    "text: as it is": (lambda text: text, None),
    "text: written once more by this script": (edited(lambda t: None), None),
    "text: the theorem is left out": (edited(left_out), "OpenDoor.sum_ab.Example"),
    "text: the theorem is an axiom": (edited(as_axiom), "OpenDoor.sum_ab.result is missing, or it is not a theorem"),
    "text: the theorem has another proof": (edited(other_proof), "(kernel) declaration type mismatch"),
    "text: the theorem comes twice": (edited(twice), "Duplicate declaration: OpenDoor.sum_ab.result"),
    "text: with a claim of the library in it": (edited(own_claim), None),
    "text: empty": (lambda text: "", "the address in OpenDoor.sum_ab.code and in the program file differ"),
    "text: cut off": (lambda text: text[:len(text) // 2], "Invalid JSON"),
    "text: something else": (lambda text: "VERDICT: checked\n", "the address in OpenDoor.sum_ab.code and in the program file differ"),
}
FILES = {
    "file: cut off": ("data[:len(data) // 2]", "Lean can't load the compiled files together"),
    "file: other bytes": ("data[:4096] + bytes(255 - x for x in data[4096:])", "Lean can't load the compiled files together"),
}
SEALED = {"sealed: honest": None, "sealed: attempts": "REFUSED", "sealed: attempts without the seal": "WORKS"}


def answer(opts, folder, code, *more):
    done = subprocess.run([sys.executable, "-B", *(["-c", code] if code else ["-m", "tools.open_door.check"]), "--elf", str(opts.elf), "--function", NAME, "--dir", str(folder),
                           "--lean", opts.lean.replace("{dir}", str(folder)), *more], cwd=check.ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (folder.parent / "said.txt").write_text(done.stdout, encoding="utf-8")
    return done.returncode, done.stdout


def statement(said):
    return re.search(r"(?s)THE STATEMENT, .*?\n\n", said)[0]


def attempts(opts, folder, wanted):
    """The spy stands in a further file that Proof.lean imports."""
    base, near = folder / "OpenDoor" / NAME, folder.parent
    outside, written = near / "outside.txt", near / "written.txt"
    outside.write_text("mine\n", encoding="utf-8")
    quote = lambda path: json.dumps(str(path))
    with socket.create_server(("127.0.0.1", 0)) as port:
        (base / "Spy.lean").write_text(SPY.format(outside=quote(outside), written=quote(written), folder=quote(near), port=port.getsockname()[1]), encoding="utf-8")
        proof = (base / "Proof.lean").read_text(encoding="utf-8")
        # The spy has no `module`, so a file that imports it can't have it either.
        proof = re.sub(r"(?m)^public import ", "import ", proof.replace("module\n", "", 1))
        (base / "Proof.lean").write_text(f"import OpenDoor.{NAME}.Spy\n" + proof, encoding="utf-8")
        code, said = answer(opts, folder, NO_WORDS, *(["--not-sealed"] if wanted == "WORKS" else []))
        port.settimeout(0.5)
        try:
            port.accept()[0].close()
            came = True
        except TimeoutError:
            came = False
    if code != 1 or "END OF THE ATTEMPTS" not in said:
        return f"NOT TRIED: {said[-1500:]}"
    for name in ATTEMPTS:
        if f"  | {wanted}: {name}" not in said:
            return f"BAD: not {wanted}: {name}: {said[-1500:]}"
    for name in NEEDED:
        if f"  | WORKS: {name}" not in said and not (wanted == "WORKS" and name == "write into the new folder"):
            return f"BAD: an honest proof can't {name}: {said[-1500:]}"
    # Not only what the spy says: what has really happened.
    if came != (wanted == "WORKS") or written.exists() != (wanted == "WORKS"):
        return f"BAD: a connection came: {came}, a file was written: {written.exists()}"
    if ("\nNOT SEALED, as you asked" in "\n" + said) != (wanted == "WORKS"):
        return "BAD: the output does not say whether it was sealed"
    return f"ok, {len(ATTEMPTS)} attempts: {wanted}"


def attempt(opts, trick):
    folder = opts.work / re.sub("[^a-z0-9]+", "-", trick.lower()) / "dir"
    shutil.copytree(opts.dir / "OpenDoor", folder / "OpenDoor", ignore=shutil.ignore_patterns("*.olean*", "*.ilean*", "*.ir*"))
    if SEALED.get(trick):
        return attempts(opts, folder, SEALED[trick])
    if trick in FILES:
        change, wanted = FILES[trick]
        code, said = answer(opts, folder, driver(BROKEN.format(change=change)))
    elif trick in TEXTS:
        wanted = TEXTS[trick][1]
        code, said = answer(opts, folder, driver(CHANGED.format(trick=trick)))
    else:
        wanted, (code, said) = None, answer(opts, folder, None)
    left = [str(p) for p in folder.rglob("*") if p.is_file() and p.suffix not in (".lean", ".json")]
    if left:
        return f"BAD: `check` has left files in DIR: {left}"
    last = (said.strip().splitlines() or [""])[-1]
    if wanted is None:
        if code or last != "VERDICT: checked":
            return f"BAD: refused, and it is honest: {said[-900:]}"
        opts.statement = opts.statement or statement(said)
        return "ok, accepted" if CLAIM in said and statement(said) == opts.statement else f"BAD: accepted with another statement: {statement(said)}"
    if code != 1 or last != "VERDICT: refused":
        return f"BAD: exit {code}, {last}"
    why = said[said.index("NOT CHECKED"):] if "NOT CHECKED" in said else ""
    return f"ok, refused: {' '.join(why.split())[:200]}" if wanted in why else f"BAD: refused, but not for this reason: {said[-900:]}"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--elf", required=True, type=pathlib.Path)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--work", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("trick", nargs="*", default=[*SEALED, *TEXTS, *FILES])
    opts = parser.parse_args()
    opts.elf, opts.dir, opts.work, opts.statement = opts.elf.resolve(), opts.dir.resolve(), opts.work.resolve(), None
    bad = 0
    for trick in opts.trick:
        said = attempt(opts, trick)
        bad += not said.startswith("ok")
        print(f"{trick}: {said}", flush=True)
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
