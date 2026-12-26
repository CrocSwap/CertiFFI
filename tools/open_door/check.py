# SPDX-License-Identifier: Apache-2.0
"""Check a proof by hand: compile every file, then let a program of the tool judge the compiled result.

    python3 -B -m tools.open_door.check --elf F --function NAME --dir DIR

DIR/OpenDoor/NAME.lean and DIR/OpenDoor/NAME/{Paths,Proof,Example}.lean must exist. The main theorem is
OpenDoor.NAME.result, the example is OpenDoor.NAME.Example.runs. Exit status 0 means that judge.lean has found:

* a new kernel accepts every declaration of the four files, on top of the library;
* OpenDoor.NAME.code holds the address and the instructions of the function in the program file, decoded as the library
  decodes them, and the alignments that listing.py finds;
* the statement of `result` names this code, `result` is among the theorems below `runs`, and the type of `runs` is not of
  the form "if ..., then ...". Whether the statement says something useful about the code is for a reader to see;
* both rest on the three standard axioms only.

It is not a pass of the tool. Nothing here judges whether the statement says what was asked for.
Lean runs commands in a file while it compiles it. So this script runs the code of the four files on your computer. It
refuses the usual words for that, but don't use it on files from somebody whom you don't trust.
"""
import argparse
import hashlib
import json
import pathlib
import re
import struct
import subprocess
import sys

PARTS = ("Paths", "Proof", "Example")
# Words that run code while Lean reads the file, change what Lean reads, or go around the kernel. No proof needs them.
REFUSED = re.compile(r"#eval|(?<![\w.])(?:run_cmd|run_elab|run_meta|run_tac|by_elab|elab|elab_rules|macro|macro_rules|syntax|"
                     r"declare_syntax_cat|initialize|builtin_initialize|unsafe|implemented_by|extern|csimp|native_decide|"
                     r"bv_decide|axiom|sorry|admit)(?![\w.])|skipKernelTC|ofReduceBool")
ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.open_door import listing  # noqa: E402


def function(data, name):
    """Address and 32-bit words of one function, read with the standard library only (ELF64, little-endian)."""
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
    if len(found) != 1:
        raise SystemExit(f"ERROR: the program file has {len(found) or 'no'} function{'s' if len(found) > 1 else ''} named {name}")
    section, value, length = found.pop()
    head = heads[section]
    if head[1] != 1 or not head[2] & 4 or length % 4 or not head[3] <= value <= value + length <= head[3] + head[5]:
        raise SystemExit(f"ERROR: {name} does not lie in one code section")
    offset = head[4] + value - head[3]
    return value, list(struct.unpack_from(f"<{length // 4}I", data, offset))


def lean_command(folder):
    """The lean of this checkout, with its built library and DIR on the search path."""
    done = subprocess.run(["lake", "env", "printenv", "LEAN", "LEAN_PATH"], cwd=ROOT, text=True, capture_output=True)
    if done.returncode != 0 or len(done.stdout.split()) != 2:
        raise SystemExit("ERROR: lake env failed in this checkout:\n" + done.stderr)
    lean, path = done.stdout.split()
    return ["env", f"LEAN_PATH={path}:{folder}", lean]


def run(command, folder, file, *more):
    done = subprocess.run([*command, str(file), *more], cwd=folder, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.returncode, done.stdout


def sources(folder, name):
    """The four files, in the order in which Lean compiles them."""
    base = folder / "OpenDoor"
    files = [base / f"{name}.lean", *(base / name / f"{part}.lean" for part in PARTS)]
    for file in files:
        if not file.is_file():
            raise SystemExit(f"ERROR: missing: {file}")
        if file.name != f"{name}.lean" and file.stem != "Paths" and (word := REFUSED.search(file.read_text(encoding="utf-8"))):
            raise SystemExit(f"NOT CHECKED: {file.relative_to(folder)} contains `{word[0]}`. This check refuses the word, also in a comment")
    return files


def strangers(folder):
    """Compiled modules that could stand in for one of Lean or of the library."""
    return [p for p in folder.rglob("*.olean*") if p.relative_to(folder).parts[0] != "OpenDoor"]


def written(elf, name):
    """What listing.py writes for this function, and the alignment of each access in it."""
    _, text = listing.describe(elf, name)
    if text is None:
        raise SystemExit("ERROR: the library has no name for an instruction of this function, so there is no listing")
    count, = map(int, re.findall(r"^  count := (\d+)$", text, re.M))
    line, = re.findall(r"^def width .*$", text, re.M)
    known = {int(i): int(w) for i, w in re.findall(r"if i = (\d+) then (\d+) else", line)}
    return text, [known.get(i, 1) for i in range(count)]


def data_line(elf, name):
    """A line for every function that computes the address of data in the program file, or None. It depends on the
    instructions only, so a proof cannot make it disappear."""
    report, _ = listing.describe(elf, name)
    found = [str(row["index"]) for row in report["instructions"] if row["op"] in ("adr", "adrp")]
    if not found:
        return None
    where = f"instruction {found[0]}" if len(found) == 1 else f"instructions {', '.join(found[:-1])} and {found[-1]}"
    return f"The code takes addresses in the program file ({where}). No data bytes were compared."


def judge(command, folder, name, address, words, widths):
    if found := strangers(folder):
        raise SystemExit(f"NOT CHECKED: {found[0]} is a compiled file outside OpenDoor/. Remove it")
    status, text = run([*command, "--run"], folder, ROOT / "tools/open_door/judge.lean", name, str(folder), str(address),
                       ",".join(map(str, words)), ",".join(map(str, widths)))
    try:
        result = json.loads(text.strip().splitlines()[-1])
    except (IndexError, ValueError):
        raise SystemExit("NOT CHECKED: the judging program broke off:\n" + text[-3000:])
    if status != 0 or "failed" in result:
        raise SystemExit(f"NOT CHECKED: {result.get('failed', text[-3000:])}")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--elf", required=True, type=pathlib.Path)
    parser.add_argument("--function", required=True)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--lean", help="a command that runs lean with DIR on its search path, in place of lake")
    opts = parser.parse_args()
    folder, name = opts.dir.resolve(), opts.function
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name):
        raise SystemExit("ERROR: --function: letters, digits and _ only")
    data = opts.elf.read_bytes()
    address, words = function(data, name)
    files = sources(folder, name)
    text, widths = written(opts.elf, name)
    if files[0].read_text(encoding="utf-8") != text:
        raise SystemExit(f"NOT CHECKED: {files[0].relative_to(folder)} is not what `listing` writes for this program file. Run `listing` again")
    command = opts.lean.split() if opts.lean else lean_command(folder)
    for file in files:
        # Nothing that an earlier run left behind may count.
        for old in file.parent.glob(file.stem + ".olean*"):
            old.unlink()
    for file in files:
        status, text = run(command, folder, file, "-o", str(file.with_suffix(".olean")))
        print(f"{'FAILED' if status else 'ok    '} {file.relative_to(folder)}", flush=True)
        if status:
            print(text)
            raise SystemExit("NOT CHECKED: Lean does not accept this file")
    result = judge(command, folder, name, address, words, widths)
    print(f"\nTHE STATEMENT, OpenDoor.{name}.result:\n{result['statement']}\n\nWHAT IT USES FROM THE FILES:")
    print("\n".join(result["definitions"]) or "none")
    print(f"\nTHE EXAMPLE, OpenDoor.{name}.Example.runs:\n{result['example']}\n\nAXIOMS: {', '.join(result['axioms']) or 'none'}")
    claim = (f"The statement applies {result['claim']} of the library. It holds only under the conditions of that claim. "
             "Read \"What a pass means and assumes\" in docs/MATRIX.md." if result["claim"] else
             "The statement is not one of the library's claims about this code. Nobody has checked what it leaves out.")
    print(f"\nCHECKED, NOT A PASS: a new kernel accepts the proof of the statement above. Nobody has compared the statement "
          f"with the request.\n{claim}\nThe statement names OpenDoor.{name}.code. The kernel has compared this code with the "
          f"{len(words)} instructions at {address:#x} that this script read from the program file, sha256 {hashlib.sha256(data).hexdigest()}.")
    if line := data_line(opts.elf, name):
        print(line)


if __name__ == "__main__":
    sys.exit(main())
