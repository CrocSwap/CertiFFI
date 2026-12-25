# SPDX-License-Identifier: Apache-2.0
"""Check a proof by hand: compare the listing with the program file, compile every file, print statement and axioms.

    python3 -B -m tools.open_door.check --elf F --function NAME --dir DIR

DIR/OpenDoor/NAME.lean and DIR/OpenDoor/NAME/{Paths,Proof,Example}.lean must exist. The main theorem is
OpenDoor.NAME.correct, the example is OpenDoor.NAME.Example.runs. Exit status 0 means: the words of the listing are
those of the function in the program file, Lean accepts all files, and both theorems use standard axioms only.
It is not a pass of the tool. Nothing here judges whether the statement says what was asked for.
"""
import argparse
import hashlib
import pathlib
import re
import struct
import subprocess
import sys

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
ROOT = pathlib.Path(__file__).resolve().parents[2]


def function(data, name):
    """Address and 32-bit words of one function, read with the standard library only (ELF64, little-endian)."""
    if data[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<HH", data, 16) != (2, 183):
        raise SystemExit("not a little-endian ELF64 program for AArch64 with fixed addresses")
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
        raise SystemExit(f"the program file has {len(found)} functions named {name}")
    section, value, length = found.pop()
    head = heads[section]
    if head[1] != 1 or length % 4 or not head[3] <= value <= value + length <= head[3] + head[5]:
        raise SystemExit(f"{name} does not lie in one code section")
    offset = head[4] + value - head[3]
    return value, list(struct.unpack_from(f"<{length // 4}I", data, offset))


def lean_command(folder):
    """The lean of this checkout, with its built library and DIR on the search path."""
    done = subprocess.run(["lake", "env", "printenv", "LEAN", "LEAN_PATH"], cwd=ROOT, text=True, capture_output=True)
    if done.returncode != 0 or len(done.stdout.split()) != 2:
        raise SystemExit("lake env failed in this checkout:\n" + done.stderr)
    lean, path = done.stdout.split()
    return ["env", f"LEAN_PATH={path}:{folder}", lean]


def run(command, folder, file, *more):
    done = subprocess.run([*command, str(file), *more], cwd=folder, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.returncode, done.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--elf", required=True, type=pathlib.Path)
    parser.add_argument("--function", required=True)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--lean", help="a command that runs lean with DIR on its search path, in place of lake")
    opts = parser.parse_args()
    folder, name = opts.dir.resolve(), opts.function
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name):
        raise SystemExit("--function: letters, digits and _ only")
    command = opts.lean.split() if opts.lean else lean_command(folder)
    data = opts.elf.read_bytes()
    address, words = function(data, name)
    base = folder / "OpenDoor"
    # Lean itself compares the compiled listing with the words read here, so a changed text of the file can't mislead.
    link = base / name / "Link.lean"
    link.write_text(f"""import OpenDoor.{name}.Proof
import OpenDoor.{name}.Example
theorem OpenDoor.{name}.Link.words :
    (OpenDoor.{name}.code.pc.toNat, (List.range OpenDoor.{name}.code.text.count).map OpenDoor.{name}.code.text.words) =
    ({address:#x}, [{', '.join(f'{w:#010x}' for w in words)}]) := by decide +kernel
#check @OpenDoor.{name}.correct
#check @OpenDoor.{name}.Example.runs
#print axioms OpenDoor.{name}.correct
#print axioms OpenDoor.{name}.Example.runs
#print axioms OpenDoor.{name}.Link.words
""", encoding="utf-8")
    for file in (base / f"{name}.lean", *(base / name / f"{part}.lean" for part in ("Paths", "Proof", "Example"))):
        if not file.is_file():
            raise SystemExit(f"missing: {file}")
        status, text = run(command, folder, file, "-o", str(file.with_suffix(".olean")))
        bad = status != 0 or "sorry" in text
        print(f"{'FAILED' if bad else 'ok    '} {file.relative_to(folder)}", flush=True)
        if bad:
            print(text)
            raise SystemExit("NOT CHECKED: Lean does not accept this file")
    status, text = run(command, folder, link)
    print(text)
    if status != 0:
        raise SystemExit("NOT CHECKED: the listing in Lean does not hold the words of the program file, or a theorem is missing")
    lists = re.findall(r"^'OpenDoor[^\n]*' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", text, re.M)
    used = {a.strip() for _, group in lists for a in group.split(",") if a.strip()}
    if len(lists) != 3 or used - STANDARD:
        raise SystemExit(f"NOT CHECKED: axioms beyond the standard ones: {sorted(used - STANDARD)}")
    print(f"CHECKED {name}: {len(words)} words at {address:#x}, program file sha256 {hashlib.sha256(data).hexdigest()}\n"
          "This is a Lean theorem, not a pass of the tool. The program file was read outside Lean.\n"
          "Nothing here judges whether the statement above says what was asked for.")


if __name__ == "__main__":
    sys.exit(main())
