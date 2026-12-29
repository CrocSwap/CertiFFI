# SPDX-License-Identifier: Apache-2.0
"""Prints the table of the page "One proved step for each instruction". Run from the root of the repository:

    python3 -B docs/by-hand/steps/table.py

Kinds and step theorems come from the tool's own list, tools/walk_gen/safety/step_table.py. How often a kind occurs comes from
counts.txt (count.py). The lemmas in PLAIN are chosen by hand. The script stops if a name is not in the library."""
import pathlib, re, sys
root = pathlib.Path(__file__).resolve().parents[3]
sys.path[:0] = [str(root), str(root / "tools")]
from walk_gen.safety.step_table import TABLE

FILES = {"Scalar": ["LoopScalar"], "Transfer": ["TransferOps"], "CompareValue": ["CompareValue"], "FlagValue": ["FlagValue"]}
# A star: used in Plain.lean or Kinds.lean beside this file. The others are named by reading only.
PLAIN = {
    "ldrU": "*Transfer.loadX, loadW", "orr": "*Transfer.copyX (mov), Scalar.orX, zeroOrr", "movz": "*as in Kinds.lean; Transfer.zeroX (0 only)",
    "addImm": "*Transfer.addImm, addSP", "addShift": "*Scalar.addLslX", "subShift": "Scalar.subRegX, subLslX",
    "strU": "*none needed (rfl)", "subsShift": "*FlagValue.arithmetic, then CompareValue.sub_lo, sub_eq, ...",
    "subsImm": "FlagValue.arithmetic, then CompareValue.sub_lo, sub_eq, ...",
    "csel": "*FlagValue.select_eq with CompareValue.cselX, cselW", "csinc": "FlagValue.select_eq with CompareValue.csincX, csincW, cset",
    "csinv": "FlagValue.select_eq with CompareValue.csinvX, csinvW, csetm", "csneg": "FlagValue.select_eq with CompareValue.csnegX, csnegW",
    "andShift": "Scalar.andX", "eorShift": "Scalar.xorX", "bic": "Scalar.bicX", "madd": "Scalar.maddX, mulX",
    "cbz": "CompareValue.cbzX, cbzW", "cbnz": "CompareValue.cbnzX, cbnzW",
    "ccmpImm": "CompareValue.compare_eq, both, either", "ccmpReg": "CompareValue.compare_eq, both, either",
}
# Lemmas that CertiFFI takes from IsaWitness. The script asks that CertiFFI or the tool uses them under this full name.
TAKEN = {"Transfer": ("IsaWitness.Release.Export.Entry.CallSafety.Transfer.", ["loadW"])}
# System registers: the step theorems are for these only.
ONLY = {"mrs": "DIT only", "msr": "DIT only", "msrImm": "DIT and SSBS only"}


def lemmas(space):
    texts = [(root / f"CertiFFI/Card/Entry/CallSafety/{f}.lean").read_text() for f in FILES[space]]
    prefix, names = TAKEN.get(space, ("", []))
    users = [root / "tools/walk_gen/safety/loop_memory.py"]
    taken = {name for name in names if any(prefix + name in path.read_text() for path in users)}
    return taken | set(re.findall(r"^(?:theorem|def) ([A-Za-z0-9_]+)", "\n".join(texts), re.M))


def main():
    known = set()
    for path in (root / "CertiFFI/Card").rglob("*.lean"):
        if path.name.startswith(("Step", "Simd")):      # vector instructions, some with the name of an ordinary one: REV16, CLZ
            continue
        known |= set(re.findall(r"(?:theorem|lemma|def|abbrev) (step[A-Z][A-Za-z0-9]*)", path.read_text()))
    have = {space: lemmas(space) for space in FILES}
    for kind, text in PLAIN.items():
        if kind not in TABLE:
            sys.exit(f"ERROR: {kind} is not in the tool's list")
        space = None
        for part in re.split(r"[;,]| with ", text.replace("*", "").replace(" then ", " ")):
            part = re.sub(r"\(.*?\)", "", part).strip()
            if not part or part == "..." or part.startswith(("none", "as in")):
                continue
            if "." in part:
                space, part = part.split(".")
            if part not in have[space]:
                sys.exit(f"ERROR: {kind}: {space}.{part} is not in the library")
    share = {}
    for line in (pathlib.Path(__file__).parent / "counts.txt").read_text().splitlines():
        if line.count("\t") == 2:
            kind, _, percent = line.split("\t")
            share[kind] = percent
    rows = []
    for kind, entry in TABLE.items():
        names = [rule if rule in known else rule + "Timed" for rule in entry.rules]
        if lost := [name for name in names if name not in known]:
            sys.exit(f"ERROR: {kind}: {lost} is not in the library")
        rows.append((-float(share.get(kind, 0)), kind, share.get(kind, "0"), ", ".join(names), PLAIN.get(kind, "").replace("*", "**tried** ")))
    print("| kind | % | step theorem | plain words |\n|---|---|---|---|")
    for _, kind, percent, names, plain in sorted(rows):
        print(f"| {kind}{f' ({ONLY[kind]})' if kind in ONLY else ''} | {percent} | {names} | {plain} |")


main()
