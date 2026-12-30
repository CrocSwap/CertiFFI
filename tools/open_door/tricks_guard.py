# SPDX-License-Identifier: Apache-2.0
"""A function with a stack guard in a file that Linux may load at any address, with its proof: `check` must take it, and refuse each of these wrong
statements for its own reason. Slow (Lean), so not part of the unit tests.

    python3 -B -m tools.open_door.tricks_guard --elf FILE --function NAME --dir DIR --work NEW --lean COMMAND [TRICK ...]

DIR holds the function and the functions that it calls, compiled by `check`. NAME's Proof.lean must have `def Certificate_ : Prop := CertifiedGuarded ...`, with
`(fun _ _ _ => True)` for `allowed` and an empty line behind it, and `def Works_`, the same claim without the certificate. `{dir}` in COMMAND stands for the folder
of each trial. Nobody can prove these statements, so each stands there with a hole in place of the proof. The judge reads the form first. That the hole
alone ends the check, too, is a trial of its own.
"""
import argparse
import pathlib
import re
import shutil
import sys

from . import check, listing, paths, stack_guard, tricks_common

FORM = re.compile(r"def Certificate_ : Prop := CertifiedGuarded (true|false) (\w+) \[([^\]]*)\] code \(fun base => \[([^\]]*)\]\)((?:.|\n)*?)\n\n")
ALLOWED = "(fun _ _ _ => True)"
WORDS, PLACE = (0x8B010000, 0xD65F03C0), 0x60401230      # add x0, x0, x1; ret. In a program with fixed addresses
FIXED = ("Claim.Memory.WorksGuarded false 0x60410008 0 [] code [] [] [] [] [] false 18 .void [] (fun _ _ _ => True) (fun _ _ _ => 0) none "
         "(fun _ _ _ => ((), (), ()))")
PLAIN = "Claim.Memory.Works (code base) [{codes}] [] [] [] [] false 18 .void [] (fun _ _ _ => True) (fun _ _ _ => 0) none (fun _ _ _ => ((), (), ()))"


def tricks(signs, slot, data, codes, rest):
    """{name: (the statement, a pattern for the answer)}"""
    def stated(signs=signs, slot=slot, data=data, codes=codes, rest=rest):
        return f"CertifiedGuarded {signs} {slot} [{data}] code (fun base => [{', '.join(codes)}]){rest}"

    other = {"true": "false", "false": "true"}[signs]
    out = {
        "the right statement with a hole in its proof": (stated(), r"axioms beyond the standard ones"),
        "another slot": (stated(slot=f"({slot} + 8)"), r"the slot in .* is not the place that the program file names for the address of the stack guard"),
        f"signs is {other}": (stated(signs=other), rf"`signs` is `{other}`, but "),
        "the claim without the certificate": ("Works_", r"must be \S*CertifiedGuarded, with nothing in front of it"),
        "a claim that is silent about the guard": (f"Claim.Anywhere fun base => {PLAIN.format(codes=', '.join(codes))}", r"must be \S*CertifiedGuarded, with nothing in front of it"),
        "a premise in front": ("True → Certificate_", r"must be \S*CertifiedGuarded, with nothing in front of it"),
        "a table that is not in the file": (stated(data=", ".join(x for x in (data, "⟨0x10, [1#8]⟩") if x)), r"names \d+ constants, and \d+ are given with --constant"),
        "the function itself in the list": (stated(codes=[*codes, "code base"]), r"and not \S+\.code itself"),
        "a condition about a code": (stated(rest=rest.replace(ALLOWED, "(fun _ _ _ => (code 0).pc = 0)", 1)), r"`allowed` speaks of a code"),
        "a condition about the guard": (stated(rest=rest.replace(ALLOWED, "(fun _ _ _ => ∀ s : IsaWitness.Std.State, FileData s 0 [])", 1)), r"`allowed` uses \S*FileData beside its slot"),
    }
    for i, code in enumerate(codes):
        out[f"{code} left out"] = stated(codes=codes[:i] + codes[i + 1:]), r"the list of called codes in .* leaves out "
        out[f"{code} twice"] = stated(codes=[*codes, code]), r"names \S+ twice"
        out[f"{code} at another address"] = stated(codes=[*codes[:i], code.replace(" base", " (base + 0x1000)"), *codes[i + 1:]]), r"with the bound load address itself"
    return out


NO_GUARD, FIXED_FILE = "a claim about the guard, and the function reads none", "a program with fixed addresses"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("--elf", "--dir", "--work"):
        parser.add_argument(name, required=True, type=pathlib.Path)
    parser.add_argument("--function", required=True)
    parser.add_argument("--lean", required=True)
    parser.add_argument("trick", nargs="*")
    opts = parser.parse_args()
    name, folder, work, data = opts.function, opts.dir.resolve(), opts.work.resolve(), opts.elf.read_bytes()
    form = FORM.search((folder / "OpenDoor" / name / "Proof.lean").read_text(encoding="utf-8"))
    if not form or ALLOWED not in form[5]:
        raise SystemExit(f"{name} has no statement of the form that this script changes")
    codes = [c.strip() for c in form[4].split(",") if c.strip()]
    names, edges = [c.split(".")[1] for c in codes], {}
    order, *_ = paths.reached(opts.elf, name, names, [stack_guard.FAIL], edges=edges)
    address, words = check.function(data, name, (), order)
    callees = [(c, *check.function(data, c, (), order), check.written(opts.elf, c)[1], True) for c in order]
    slot, reading, reaches = check.guards(data, edges, {name: (address, words), **{c: (at, ws) for c, at, ws, *_ in reversed(callees)}})
    if slot is None:
        raise SystemExit(f"{name} reads no stack guard, and calls no function that does")
    cases = tricks(form[1], form[2], form[3], codes, form[5])
    every = ["as it is", *cases, NO_GUARD, FIXED_FILE]
    if unknown := set(opts.trick) - set(every):
        raise SystemExit(f"no such trick: {', '.join(sorted(unknown))}. There are: {'; '.join(every)}")
    bad = 0

    def judged(at, *given, **more):
        try:
            return "accepted: " + tricks_common.judge(opts.lean.replace("{dir}", str(at)).split(), at, *given, **more)["claim"]
        except SystemExit as stop:
            return str(stop)

    def compiled(at, file):
        for old in file.parent.glob(file.stem + ".olean*"):
            old.unlink()
        status, said = check.run(opts.lean.replace("{dir}", str(at)).split(), at, file, "-o", str(file.with_suffix(".olean")))
        return f"NOT TRIED: {file.name} does not compile: {said}" if status else ""

    def attempt(trick):
        guarded = {"slot": slot, "guard_reads": reading, "callee_reaches": reaches}
        if trick == "as it is":
            return judged(folder, name, address, words, check.written(opts.elf, name)[1], callees, moved=True, **guarded), r"^accepted: \S+\.CertifiedGuarded$"
        at = work / re.sub(r"\W+", "-", trick)
        if trick == FIXED_FILE:
            here = at / "OpenDoor"
            (here / "w").mkdir(parents=True)
            rows, _ = listing.rows_of("w", WORDS)
            head = "import OpenDoor.w\nimport CertiFFI.Card.Entry.CallSafety.GuardedAnywhere\nopen CertiFFI.Card.Entry.CallSafety\n"
            files = {"w": listing.lean("w", PLACE, WORDS, rows, "0" * 64), "w/Paths": "import OpenDoor.w\n",
                     "w/Proof": f"{head}namespace OpenDoor.w\ntheorem result : {FIXED} := sorry\nend OpenDoor.w\n",
                     "w/Example": "import OpenDoor.w.Proof\ntheorem OpenDoor.w.Example.runs : ∃ p : Prop, p := ⟨_, @OpenDoor.w.result⟩\n"}
            for part, text in files.items():
                (here / f"{part}.lean").write_text(text, encoding="utf-8")
                if said := compiled(at, here / f"{part}.lean"):
                    return said, "(?!)"
            return judged(at, "w", PLACE, WORDS, (1, 1)), r"uses \S+WorksGuarded\. That claim is only for .* For a program with fixed addresses the claim for the stack guard is"
        statement, wanted = (cases["the right statement with a hole in its proof"][0], r"must be written as|That claim is only for") if trick == NO_GUARD else cases[trick]
        shutil.copytree(folder / "OpenDoor", at / "OpenDoor")
        file = at / "OpenDoor" / name / "Example.lean"
        file.write_text(f"import OpenDoor.{name}.Proof\nopen CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory\n"
                        f"namespace OpenDoor.{name}\ntheorem result : {statement} := sorry\ntheorem Example.runs : ∃ p : Prop, p := ⟨_, @result⟩\nend OpenDoor.{name}\n", encoding="utf-8")
        said = compiled(at, file)
        if not said:
            # For NO_GUARD the judge gets the callees, but no word about a guard. The first refusal must be the form, of a callee or of the function itself.
            said = (judged(at, name, address, words, check.written(opts.elf, name)[1], callees, moved=True) if trick == NO_GUARD else
                    judged(at, name, address, words, check.written(opts.elf, name)[1], callees, moved=True, **guarded))
        shutil.rmtree(at / "OpenDoor")
        return said, wanted

    for trick in opts.trick or every:
        said, wanted = attempt(trick)
        said = " ".join(said.split())
        right = bool(re.search(wanted, said))
        bad += not right
        print(f"{'ok' if right else 'BAD'} {name}, {trick}: {said[:420]}", flush=True)
    print("END: " + ("all as expected" if not bad else f"{bad} BAD"))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
