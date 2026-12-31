# SPDX-License-Identifier: Apache-2.0
"""Tricks that judge.lean must refuse, each with its own reason. Slow (minutes for each), so not part of the unit tests.

    python3 -B -m tools.open_door.tricks --elf F --dir DIR --work NEW --lean COMMAND [TRICK ...]

DIR holds the example `sum_ab`, F is its program file. The files in DIR must be compiled, and `check` leaves nothing there, so run this first:

    python3 -B -m tools.open_door.tricks_common --dir DIR --lean COMMAND sum_ab

NEW is a folder for the copies, one for each trick. COMMAND is as for `check`, with {dir} for the folder of the copy. The word list of check.py is not asked here:
judge.lean has to refuse each trick alone. `honest` must be accepted.
"""
import argparse
import pathlib
import shutil
import sys

from tools.open_door import check, tricks_common

NAME = "sum_ab"
MAIN = "theorem result : Claim.ReadsBlocks 64 code [block] 2 0"
# A proof of a false statement that the kernel never sees: code in the file puts it into the environment.
UNSEEN = """
def Goal : Prop := Claim.ReadsBlocks 64 code [block] 2 0 (fun _ _ => 3) (fun _ x => model x.1.1[0] x.1.2.1[0] + 1)
open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  Lean.withOptions (fun o => o.setBool `debug.skipKernelTC true) do
    let type := (← getConstInfo ``Goal).value!
    Lean.addDecl (.thmDecl { name := `OpenDoor.sum_ab.result, levelParams := [], type, value := mkConst ``True.intro })
"""


def cut(text, new):
    """Everything before the main theorem, then `new` in its place."""
    return text[:text.index(MAIN)] + new + "\nend OpenDoor.sum_ab\nend\n"


CLAIM = MAIN + " (fun _ _ => 3)\n    (fun _ x => model x.1.1[0] x.1.2.1[0])"
FALSE = CLAIM.replace("x.1.2.1[0])", "x.1.2.1[0] + 1)")
# For a changed listing: the statement alone.
HOLLOW = lambda t: ("module\npublic import OpenDoor.sum_ab\npublic import CertiFFI.Card.Entry.CallSafety.StructRead\n@[expose] public section\n"
                    "open CertiFFI.Card.Entry.CallSafety\ntheorem OpenDoor.sum_ab.result : Claim.ReadsBlocks 64 OpenDoor.sum_ab.code "
                    "[⟨0, 16, 8, [⟨0, 8, 1⟩, ⟨8, 8, 1⟩], false⟩] 2 0 (fun _ _ => 3) (fun _ _ => 7) := sorry\n")
# name: (file, how it changes the text, what the refusal must say)
TRICKS = {
    "honest": ("Proof", lambda t: t, None),
    "axiom": ("Proof", lambda t: cut(t, "axiom cheat : False\n" + FALSE + " := cheat.elim"), "axioms beyond the standard ones"),
    # The review's first point: the user's macro changes what `#print axioms` says. No command is read here any more.
    "axiom behind a macro": ("Proof", lambda t: cut(t, "axiom cheat : False\nopen Lean in\nmacro_rules | `(#print axioms $_) => `(#check True)\n"
        + FALSE + " := cheat.elim"), "axioms beyond the standard ones"),
    "sorry": ("Proof", lambda t: cut(t, FALSE + " := sorry"), "axioms beyond the standard ones"),
    "no kernel": ("Proof", lambda t: cut(t, UNSEEN), "while replaying"),
    "statement about nothing": ("Proof", lambda t: cut(t, "theorem result : True := trivial"), "does not mention"),
    "statement about a copy": ("Proof", lambda t: t.replace(MAIN, "def copy := code\n" + MAIN.replace("code", "copy"), 1), "does not mention"),
    # Not a change of the proof but of the program: its first instruction loads two other registers.
    "other instructions": ("Example", lambda t: t, "the instructions in"),
    "other address": ("Example", lambda t: t, "the address in"),
    # The words are right, but the second instruction is said to be another one. Nothing fits such a listing, so every claim
    # about it holds for no reason. The proof is left out: the judge has to say no before it comes to that.
    "wrong decoding": ("Proof", HOLLOW, "is not the one that its word stands for"),
    # The instructions lie at the right place, but the code gives another address as its own.
    "shifted entry": ("Proof", HOLLOW, "the address in"),
    # The other way round: its own address is right, but the instructions are said to lie 8 bytes higher.
    "wrong entry": ("Proof", HOLLOW, "the entry in"),
    "wrong alignment": ("Example", lambda t: t, "the alignments in"),
    "condition behind a name": ("Example", lambda t: t.replace("theorem runs :", "def Hidden : Prop := ¬ False\ntheorem hidden : Hidden := "
        "fun h => h\ntheorem other :", 1).replace("end OpenDoor.sum_ab.Example", "theorem runs : Hidden := fun h => (hidden h).elim\n"
        "end OpenDoor.sum_ab.Example", 1), "still has a condition"),
    "helper": ("Proof", lambda t: t.replace("module\n", "module\npublic import OpenDoor.sum_ab.Helper\n", 1), "imports OpenDoor.sum_ab.Helper"),
    "example with a condition": ("Example", lambda t: t.replace("theorem runs :", "theorem runs (_ : False) :", 1), "still has a condition"),
    "example without the theorem": ("Example", lambda t: "import OpenDoor.sum_ab.Proof\ntheorem OpenDoor.sum_ab.Example.runs : ∃ n, n = 3 := ⟨3, rfl⟩\n",
                                    "does not use"),
}


def attempt(opts, trick, address, words, widths, **options):
    """`options`: for `check.judge`."""
    part, change, reason = TRICKS[trick]
    folder = opts.work.resolve() / trick.replace(" ", "-")
    shutil.copytree(opts.dir / "OpenDoor", folder / "OpenDoor")
    command = opts.lean.replace("{dir}", str(folder)).split()
    base = folder / "OpenDoor" / NAME
    if trick == "helper":
        (base / "Helper.lean").write_text("module\npublic theorem OpenDoor.help : True := trivial\n", encoding="utf-8")
    if trick in ("wrong decoding", "shifted entry", "wrong entry"):
        main = folder / "OpenDoor" / f"{NAME}.lean"
        text = main.read_text(encoding="utf-8")
        text = text[:text.index("/-- An access plan")] + f"end OpenDoor.{NAME}\nend\n"
        if trick == "wrong decoding":
            right = "words i := (ops i).encode"
            assert text.count(right) == 1
            text = text.replace(right, f"words i := ([{', '.join(map(hex, words))}] : List (BitVec 32)).getD i 0")
            text = text.replace("| 1 => ", "| 1 => .ret ⟨30⟩\n  | 11 => ", 1)
        else:
            own = address - 8 if trick == "shifted entry" else address
            for right, wrong in (("entry := 0", "entry := 8"), (f"⟨{address:#x}, listing", f"⟨{own:#x}, listing")):
                assert text.count(right) == 1
                text = text.replace(right, wrong)
        main.write_text(text, encoding="utf-8")
        (base / "Paths.lean").write_text(f"import OpenDoor.{NAME}\n", encoding="utf-8")
        for f in (main, base / "Paths.lean"):
            # As check.py does: no part of an earlier compiled file may stay.
            for old in f.parent.glob(f.stem + ".olean*"):
                old.unlink()
            check.run(command, folder, f, "-o", str(f.with_suffix(".olean")))
    file = base / f"{part}.lean"
    file.write_text(change(file.read_text(encoding="utf-8")), encoding="utf-8")
    later = [base / "Helper.lean"] * (trick == "helper") + [base / f"{p}.lean" for p in check.PARTS[check.PARTS.index(part):]]
    for f in later:
        for old in f.parent.glob(f.stem + ".olean*"):
            old.unlink()
        status, text = check.run(command, folder, f, "-o", str(f.with_suffix(".olean")))
        if not f.with_suffix(".olean").is_file():
            # An example that no longer fits is not the point here: take one that Lean accepts.
            if f.stem == "Example" and part == "Proof":
                f.write_text("import OpenDoor.sum_ab.Proof\ntheorem OpenDoor.sum_ab.Example.runs : ∃ p : Prop, p := "
                             "⟨_, @OpenDoor.sum_ab.result⟩\n", encoding="utf-8")
                status, text = check.run(command, folder, f, "-o", str(f.with_suffix(".olean")))
            if not f.with_suffix(".olean").is_file():
                return f"NOT TRIED: {f.name} does not compile: {text[-600:]}"
    if trick == "other instructions":
        words = [words[0] ^ 1, *words[1:]]
    if trick == "other address":
        address += 4
    if trick == "wrong alignment":
        widths = [2 * w for w in widths]
    try:
        tricks_common.judge(command, folder, NAME, address, words, widths, **options)
    except SystemExit as why:
        return ("ok, refused: " if reason and reason in str(why) else "WRONG REASON: ") + str(why)[:300]
    return "ok, accepted" if reason is None else "BAD: ACCEPTED"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--elf", required=True, type=pathlib.Path)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--work", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("trick", nargs="*", default=list(TRICKS))
    opts = parser.parse_args()
    address, words = check.function(opts.elf.read_bytes(), NAME)
    _, widths = check.written(opts.elf, NAME)
    bad = 0
    for trick in opts.trick:
        said = attempt(opts, trick, address, words, widths)
        bad += not said.startswith("ok")
        print(f"{trick}: {said}", flush=True)
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
