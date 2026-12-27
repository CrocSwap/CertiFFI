# SPDX-License-Identifier: Apache-2.0
"""MOVI with a wrong width, register or constant: nothing of it may be accepted. Slow (Lean), so not part of the unit tests.

    python3 -B -m tools.open_door.tricks_vectors --elf F --dir DIR --work NEW --lean COMMAND [TRICK ...]

The options are as for tricks.py, with the example `clear8`, whose first instruction is `movi v0.4s, #0`. Each wrong
word is tried in four ways: the program holds it and the files say `movi v0.4s, #0`; the listing holds it and the program does not; the
listing names it but keeps the right words; and the step theorem says it. The first three are asked of judge.lean alone, with a statement
that needs no proof, the second one also of the whole command. The fourth one is for Lean itself. The `honest` cases must be
accepted. Each refusal must give its own reason, so an error of another kind, such as a timeout, is never taken for one.
"""
import argparse
import pathlib
import shutil
import subprocess
import sys

from tools.open_door import check

NAME = "clear8"
RIGHT = 0x4F000400
WRONG = {"width": 0x0F000400,        # movi v0.2s, #0: it leaves the same 128 bits, and is still another instruction
         "lanes": 0x4F008400,        # movi v0.8h, #0: the same bits again
         "register": 0x4F000401,     # movi v1.4s, #0: q0, which is stored, keeps its old value
         "constant": 0x4F000420}     # movi v0.4s, #1
FIELDS = "⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩"      # q op a b c mode_hi mode_lo d e f g h rd
SAID = {"width": (FIELDS, FIELDS.replace("⟨1", "⟨0")), "lanes": (FIELDS, "⟨1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0⟩"),
        "register": (FIELDS, FIELDS.replace("0⟩", "1⟩")), "constant": ("(0x0#128)", "(0x1#128)")}
HOLLOW = f"""import OpenDoor.{NAME}
import CertiFFI.Card.Entry.CallSafety.WorksVector
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory
theorem OpenDoor.{NAME}.result : WorksVector OpenDoor.{NAME}.code [] [] [] [] [] false 0 .void [] (fun _ _ _ => True) (fun _ _ _ => 0)
    none (fun _ _ _ => ((), (), ())) := sorry
"""
USES = f"import OpenDoor.{NAME}.Proof\ntheorem OpenDoor.{NAME}.Example.runs : ∃ p : Prop, p := ⟨_, @OpenDoor.{NAME}.result⟩\n"
OTHER, NOT_ITS_WORD = "the instructions in", "is not the one that its word stands for"
NOT_WRITTEN, UNTRUE = "is not what `listing` writes for this program file", "Tactic `decide` proved that the proposition"
TRICKS = ["honest", "command: honest", "step: honest", *(f"{way} {what}" for what in WRONG for way in ("program:", "listing:", "command:", "decoding:", "step:"))]


def compiled(command, folder, base, files):
    """Writes the files and compiles them. What Lean says if it refuses one, else None."""
    for f, text in files:
        f.write_text(text, encoding="utf-8")
        for old in f.parent.glob(f.stem + ".olean*"):
            old.unlink()
        _, said = check.run(command, folder, f, "-o", str(f.with_suffix(".olean")))
        if not f.with_suffix(".olean").is_file():
            return f"{f.name}: {said}"
    return None


def once(text, old, new):
    assert text.count(old) == 1, (old, text.count(old))
    return text.replace(old, new)


def attempt(opts, trick, address, words, widths):
    way, _, what = trick.partition(": ")
    folder = opts.work.resolve() / trick.replace(": ", "-")
    shutil.copytree(opts.dir / "OpenDoor", folder / "OpenDoor")
    command = opts.lean.replace("{dir}", str(folder)).split()
    main, base = folder / "OpenDoor" / f"{NAME}.lean", folder / "OpenDoor" / NAME
    listed, reason = main.read_text(encoding="utf-8"), None
    if way == "program":
        words, reason = [WRONG[what], *words[1:]], OTHER
    elif way == "command":      # The whole command, as a user runs it, with only the word in the listing changed.
        if what != "honest":
            main.write_text(once(listed, f"| 0 => .plain {RIGHT:#x}#32", f"| 0 => .plain {WRONG[what]:#x}#32"), encoding="utf-8")
        ran = subprocess.run([sys.executable, "-B", "-m", "tools.open_door.check", "--elf", str(opts.elf.resolve()), "--function", NAME, "--dir",
                              str(folder), "--result", "none", "--lean", " ".join(command)], cwd=check.ROOT, capture_output=True, text=True)
        said = " ".join((ran.stdout + ran.stderr).split())
        if what == "honest":
            return "ok, accepted" if ran.returncode == 0 and said.endswith("VERDICT: checked") else f"BAD: exit {ran.returncode}: {said[-600:]}"
        if ran.returncode == 0 or "VERDICT: refused" not in said:
            return f"BAD: exit {ran.returncode}: {said[-600:]}"
        return ("ok, refused: " if NOT_WRITTEN in said else "WRONG REASON: ") + said[:260]
    elif way == "step":
        steps = (base / "Paths.lean").read_text(encoding="utf-8")
        proof = steps.index("SimdRecord.movi")
        at, end = steps.rindex("\ntheorem ", 0, proof), steps.index("\n\n", proof)
        old, new = SAID.get(what, ("", ""))
        changed = steps[at:end] if what == "honest" else once(steps[at:end], old, new)
        said = compiled(command, folder, base, [(base / "Paths.lean", steps[:at] + changed + steps[end:])])
        if what == "honest" or said is None:
            return "ok, accepted" if what == "honest" and said is None else "BAD: " + (said or "ACCEPTED")[:600]
        said = " ".join(said.split())
        about = "Imm.repeatImm" if what == "constant" else "Movi.Unrestricted.encode"      # What the kernel computes and finds to be wrong.
        return ("ok, Lean refuses it: " if f"{UNTRUE} " in said and about in said.split(UNTRUE)[1][:200] else "WRONG REASON: ") + said[:400]
    elif way in ("listing", "decoding"):
        wrong = once(listed[:listed.index("/-- An access plan")] + f"end OpenDoor.{NAME}\nend\n", f"| 0 => .plain {RIGHT:#x}#32", f"| 0 => .plain {WRONG[what]:#x}#32")
        reason = OTHER
        if way == "listing":        # The file itself says which words it has. That line is made to fit.
            wrong = once(wrong, f"= [{RIGHT:#x}, ", f"= [{WRONG[what]:#x}, ")
        else:
            wrong, reason = once(wrong, "words i := (ops i).encode", f"words i := ([{', '.join(map(hex, words))}] : List (BitVec 32)).getD i 0"), NOT_ITS_WORD
        said = compiled(command, folder, base, [(main, wrong), (base / "Paths.lean", f"import OpenDoor.{NAME}\n"), (base / "Proof.lean", HOLLOW),
                                                (base / "Example.lean", USES)])
        if said:
            return "NOT TRIED: " + said[:900]
    try:
        check.judge(command, folder, NAME, address, words, widths)
    except SystemExit as why:
        return ("ok, refused: " if reason and reason in str(why) else "WRONG REASON: ") + " ".join(str(why).split())[:260]
    return "ok, accepted" if reason is None else "BAD: ACCEPTED"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--elf", required=True, type=pathlib.Path)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--work", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("trick", nargs="*", default=TRICKS)
    opts = parser.parse_args()
    address, words = check.function(opts.elf.read_bytes(), NAME)
    assert words[0] == RIGHT, hex(words[0])
    _, widths = check.written(opts.elf, NAME)
    bad = 0
    for trick in opts.trick:
        said = attempt(opts, trick, address, words, widths)
        bad += not said.startswith("ok")
        print(f"{trick}: {said}", flush=True)
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
