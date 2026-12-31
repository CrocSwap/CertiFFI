# SPDX-License-Identifier: Apache-2.0
"""Long functions: the listings that `listing` writes in pieces of 64 instructions, and what the judge (`sameCode` in judge.lean) says about right codes of many
lengths, and about codes with one fault at a border of 64, in the last piece, or in the count. This needs Lean and the built library.

    python3 -B -m tools.open_door.tricks_pieces --dir EMPTY_FOLDER --lean "COMMAND THAT RUNS LEAN WITH THE FOLDER ON ITS PATH"

First Lean compiles three listings of 257 instructions, whose theorems `listing` writes in pieces: at a fixed address, at any address, and with a load
that needs no alignment. Nothing else is proved here. Each code is a definition, and `judge.lean --code` says whether `check` would take it for the code in the
program file. Each wrong one must be refused for the reason written beside it."""
import argparse
import json
import pathlib
import shlex
import subprocess
from unittest import mock

from . import check, listing, tricks_common

PLACE = 0x10001230
# eor x0, x0, x1; add x0, x0, x2; sub x0, x0, x3; and x3, x0, x1; ldr x3, [x4, #8]; add x1, x1, #5; str x0, [x4]. Seven, so that no two pieces are alike.
SOME = (0xCA010000, 0x8B020000, 0xCB030000, 0x8A010003, 0xF9400483, 0x91001421, 0xF9000080)
WORDS = [SOME[i % 7] for i in range(129)] + [0xD65F03C0]
WIDTHS = [8 if w >> 24 == 0xF9 else 1 for w in WORDS]
ADDRESS, ENTRY, INSTRUCTIONS, ALIGNMENTS = (f"the {x} in" for x in ("address", "entry", "instructions", "alignments"))
ROW = "is not the one that its word stands for"


def code(count=130, place=f"{PLACE:#x}", width="width", **parts):
    parts = "".join(f", {name} := {value}" for name, value in parts.items())
    return f"⟨{place}, {{ listing with count := {count}{parts} }}, {width}⟩"


def at(k, what, there):
    return f"fun i => if i = {k} then {there} else {what} i"


def word(k):
    return at(k, "listing.words", "listing.words i ^^^ 1")


# name: (the code, how many words the program file has, None if it must be accepted, else a part of the reason)
CASES = {f"right_{n}": (code(n), n, None) for n in (1, 2, 63, 64, 65, 127, 128, 129, 130)}
CASES |= {f"word_{k}": (code(words=word(k)), 130, INSTRUCTIONS) for k in (0, 63, 64, 127, 128, 129)}
CASES |= {f"row_{k}": (code(op=at(k, "listing.op", ".nop")), 130, ROW) for k in (0, 63, 64, 70, 128, 129)}
CASES |= {f"width_{k}": (code(width=at(k, "width", "16")), 130, ALIGNMENTS) for k in (0, 63, 64, 128, 129)}
CASES |= {
    # The count: one more or one less than the program file has, inside a piece and at a border.
    "longer_64": (code(65), 64, INSTRUCTIONS), "longer_128": (code(129), 128, INSTRUCTIONS), "longer_129": (code(130), 129, INSTRUCTIONS),
    "shorter_65": (code(64), 65, INSTRUCTIONS), "shorter_129": (code(128), 129, INSTRUCTIONS), "shorter_130": (code(129), 130, INSTRUCTIONS),
    "nothing": (code(0), 130, INSTRUCTIONS),
    # A whole piece: left out, there twice, or two of them exchanged.
    "left_out": (code(66, words="fun i => listing.words (if i < 64 then i else i + 64)", op="fun i => listing.op (if i < 64 then i else i + 64)",
                      width="fun i => width (if i < 64 then i else i + 64)"), 130, INSTRUCTIONS),
    "twice": (code(words="fun i => listing.words (if i < 64 then i else i - 64)"), 130, INSTRUCTIONS),
    "exchanged": (code(words="fun i => listing.words (if i < 64 then i + 64 else if i < 128 then i - 64 else i)"), 130, INSTRUCTIONS),
    # Place and entry are asked first, and the first fault is the one that is named.
    "place": (code(place=f"{PLACE + 4:#x}"), 130, ADDRESS), "entry": (code(entry="4"), 130, ENTRY),
    "place_and_word": (code(place=f"{PLACE + 4:#x}", words=word(129)), 130, ADDRESS),
    "word_and_width": (code(words=word(129), width=at(0, "width", "16")), 130, INSTRUCTIONS),
    "width_and_row": (code(op=at(0, "listing.op", ".nop"), width=at(129, "width", "16")), 130, ALIGNMENTS),
}

# The judge itself, but its kernel gets only one step, or only a depth of one: then even a right code has no answer. The judge must say so and must not say that
# something differs. A limit of memory would be no trial: Lean's interpreter ends at it long before the kernel does.
# `replay_...`: the same for the author's own proof, which Lean's `Replay` sends through the new kernel: a copy of Lean's file, with these limits.
# `replay_wrong`: an answer, and one of these sentences stands in it, but not as the last line. That stays an ordinary refusal.
ALL, AGAIN = "addDeclCore 0 0 (.thmDecl", "else env.replay new"
TIRED = {"time": (ALL, "addDeclCore 1 0 (.thmDecl", "NO ANSWER: Lean's kernel ran out of time at the question OpenDoorCode"),
         "depth": (ALL, "addDeclCore 0 1 (.thmDecl", "NO ANSWER: Lean's kernel ran out of depth"),
         "replay_time": (AGAIN, "else env.tiredReplay new", "NO ANSWER: Lean's kernel ran out of time when it checked the proof again (while replaying declaration 'OpenDoor.w."),
         "replay_depth": (AGAIN, "else env.tiredReplay new", "NO ANSWER: Lean's kernel ran out of depth (deep recursion) when it checked the proof again (while replaying declaration 'OpenDoor.w."),
         "replay_wrong": (AGAIN, """else throw <| .userError "while replaying declaration 'x':\\n(kernel) deterministic timeout\\n(kernel) declaration type mismatch\"""",
                          "refused: while replaying declaration 'x':\n(kernel) deterministic timeout\n(kernel) declaration type mismatch")}


def tired(what, folder, lean):
    """The file of a judge that gives up."""
    def changed(text, old, new):
        if text.count(old) != 1:
            raise SystemExit(f"NOT TRIED: this stands no longer once in the file: {old}")
        return text.replace(old, new)
    judge = changed(check.JUDGE.read_text(encoding="utf-8"), *TIRED[what][:2])
    if "tiredReplay" in judge:
        home = subprocess.run([*lean, "--print-prefix"], cwd=folder, capture_output=True, text=True, check=True).stdout.strip()
        again = (pathlib.Path(home) / "src/lean/Lean/Replay.lean").read_text(encoding="utf-8")
        again = changed(again[again.index("namespace Lean.Kernel.Environment"):again.index("\nend Kernel.Environment\n")] + "\nend Lean.Kernel.Environment\n", "addDeclCore 0 0 d", "addDeclCore 1 0 d" if what == "replay_time" else "addDeclCore 0 1 d")
        again = changed(again, "def replay (", "def tiredReplay (").replace("namespace Replay", "namespace TiredReplay").replace("end Replay", "end TiredReplay").replace("open Replay", "open TiredReplay")
        judge = changed(judge, "namespace OpenDoor.Judge\n", again + "\nnamespace OpenDoor.Judge\n")
    (folder / f"tired_{what}.lean").write_text(judge, encoding="utf-8")
    return folder / f"tired_{what}.lean"


def text():
    lines = ["module", "public import OpenDoor.w", "@[expose] public noncomputable section", "namespace OpenDoor.w", "open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk"]
    lines += [f"def c_{name} : Claim.Code := {said}" for name, (said, _, _) in CASES.items()]
    return "\n".join([*lines, "end OpenDoor.w", "end", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    opts = parser.parse_args()
    folder, lean = opts.dir.resolve(), shlex.split(opts.lean)
    (folder / "OpenDoor/w").mkdir(parents=True, exist_ok=True)
    rows, _ = listing.rows_of("w", WORDS)
    files = {"OpenDoor/w.lean": listing.lean("w", PLACE, WORDS, rows, "0" * 64), "OpenDoor/w/Proof.lean": text()}
    long = [SOME[i % 7] for i in range(256)] + [0xD65F03C0]
    for name, more in (("fixed", {}), ("moved", {"moved": True}), ("loose", {"loose": frozenset([4])})):
        files[f"OpenDoor/{name}.lean"] = listing.lean(name, PLACE, long, listing.rows_of(name, long)[0], "0" * 64, **more)
    for name, what in files.items():
        (folder / name).write_text(what, encoding="utf-8")
        done = subprocess.run([*lean, name, "-o", str((folder / name).with_suffix(".olean"))], cwd=folder, capture_output=True, text=True)
        if done.returncode:
            raise SystemExit(f"{name} does not compile:\n{done.stdout}{done.stderr}")
    asked = {"Proof": {f"OpenDoor.w.c_{name}:{count}": why for name, (_, count, why) in CASES.items()}}
    wanted, said, bad = {}, {}, 0
    for (module, some), judge in [*((x, check.JUDGE) for x in asked.items()), *((("Proof", {"OpenDoor.w.c_right_130:130": TIRED[what][2]}), tired(what, folder, lean)) for what in TIRED)]:
        with mock.patch.object(check, "JUDGE", judge):
            _, answer = tricks_common.ask(lean, folder, "--code", ["OpenDoor.w", f"OpenDoor.w.{module}"], str(PLACE), ",".join(map(str, WORDS)), ",".join(map(str, WIDTHS)), *some)
        if judge != check.JUDGE:                    # The same code as above, so its answer gets a name of its own.
            answer, some = (x.replace("c_right_130", f"c_right_130_{judge.stem}") for x in (answer, json.dumps(some)))
            some = json.loads(some)
        try:
            told = json.loads(answer.strip().splitlines()[-1])
            said |= {name: f"refused: {told['failed']}" for name in some} if isinstance(told, dict) else {x["name"]: x["said"] for x in told}
        except (IndexError, ValueError, TypeError):
            raise SystemExit(f"the judge broke off:\n{answer}") from None
        wanted |= some
    for name, why in wanted.items():
        got = said[name]
        right = got == "accepted" if why is None else got.startswith("refused") and why in got
        bad += not right
        print(f"{'ok ' if right else 'BAD'} {name.removeprefix('OpenDoor.w.c_')}: {got[:200]}")
    print(f"{len(wanted) - bad} of {len(wanted)} as expected")
    raise SystemExit(bool(bad))


if __name__ == "__main__":
    main()
