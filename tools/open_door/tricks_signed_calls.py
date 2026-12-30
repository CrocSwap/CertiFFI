# SPDX-License-Identifier: Apache-2.0
"""A function that signs its return address and calls others, with its proof: `check` must take it, and refuse it after each of these mistakes.
Slow (Lean), so not part of the unit tests.

    python3 -B -m tools.open_door.tricks_signed_calls --elf FILE --function NAME --dir DIR --work NEW --lean COMMAND [TRICK ...]

DIR holds the function and the functions that it calls, compiled with tricks_common.py as tricks.py says. The statement in DIR must have the form that `memory` writes,
`theorem result : WorksSigned code [OpenDoor.G.code, ...] ... allowed ... := ...`. `{dir}` in COMMAND stands for the folder of each trial.
In the wrong statements `allowed` is never true. So Lean accepts a proof of each, and only judge.lean can refuse it.
"""
import argparse
import pathlib
import re
import shutil
import struct
import subprocess
import sys

from . import check, tricks_common

SIGNS, CHECKS, NOP = 0xD503233F, 0xD50323BF, 0xD503201F
PROOF = "by\n  unfold WorksSigned CertiFFI.Card.Entry.CallSafety.Claim.Called; intros; contradiction\n"
FAR = "{{ OpenDoor.{0}.code with pc := OpenDoor.{0}.code.pc + 0x1000 }}"


def unsigned(words):
    """The same function without the signature. One that has none gets one."""
    out = [NOP if w in (SIGNS, CHECKS) else w for w in words]
    return out if out != list(words) else [SIGNS, *words[1:]]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("--elf", "--dir", "--work"):
        parser.add_argument(name, required=True, type=pathlib.Path)
    parser.add_argument("--function", required=True)
    parser.add_argument("--lean", required=True)
    parser.add_argument("trick", nargs="*", help="only these trials. An unknown name prints them all")
    opts = parser.parse_args()
    name, folder, work, data = opts.function, opts.dir.resolve(), opts.work.resolve(), opts.elf.read_bytes()
    text = (folder / "OpenDoor" / name / "Proof.lean").read_text(encoding="utf-8")
    form = re.search(r"theorem result : WorksSigned code \[([^\]]*)\]( .*? )allowed( .*?) :=\n", text)
    if not form:
        raise SystemExit(f"{name} has no statement of the form that this script changes")
    codes = form[1].split(", ")
    order = [c.split(".")[1] for c in codes]
    address, words = check.function(data, name, (), order)
    widths = check.written(opts.elf, name)[1]
    given = [(c, *check.function(data, c, (), order), check.written(opts.elf, c)[1], True) for c in order]
    bad = 0

    def report(what, said, wanted):
        nonlocal bad
        said = " ".join(said.split())
        right = bool(re.search(wanted, said))
        bad += not right
        print(f"{'ok' if right else 'BAD'} {name}, {what}: {said[:420]}", flush=True)

    def judged(at, callees):
        try:
            return "accepted: " + tricks_common.judge(opts.lean.replace("{dir}", str(at)).split(), at, name, address, words, widths, callees)["claim"]
        except SystemExit as stop:
            return str(stop)

    def stated(what, listed, wanted):
        at = work / re.sub(r"\W+", "-", what)
        shutil.copytree(folder / "OpenDoor", at / "OpenDoor")
        here = at / "OpenDoor" / name
        proof = f"{text[:form.start()]}theorem result : WorksSigned code [{', '.join(listed)}]{form[2]}(fun _ _ _ => False){form[3]} := {PROOF}\nend OpenDoor.{name}\nend\n"
        example = f"import OpenDoor.{name}.Proof\ntheorem OpenDoor.{name}.Example.runs : ∃ p : Prop, p := ⟨_, @OpenDoor.{name}.result⟩\n"
        for part, lean in (("Proof", proof), ("Example", example)):
            file = here / f"{part}.lean"
            file.write_text(lean, encoding="utf-8")
            for old in here.glob(part + ".olean*"):
                old.unlink()
            status, said = check.run(opts.lean.replace("{dir}", str(at)).split(), at, file, "-o", str(file.with_suffix(".olean")))
            if status:
                return report(what, f"NOT TRIED, {part}.lean does not compile: {said}", "(?!)")
        report(what, judged(at, given), wanted)
        shutil.rmtree(at / "OpenDoor")

    def built_again(c, code, new, what):
        """The same mistake through the whole command, in a copy: the program was built again, `listing` ran again, and the proofs are the old ones."""
        copy = work / f"{c}-built-again"
        shutil.copytree(folder / "OpenDoor", copy / "OpenDoor")
        file = copy / "program.elf"
        file.write_bytes(data.replace(code, new))
        for n in (*order, name):
            subprocess.run([sys.executable, "-B", "-m", "tools.open_door.listing", "--elf", str(file), "--function", n, "--out", str(copy)], check=True, capture_output=True)
        done = subprocess.run([sys.executable, "-B", "-m", "tools.open_door.check", "--elf", str(file), "--function", name, "--dir", str(copy),
                               "--lean", opts.lean.replace("{dir}", str(copy)), *(x for n in order for x in ("--callee", n))], capture_output=True, text=True)
        said = [x for x in (done.stdout + done.stderr).splitlines() if x.startswith(("FAILED", "NOT CHECKED", "VERDICT", "ERROR"))]
        report(what, f"exit {done.returncode}: {'; '.join(said)}", rf"^exit 1: FAILED OpenDoor/{c}/\S+; .*NOT CHECKED: Lean does not accept this file")
        shutil.rmtree(copy / "OpenDoor")

    # name of the trial: what it does with this name
    trials = {"as it is": lambda what: report(what, judged(folder, given), r"^accepted: \S+\.WorksSigned$"),
              "the same with a condition that never holds": lambda what: stated(what, codes, r"can_hold is missing")}

    def about(i, c, at, ws, xs):
        others = lambda *new: [*given[:i], *new, *given[i + 1:]]
        other, signs = unsigned(ws), "does not sign" if SIGNS in ws else "signs"
        code, new = (struct.pack(f"<{len(w)}I", *w) for w in (ws, other))
        assert data.count(code) == 1
        return {
            f"{c} is missing in the statement": lambda what: stated(what, codes[:i] + codes[i + 1:], rf"leaves out OpenDoor\.{c}\.code, which the function reaches"),
            f"{c} stands at another address in the statement": lambda what: stated(what, [*codes[:i], FAR.format(c), *codes[i + 1:]], r"builds a code with Claim\.Code\.mk"),
            f"{c} is not given with --callee": lambda what: report(what, judged(folder, others()), rf"^NOT CHECKED: .*OpenDoor\.{c}\b"),
            f"{c} lies at another address in the program file":
                lambda what: report(what, judged(folder, others((c, at + 0x1000, ws, xs, True))), rf"the address in OpenDoor\.{c}\.code and in the program file differ"),
            f"{c} {signs} in the program file": lambda what: report(what, judged(folder, others((c, at, other, xs, True))), rf"the instructions in OpenDoor\.{c}\.code and in the program file differ"),
            f"{c} {signs} after the program was built again": lambda what: built_again(c, code, new, what)}

    for i, (c, at, ws, xs, _) in enumerate(given):
        trials |= about(i, c, at, ws, xs)
    if unknown := set(opts.trick) - set(trials):
        raise SystemExit(f"no such trick: {', '.join(sorted(unknown))}. There are: {'; '.join(trials)}")
    for what in opts.trick or trials:
        trials[what](what)
    print(tricks_common.last_line(opts.trick, trials, bad))
    raise SystemExit(bool(bad))


if __name__ == "__main__":
    main()
