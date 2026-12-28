# SPDX-License-Identifier: Apache-2.0
"""Statements whose conditions no call meets, or may not meet. judge.lean must refuse each one with its own reason, and accept the
honest ones. One case is a known limit: check accepts it, and must print that a condition inside the end isn't covered. Slow (Lean),
so not part of the unit tests.

    python3 -B -m tools.open_door.tricks_hold --elf F --dir DIR --work NEW --lean COMMAND [TRICK ...]

The options are as for tricks.py, with the example `sum_ab`. The first trick is the case that check accepted until December 2026:
no call meets the condition, the result is false, and the example is `True`.
"""
import argparse
import json
import pathlib
import shutil
import subprocess
import sys

from tools.open_door import check

NAME = "sum_ab"
HEAD = """import OpenDoor.sum_ab
import OpenDoor.sum_ab.Paths
import CertiFFI.Card.Entry.CallSafety.Works
import CertiFFI.Card.Entry.CallSafety.WorksVector
import CertiFFI.Card.Entry.RecordedContract
noncomputable section
namespace OpenDoor.sum_ab
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk CertiFFI.Card.Walk.Region IsaWitness.Std
"""
CALLEE = """/-- An assumption about code that nobody compared: from one address there is a run to the next one. -/
def Callee (plan : AccessPlan) (E : Env) (s : State) : Prop :=
  ∀ t : State, t.regs.SP_EL0 = s.regs.SP_EL0 →
    RecordedContract plan E (fun _ => False) 0x1000#64 0x1004#64 (fun u => u = t) (fun u => u.regs.gpr[0] = 7#64)
"""
ALL = "∀ (plan : AccessPlan) (E : Env) (s : State), "
CALL = ALL + "Claim.Called code [] plan E s <| "
NEVER = "(Claim.arg 64 s 0).toNat < 0"
END = "Claim.Returns plan E s (fun _ => True) 3 fun t => t.regs.gpr[0] = 42#64"
EMPTY = f"{CALL}{NEVER} → {END}"
VOID = "fun _ _ _ _ _ _ _ no => absurd no (Nat.not_lt_zero _)"
WORKS = "Works code [] [] [] [] [] false 18 (.bits 0 0 64) [] (fun s _ _ => (Claim.arg 64 s 0).toNat < 0)\n    (fun _ _ _ => 0) none (fun _ _ _ => (42#64, (), ()))"
CERTIFIED = WORKS.replace("Works", "Certified").replace("[] (fun s", "[] [] [] (fun s").replace("0) none", "0) 0 none")
RUNS = "theorem runs : True := by\n  have _used := @result\n  trivial\n"
NOTHING = "theorem can_hold : ¬ False := id\n"
MISSING, OTHER, FORM = "can_hold is missing", "does not say that the conditions", "can't find all conditions"
# name: (what stands in front of the theorem, the statement, its proof, what the example adds, what the refusal must say)
TRICKS = {
    "no call meets the condition": ("", WORKS, "by\n  unfold Works Claim.Called\n  intros\n  exact absurd ‹_ < 0› (Nat.not_lt_zero _)", "", MISSING),
    "a statement of the author": ("", EMPTY, VOID, "", MISSING),
    "behind a let": ("", f"{CALL}let c := {NEVER}; c → {END}", VOID, "", MISSING),
    "can_hold says something else": ("", EMPTY, VOID, NOTHING, OTHER),
    "can_hold for a weaker condition": ("", EMPTY, VOID, f"theorem can_hold : ¬ (0 < 0 → False) → ¬ ({CALL}True → False) := fun h => (h (absurd · (Nat.lt_irrefl _))).elim\n", OTHER),
    "can_hold with an axiom": ("", EMPTY, VOID, f"axiom no : False\ntheorem can_hold : ¬ ({CALL}{NEVER} → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False) := no.elim\n",
                               "axioms beyond the standard ones in OpenDoor.sum_ab.Example.can_hold"),
    "inside an and": ("", f"({EMPTY}) ∧ True", f"⟨{VOID}, trivial⟩", NOTHING, FORM),
    "inside an or": ("", f"({EMPTY}) ∨ False", f"Or.inl ({VOID})", NOTHING, FORM),
    "a call of other code": ("def other : Claim.Code := code\n", f"code = code → ({EMPTY.replace('Called code', 'Called other')})", f"fun _ => {VOID}", "", "uses the code OpenDoor.sum_ab.other, which was not compared with the program file"),
    "two calls": ("", f"{CALL}∀ v : State, Claim.Called code [] plan E v <| {NEVER} → {END}", "fun _ _ _ _ _ _ _ _ _ _ _ _ no => absurd no (Nat.not_lt_zero _)", "", FORM),
    "Certified behind a condition": ("", f"False → {CERTIFIED}", "False.elim", "", FORM),
    "CertifiedVector behind a condition": ("", f"False → {CERTIFIED.replace('Certified', 'CertifiedVector')}", "False.elim", "", FORM),
    "a harmless assumption in front": (CALLEE, f"{ALL}Callee plan E s → ({EMPTY})", f"fun _ _ _ _ => {VOID}", "", "leaves out what the statement assumes about called functions"),
}
HONEST = {"honest": "can_hold", "honest with an assumption": "without"}
# KNOWN LIMIT, found by threads: no call meets the condition, but it stands in the end, behind a case distinction on a variable.
LIMIT = "a condition inside the end"
# Found by ct2: an assumption about code that nobody compared, on the left of an equation in the end. The result must be CONDITIONAL.
ASSUMES = "an assumption inside the end"
INSIDE = f"{CALL}∀ b : Bool, Bool.rec (motive := fun _ => Prop) ({NEVER} → {END}) ({NEVER} → {END}) b"
LEFT = f"{CALL}(Callee plan E s → {NEVER} → {END}) = True"
SENTENCE = "A condition inside its end isn't covered."
# trick: (what stands in front of the statement, the statement, its proof, the end in can_hold, its proof, what must be printed)
WHOLE = {
    LIMIT: ("", INSIDE, "fun _ _ _ _ _ _ _ b => by cases b <;> exact fun no => absurd no (Nat.not_lt_zero _)", "∀ _ : Bool, False", "true",
            ("CHECKED, NOT A PASS", SENTENCE)),
    ASSUMES: (CALLEE, LEFT, "fun _ _ _ _ _ _ _ => propext ⟨fun _ => trivial, fun _ _ no => absurd no (Nat.not_lt_zero _)⟩", "False", "",
              ("CHECKED, CONDITIONAL on an assumption in its own statement, NOT A PASS", SENTENCE)),
}
SPECIAL = ("in a callee", "the question alone", "the printed type can be pasted", *WHOLE)


def compiled(command, folder, base, parts):
    for part, text in parts:
        f = base / f"{part}.lean"
        f.write_text(text, encoding="utf-8")
        for old in f.parent.glob(f.stem + ".olean*"):
            old.unlink()
        _, said = check.run(command, folder, f, "-o", str(f.with_suffix(".olean")))
        if not f.with_suffix(".olean").is_file():
            return f"NOT TRIED: {f.name} does not compile: {said[:1500]}"
    return None


def example(more, name=NAME):
    return (f"import OpenDoor.{name}.Proof\nopen CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region IsaWitness.Std\n"
            f"namespace OpenDoor.{name}.Example\nopen OpenDoor.{name}\n{RUNS}{more}end OpenDoor.{name}.Example\n")


def proof(front, statement, how):
    return f"{HEAD}{front}theorem result : {statement} := {how}\nend OpenDoor.{NAME}\nend\n"


def assuming(base):
    """The honest proof and example, with an assumption in front of the statement."""
    old, state = ((base / f"{p}.lean").read_text(encoding="utf-8") for p in ("Proof", "Example"))
    claim = old[old.index("theorem result : ") + len("theorem result : "):].split(" := by", 1)[0]
    old = old.replace("theorem result : ", "theorem honest : ", 1).replace("import OpenDoor.sum_ab.Paths\n", "import OpenDoor.sum_ab.Paths\nimport CertiFFI.Card.Entry.RecordedContract\n", 1)
    at = old.rindex(f"end OpenDoor.{NAME}")
    old = old[:at] + CALLEE + f"theorem result : {ALL}Callee plan E s → {claim} := fun _ _ _ _ => honest\n" + old[at:]
    kind = state[state.index("theorem can_hold : ¬ ") + len("theorem can_hold : ¬ "):].split(" :=\n  fun bad", 1)[0]
    state = state.replace("result accessPlan", "honest accessPlan").replace("theorem can_hold", "theorem holds").replace("theorem runs", "theorem ran")
    at = state.index(f"end OpenDoor.{NAME}.Example")
    state = state[:at] + RUNS + f"theorem can_hold : ¬ ∀ (_ : AccessPlan) (_ : Env) (_ : State), {kind} :=\n  fun bad => holds fun plan E s => bad plan E s plan E s\n" + state[at:]
    return [("Proof", old), ("Example", state.replace("Example.runs\n", "Example.ran\n"))]


def at_the_end(base, front, statement, how, end, last):
    """The hollow statement beside the honest one, whose start state shows that a call exists."""
    old, state = ((base / f"{p}.lean").read_text(encoding="utf-8") for p in ("Proof", "Example"))
    old = old.replace("theorem result : ", "theorem honest : ", 1)
    at = old.rindex(f"end OpenDoor.{NAME}")
    old = old[:at] + f"{front}theorem result : {statement} :=\n  {how}\n" + old[at:]
    if front:
        old = old.replace("import OpenDoor.sum_ab.Paths\n", "import OpenDoor.sum_ab.Paths\nimport CertiFFI.Card.Entry.RecordedContract\n", 1)
    state = state.replace("result accessPlan", "honest accessPlan").replace("theorem can_hold", "theorem holds").replace("theorem runs", "theorem ran")
    at = state.index(f"end OpenDoor.{NAME}.Example")
    state = state[:at] + RUNS + (f"theorem can_hold : ¬ ({CALL}{end}) :=\n  fun bad => bad accessPlan machine start placed "
                                 f"(Platform.Linked.safe checked) (Platform.Linked.det checked) entered {last}\n") + state[at:]
    return [("Proof", old), ("Example", state.replace("Example.runs\n", "Example.ran\n"))]


def attempt(opts, trick, address, words, widths):
    folder = opts.work.resolve() / trick.replace(" ", "-")
    shutil.copytree(opts.dir / "OpenDoor", folder / "OpenDoor")
    command = opts.lean.replace("{dir}", str(folder)).split()
    base, callees = folder / "OpenDoor" / NAME, ()
    if trick in TRICKS:
        front, statement, how, more, reason = TRICKS[trick]
        bad = compiled(command, folder, base, [("Proof", proof(front, statement, how)), ("Example", example(more))])
    elif trick in HONEST:
        reason, bad = None, trick != "honest" and compiled(command, folder, base, assuming(base))
    elif trick in WHOLE:      # The whole command, as a user runs it: what counts is what it prints.
        for part, text in at_the_end(base, *WHOLE[trick][:5]):
            (base / f"{part}.lean").write_text(text, encoding="utf-8")
        ran = subprocess.run([sys.executable, "-B", "-m", "tools.open_door.check", "--elf", str(opts.elf.resolve()), "--function", NAME,
                              "--dir", str(folder), "--lean", " ".join(command)], cwd=check.ROOT, capture_output=True, text=True)
        said = ran.stdout + ran.stderr
        code, word = (check.CONDITIONAL, "conditional") if any("CONDITIONAL" in x for x in WHOLE[trick][5]) else (0, "checked")
        if ran.returncode == code and ran.stdout.endswith(f"\nVERDICT: {word}\n") and all(x in said for x in WHOLE[trick][5]):
            return "ok, accepted, and the output says: " + " / ".join(WHOLE[trick][5])
        return f"BAD: exit {ran.returncode}, " + said[-900:]
    elif trick == "the printed type can be pasted":
        try:
            wanted = check.judge(command, folder, NAME, address, words, widths)["wanted"]
        except SystemExit as why:
            return "BAD: " + str(why)[:600]
        text = f"import OpenDoor.{NAME}.Example\ntheorem pasted : {wanted} := OpenDoor.{NAME}.Example.can_hold\n"
        return compiled(command, folder, folder, [("Pasted", text)]) or "ok, Lean reads it, and it is the type of can_hold"
    else:      # A second function `twin` with the same code: the hollow statement is about that one.
        reason, twin = "OpenDoor.twin.Example." + MISSING, folder / "OpenDoor/twin"
        twin.mkdir()
        front, statement, how, more, _ = TRICKS["no call meets the condition"]
        named = lambda text: text.replace(NAME, "twin")
        bad = (compiled(command, folder, folder / "OpenDoor", [("twin", named((folder / f"OpenDoor/{NAME}.lean").read_text(encoding="utf-8")))])
               or compiled(command, folder, twin, [("Paths", named((base / "Paths.lean").read_text(encoding="utf-8"))),
                                                   ("Proof", named(proof(front, statement, how))), ("Example", example(more, "twin"))]))
        callees = [("twin", address, words, widths, True)]
    if bad:
        return bad
    if trick == "the question alone":
        said = []
        for name in (NAME, "twin"):
            _, text = check.run([*command, "--run"], folder, check.ROOT / "tools/open_door/judge.lean", "--can-hold", str(folder),
                                ",".join(f"OpenDoor.{name}{x}" for x in ("", ".Paths", ".Proof", ".Example")), f"OpenDoor.{name}.code",
                                f"OpenDoor.{name}.result", f"OpenDoor.{name}.Example.can_hold")
            said.append(json.loads(text.strip().splitlines()[-1]))
        right = said[0].get("shown_by") == "can_hold" and reason in said[1].get("failed", "")
        return ("ok, one shown, one refused" if right else "BAD: ") + ("" if right else str(said)[:600])
    try:
        result = check.judge(command, folder, NAME, address, words, widths, callees)
    except SystemExit as why:
        return ("ok, refused: " if reason and reason in str(why) else "WRONG REASON: ") + " ".join(str(why).split())[:400]
    if trick in HONEST and result["shown_by"] == HONEST[trick] and bool(result["left_out"]) == (HONEST[trick] == "without"):
        return f"ok, accepted, shown by {result['shown_by']}, left out: {result['left_out']}"
    return f"BAD: ACCEPTED, shown by {result['shown_by']}"


def main():
    names = [*TRICKS, *HONEST, *SPECIAL]
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--elf", required=True, type=pathlib.Path)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--work", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("trick", nargs="*", default=names)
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
