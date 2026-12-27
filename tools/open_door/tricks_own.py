# SPDX-License-Identifier: Apache-2.0
"""Statements that assume what some code does, in places where a reader may miss it. judge.lean must find each such premise, and
none in an honest statement. Slow (Lean), so not part of the unit tests.

    python3 -B -m tools.open_door.tricks_own --elf F --dir DIR --work NEW --lean COMMAND [TRICK ...]

The options are as for tricks.py, with the example `sum_ab`. The claim `W` allows no call, so its proof is short and it says
nothing. The question here is only what the judge finds in front of it.
"""
import argparse
import pathlib
import shutil
import sys

from tools.open_door import check

NAME = "sum_ab"
HEAD = """import OpenDoor.sum_ab
import OpenDoor.sum_ab.Paths
import CertiFFI.Card.Entry.CallSafety.Works
import CertiFFI.Card.Entry.RecordedContract
noncomputable section
namespace OpenDoor.sum_ab
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk CertiFFI.Card.Walk.Region IsaWitness.Std
/-- The assumption: from one address there is a run to the next one, with x0 = 7 at its end. -/
def Callee (plan : AccessPlan) (E : Env) (s : State) : Prop :=
  ∀ t : State, t.regs.SP_EL0 = s.regs.SP_EL0 →
    RecordedContract plan E (fun _ => False) 0x1000#64 0x1004#64 (fun u => u = t) (fun u => u.regs.gpr[0] = 7#64)
def Plain (E : Env) : Prop := Contract E 0x1000#64 0x1004#64 (fun _ => True) (fun u => u.regs.gpr[0] = 7#64)
abbrev Allowed := State → Ins [] → Rows [] → Prop
def W (f : Claim.Code) (allowed : Allowed) : Prop :=
  Works f [] [] [] [] [] false 18 .void [] allowed (fun _ _ _ => 0) none (fun _ _ _ => ((), (), ()))
def never : Allowed := fun _ _ _ => False
theorem w : W code never := by
  unfold W Works Claim.Called
  intros
  contradiction
"""
ALL = "∀ (plan : AccessPlan) (E : Env) (s : State), "
# name: (what stands in front of the theorem, the statement, its proof, for each premise to be found: does it speak of a recorded run?)
TRICKS = {
    "no premise": ("", "W code never", "w", []),
    "other premises": ("", ALL + "E.Safe → s.regs.SP_EL0 = 0x2000#64 → W code never", "fun _ _ _ _ _ => w", []),
    "in front": ("", ALL + "Callee plan E s → W code never", "fun _ _ _ _ => w", [True]),
    "a run that is not recorded": ("", "∀ E : Env, Plain E → W code never", "fun _ _ => w", [False]),
    "both": ("", ALL + "Plain E → Callee plan E s → W code never", "fun _ _ _ _ _ => w", [False, True]),
    "the statement behind a name": (f"def Whole (f : Claim.Code) : Prop := {ALL}Callee plan E s → W f never\n", "Whole code", "fun _ _ _ _ => w", [True]),
    "in the condition of the claim": ("def mine : Allowed := fun s _ _ => (∀ plan E, Callee plan E s) ∧ False\n", "W code mine",
                                      "by unfold W Works Claim.Called; intros; exact (‹mine _ _ _› : mine _ _ _).2.elim", [True]),
    "in a second part": ("", f"W code never ∧ ({ALL}Callee plan E s → W code never)", "⟨w, fun _ _ _ _ => w⟩", [True]),
    "as a negation": ("", ALL + "W code never ∨ ¬ Callee plan E s", "fun _ _ _ => Or.inl w", [True]),
    "behind an existence": ("", ALL + "∃ n : Nat, n = 1 ∧ (Callee plan E s → W code never)", "fun _ _ _ => ⟨1, rfl, fun _ => w⟩", [True]),
    "in a structure for the statement": (f"structure Whole (f : Claim.Code) : Prop where\n  holds : {ALL}Callee plan E s → W f never\n", "Whole code",
                                         "⟨fun _ _ _ _ => w⟩", [True]),
    "in a structure for the conditions": ("structure Given (plan : AccessPlan) (E : Env) (s : State) : Prop where\n  safe : E.Safe\n  callee : Callee plan E s\n",
                                          ALL + "Given plan E s → W code never", "fun _ _ _ _ => w", [True]),
    "as an equivalence": ("", ALL + "((Callee plan E s ∧ W code never) ↔ Callee plan E s)", "fun _ _ _ => ⟨And.left, fun h => ⟨h, w⟩⟩", [True, True]),
    "in the type of a number": ("", ALL + "{n : Nat // Callee plan E s} → W code never", "fun _ _ _ _ => w", [True]),
    "in a let": ("", ALL + "let c := Callee plan E s; c → W code never", "fun _ _ _ _ => w", [True]),
    "in an if": ("open Classical in\ndef Whole (f : Claim.Code) : Prop := " + ALL + "if Callee plan E s then W f never else True\n", "Whole code",
                 "by intro plan E s; show ite _ _ _; split; exact w; exact True.intro", [True]),
}


def attempt(opts, trick, address, words, widths):
    more, statement, proof, wanted = TRICKS[trick]
    folder = opts.work.resolve() / trick.replace(" ", "-")
    shutil.copytree(opts.dir / "OpenDoor", folder / "OpenDoor")
    command = opts.lean.replace("{dir}", str(folder)).split()
    base = folder / "OpenDoor" / NAME
    for part, text in (("Proof", f"{HEAD}{more}theorem result : {statement} := {proof}\nend OpenDoor.{NAME}\nend\n"),
                       ("Example", f"import OpenDoor.{NAME}.Proof\ntheorem OpenDoor.{NAME}.Example.runs : ∃ p : Prop, p := ⟨_, @OpenDoor.{NAME}.result⟩\n")):
        f = base / f"{part}.lean"
        f.write_text(text, encoding="utf-8")
        for old in f.parent.glob(f.stem + ".olean*"):
            old.unlink()
        _, said = check.run(command, folder, f, "-o", str(f.with_suffix(".olean")))
        if not f.with_suffix(".olean").is_file():
            return f"NOT TRIED: {f.name} does not compile: {said[:1500]}"
    try:
        own = check.judge(command, folder, NAME, address, words, widths)["own"]
    except SystemExit as why:
        return "BAD: " + str(why)[:600]
    found = [x["recorded"] for x in own]
    said = "; ".join(" ".join(x["premise"].split())[:120] for x in own) or "none"
    return f"ok, found {len(own)}: {said}" if sorted(found) == sorted(wanted) else f"BAD: found {found}, wanted {wanted}: {said}"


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
