# SPDX-License-Identifier: Apache-2.0
"""Statements that assume what some code does, in places where a reader may miss it. judge.lean must find each such premise, and
none in an honest statement. Slow (Lean), so not part of the unit tests.

    python3 -B -m tools.open_door.tricks_own --dir DIR --work NEW --lean COMMAND [TRICK ...]

The options are as for tricks.py, with the example `sum_ab`. The claim `W` allows no call, so its proof is short and it says
nothing. The question here is only what the judge finds in front of it.
"""
import argparse
import json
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
C = "(Callee plan E s → W code never)"
PICK = """structure Pick (f : Claim.Code) (plan : AccessPlan) (E : Env) (s : State) (n : Nat) : Prop where
  h : Nat.rec (motive := fun _ => Prop) True (fun _ _ => Callee plan E s → W f never) n
"""
# name: (what stands in front of the theorem, the statement, its proof, for each premise to be found: does it speak of a recorded run?
# None: at least one must be found)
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
    "in an if": ("def Whole (f : Claim.Code) : Prop := " + ALL + "@ite Prop (Callee plan E s) (Classical.propDecidable _) (W f never) True\n", "Whole code",
                 "by unfold Whole; intro plan E s; split; exact w; exact True.intro", [True]),
    # Found by ct2: the first version of the search missed these three.
    "in a structure that is used twice": (PICK, ALL + "Pick code plan E s 1 ∧ Pick code plan E s 0", "fun _ _ _ => ⟨⟨fun _ => w⟩, ⟨True.intro⟩⟩", [True]),
    "behind a variable": ("", ALL + "∀ F : Prop → Prop, (∀ q : Prop, q → F q) → F (Callee plan E s → W code never)", "fun _ _ _ _ h => h _ (fun _ => w)", [True]),
    "in the condition of a Certified": ("""def mine : Allowed := fun _ _ _ => ∀ plan E s, Callee plan E s
def Cert (f : Claim.Code) : Prop := Certified f [] [] [] [] [] false 18 .void [] [] [] mine (fun _ _ _ => 0) 0 none (fun _ _ _ => ((), (), ()))
""", "Cert code ∨ True", "Or.inr True.intro", [True]),
    # Found by ct2 in the second version: the left side of `=` is no index, and a constructor says something behind its last field.
    "left of an equation": ("", ALL + C + " = True", "fun _ _ _ => propext ⟨fun _ => trivial, fun _ _ => w⟩", [True]),
    "right of an equation": ("", ALL + "True = " + C, "fun _ _ _ => propext ⟨fun _ _ => w, fun _ => trivial⟩", [True]),
    "decided to be false": ("", ALL + "@decide (Callee plan E s) (Classical.propDecidable _) = false ∨ W code never", "fun _ _ _ => Or.inr w", None),
    "named by an equation": ("", ALL + "∃ q : Prop, " + C + " = q ∧ q", "fun _ _ _ => ⟨_, rfl, fun _ => w⟩", [True]),
    "in the result of a constructor": ("inductive K (plan : AccessPlan) (E : Env) (s : State) : Prop → Prop\n  | mk : K plan E s " + C + "\n",
                                       ALL + "∃ q : Prop, K plan E s q ∧ q", "fun _ _ _ => ⟨_, .mk, fun _ => w⟩", None),
    "left of an equation in the end": ("", ALL + "Claim.Called code [] plan E s (" + C + " = True)",
                                       "by unfold Claim.Called; intros; exact propext ⟨fun _ => trivial, fun _ _ => w⟩", [True]),
    # In each of these the two parts stand beside each other, and only something else says that the first is a premise of the second.
    "two arguments of a variable": ("", ALL + "∀ F : Prop → Prop → Prop, (∀ p q : Prop, (p → q) → F p q) → F (Callee plan E s) (W code never)",
                                    "fun _ _ _ _ h => h _ _ (fun _ => w)", [True, True]),
    "the ends of a chain": ("inductive Chain : Prop → Prop → Prop\n  | one (p q : Prop) : (p → q) → Chain p q\n  | more (p q r : Prop) : Chain p q → Chain q r → Chain p r\n",
                            ALL + "Chain (Callee plan E s) (W code never)", "fun _ _ _ => .one _ _ (fun _ => w)", None),
    "a case that uses the one before": ("", ALL + "∀ n : Nat, Nat.rec (motive := fun _ => Prop) (Callee plan E s ∨ W code never) (fun _ before => before → W code never) (n + 1)",
                                        "fun _ _ _ _ _ => w", None),
    "a case of a variable": ("", ALL + "∀ b : Bool, Bool.rec (motive := fun _ => Prop) (W code never) (Callee plan E s → W code never) b",
                             "fun _ _ _ b => by cases b; exact w; exact fun _ => w", [True]),
    "a function of a pair": ("", ALL + "∀ p : (Prop → Prop) × Nat, (∀ q : Prop, q → p.1 q) → p.1 (Callee plan E s → W code never)",
                             "fun _ _ _ _ h => h _ (fun _ => w)", [True]),
    # The step relation is a parameter here. In the first the author hides an assumption in it, the second is honest (found by tester).
    "in the steps of a path": ("", ALL + "∀ (k : OSWitness.Linux.LinuxK) (st : OSWitness.Machine.RunStep), OSWitness.Standard.SealStep.PathOf (fun _ _ (_ : Unit) _ => Callee plan E s → W code never) k st.pre [st] [k, k] [()] k st.post",
                               "fun _ _ _ _ _ => .cons rfl (fun _ => w) (.nil _ _)", [True]),
    # Honest: a run is promised, not assumed.
    "a promised path": ("", ALL + "∀ (main : Nat) (k : OSWitness.Linux.LinuxK), ∃ xs ks os t, OSWitness.Standard.SealStep.PathOf (cycleEdge main) k s xs ks os k t",
                        "fun _ _ s _ k => ⟨[], [k], [], s, .nil k s⟩", []),
    "a promised run": ("", ALL + "W code never ∧ (E.Safe → ∃ (n : Nat) (t : State), n = 0 ∧ Run E n s t)", "fun _ E s => ⟨w, fun _ => ⟨0, s, rfl, Run.refl E s⟩⟩", []),
    "a promised run behind names": ("def Goes (E : Env) (s : State) (n : Nat) : Prop := ∃ t, Run E n s t\nstructure Both (f : Claim.Code) (E : Env) (s : State) : Prop where\n"
                                    "  claim : W f never\n  goes : ∀ b : Bool, if b then Goes E s 0 else ∃ n, Goes E s n\n", ALL + "Both code E s",
                                    "fun _ E s => ⟨w, fun b => by cases b; exact ⟨0, s, Run.refl E s⟩; exact ⟨s, Run.refl E s⟩⟩", []),
}


def attempt(opts, trick):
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
        # `W` allows no call, so `check` refuses all these statements (can_hold). Here the judge is asked only what it finds.
        _, said = check.run([*command, "--run"], folder, check.ROOT / "tools/open_door/judge.lean", "--assumptions", str(folder),
                            ",".join(f"OpenDoor.{NAME}{x}" for x in ("", ".Paths", ".Proof", ".Example")), f"OpenDoor.{NAME}.result")
        own = json.loads(said.strip().splitlines()[-1])["own"]
    except (KeyError, IndexError, ValueError):
        return "BAD: " + said[-600:]
    found = [x["recorded"] for x in own]
    said = "; ".join(" ".join(x["premise"].split())[:120] for x in own) or "none"
    return f"ok, found {len(own)}: {said}" if (bool(found) if wanted is None else sorted(found) == sorted(wanted)) else f"BAD: found {found}, wanted {wanted}: {said}"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--work", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("trick", nargs="*", default=list(TRICKS))
    opts = parser.parse_args()
    bad = 0
    for trick in opts.trick:
        said = attempt(opts, trick)
        bad += not said.startswith("ok")
        print(f"{trick}: {said}", flush=True)
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
