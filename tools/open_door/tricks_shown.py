# SPDX-License-Identifier: Apache-2.0
"""Trials for how `check` prints a definition of the author's: whole, or refused. Lean can leave out a part without a word, and the reader of a statement must get all of it.
None is proved: the same function of judge.lean prints each definition that prints it for `check`.

    python3 -B -m tools.open_door.tricks_shown --dir NEW --lean "COMMAND {dir}"

NEW is a folder that does not exist yet. COMMAND is as for `check`."""
import argparse
import json
import pathlib
import re
import subprocess
import sys
import tempfile

from . import check

NUMBERS = ", ".join(map(str, range(6000)))


def deep(n):
    """A condition on `n` behind n others, each in brackets of its own."""
    return "(" * n + "n < 5" + " ∨ n = 7)" * n


REFUSED = "REFUSED {} can't be printed whole ({}), and a statement that nobody can read whole gets no verdict. Cut it into smaller definitions, each with a name of its own"
# name: (its type and value, what must be printed: the whole text, or a pattern that it must have; how often `⋯` may stand in it)
TRIALS = {
    "deep60": (f"(n : Nat) : Prop := {deep(60)}", re.compile(r"\(n < 5 ∨ n = 7\)"), 0),                   # Lean leaves out what is nested deeper than 50.
    "deep300": (f"(n : Nat) : Prop := {deep(300)}", re.compile(r"\(n < 5 ∨ n = 7\)"), 0),
    "deep2000": (f"(n : Nat) : Prop := {deep(2000)}", REFUSED.format("OpenDoor.shown.deep2000", "it is nested too deep"), 0),
    "long": (f"(n : Nat) : Prop := (n :: [{NUMBERS}]).length = 6001 ∧ n < 5", re.compile(r"6001 ∧ n < 5$"), 0),      # Lean leaves out what comes after 5,000 parts.
    "too_long": ("(n : Nat) : Nat := (by doubled : Nat)", REFUSED.format("OpenDoor.shown.too_long", "it is too long"), 0),
    "part_of_result": ("(g : Two) (x : BitVec 64) : BitVec 64 := (g x).1", "fun g x => (g x).fst", 0),      # The type of `g x` stands behind a name of the author's.
    "two_names": ("(g : Nat → Pair) : BitVec 64 := Prod.fst (α := BitVec 64) (β := BitVec 64) (g 1)", "fun g => (g 1).fst", 0),
    "whole_result": ("(g : Two) (x : BitVec 64) : BitVec 64 × BitVec 64 := g x", "fun g x => g x", 0),
    "part_of_own": ("(f : Nat → Own) : Nat := (f 1).pair.1 + (f 1).low", "fun f => (f 1).pair.fst + (f 1).low", 0),
    "own_defaults": (": Own := {}", "OpenDoor.shown.Own.mk 5 (3, 4)", 0),
    # An argument in {}, ⦃⦄ or [] is left out by Lean where it sees the brackets, and 7 is such an argument here. `Hides` is a name of the author's for `{n : Nat} → Nat → Prop`.
    "hidden_const": ("(m : Nat) : Prop := @hides 7 m", "fun m => @OpenDoor.shown.hides 7 m", 0),
    "hidden_var": ("(g : Hides) (m : Nat) : Prop := @g 7 m", "fun g m => @g 7 m", 0),
    "hidden_plain": ("(g : {n : Nat} → Nat → Prop) (m : Nat) : Prop := @g 7 m", "fun g m => @g 7 m", 0),
    "hidden_bound": (": Prop := ∀ (g : Hides) (m : Nat), @g 7 m", "∀ (g : OpenDoor.shown.Hides) (m : Nat), @g 7 m", 0),
    "hidden_plain_strict": ("(g : ⦃n : Nat⦄ → Nat → Prop) (m : Nat) : Prop := @g 7 m", "fun g m => @g 7 m", 0),
    "hidden_plain_instance": ("(g : [Inhabited Nat] → Nat → Prop) (m : Nat) : Prop := @g ⟨7⟩ m", re.compile(r"@g .*7.* m$"), 0),
    "hidden_strict": ("(g : HidesStrict) (m : Nat) : Prop := @g 7 m", "fun g m => @g 7 m", 0),
    "hidden_instance": ("(g : HidesInstance) (m : Nat) : Prop := @g ⟨7⟩ m", re.compile(r"@g .*7.* m$"), 0),
    "hidden_field": ("(h : Holder) (m : Nat) : Prop := @Holder.named h 7 m", re.compile(r"named.* 7 m$"), 0),
    "hidden_field_plain": ("(h : Holder) (m : Nat) : Prop := @Holder.plain h 7 m", re.compile(r"7 m$"), 0),
    "hidden_result": ("(b : Bool) (m : Nat) : Prop := chosen b (n := 7) m", re.compile(r"chosen b 7 m$"), 0),
    "hidden_pair": ("(p : Hides × Nat) (m : Nat) : Prop := put% (fun (k : Hides) => @k 7 m) (@Prod.fst Hides Nat p)", re.compile(r"p.* 7 m$"), 0),      # The head is a function of the library's, and the brackets come from the author.
    "hidden_id": ("(g : Hides) (m : Nat) : Prop := put% (fun (k : Hides) => @k 7 m) (@id Hides @g)", re.compile(r"g 7 m$"), 0),
    "hidden_default": ("(g : HasDefault) : Prop := g 7", "fun g => g 7", 0),
    # The same with functions of Lean's: nothing else that is printed says 9, or says it in another place.
    "unsaid_size": ("(i : Fin 5) : Nat := (-(Fin.castLE (m := 9) (by decide) i)).val", re.compile(r"Fin.val 9"), 1),
    "unsaid_mk": ("(n : Nat) : Prop := n = (-(⟨1, by decide⟩ : Fin 9)).val", re.compile(r"Fin.val 9"), 1),
    "unsaid_type": ("(n : Nat) : Prop := n = (default : Fin 9).val", re.compile(r"Fin.val 9"), 0),
    "unsaid_sum": ("(n : Nat) : Prop := n = (-([] : List (Fin 9)).sum).val", re.compile(r"List.sum \(Fin 9\)"), 0),
    "unsaid_none": ("(n : Nat) : Prop := (none : Option (Fin 9)).isSome = (n == 1)", re.compile(r"Option.isSome \(Fin 9\)"), 0),
    "unsaid_equal": (": Prop := ([] : List (Fin 9)) = []", "@Eq (List (Fin 9)) [] []", 0),
    "unsaid_passed": (": Prop := @List.length Empty = fun _ => 0", re.compile(r"@?List.length Empty|List Empty"), 0),
    "unsaid_to_own": (": Prop := takes (List Empty) (@List.length Empty)", re.compile(r"Empty"), 0),
    "unsaid_to_own_sized": (": Prop := takes (Fin 5) (fun i => (Fin.castLE (m := 9) (by decide) i).rev.val)", re.compile(r"Fin.val 9"), 1),
    "unsaid_in_fun": ("(xs : List Nat) : Prop := (xs.map fun _ => (none : Option (Fin 9))).length = 3", re.compile(r"\(Fin 9\)"), 0),
    "unsaid_in_let": ("(n : Nat) : Prop := let x := (none : Option (Fin 9)); x.isSome = (n == 1)", re.compile(r"@none \(Fin 9\)"), 0),
    "unsaid_fun": ("(n : Nat) : Prop := (fun x : Fin 9 => x.val = n) = (fun _ => True)", "fun n => (fun (x : Fin 9) => ↑x = n) = fun (x : Fin 9) => True", 0),
    "unsaid_funs": ("(n : Nat) : Prop := (fun (x : Fin 9) (y : Fin 8) => x.val + y.val = n) = (fun _ _ => True)", re.compile(r"\(x : Fin 9\) \(y : Fin 8\) => ↑x"), 0),
    "unsaid_let": ("(n : Nat) : Prop := let f := fun x : Fin 9 => x.val; ∃ y, f y = n", re.compile(r"fun \(x : Fin 9\) => ↑x"), 0),
    "unsaid_vector": ("(xs : List Nat) (h : xs.length = 9) : Nat := (Vector.mk (n := 9) xs.toArray (by simpa using h)).size", re.compile(r"Vector.size Nat 9 "), 1),
    "unsaid_vector_of": ("(f : Nat → Array Nat) (h : (f 1).size = 9) : Nat := (Vector.mk (n := 9) (f 1) h).size", re.compile(r"Vector.size Nat 9 "), 0),
    "unsaid_no_vector": ("(n : Nat) : Prop := n = (-(#v[] : Vector (Fin 9) 0).sum).val", re.compile(r"Vector.sum \(Fin 9\)"), 0),
    "alone_fun": ("(x : Fin 9) : Nat := x.val", "fun (x : Fin 9) => ↑x", 0),      # Printed as a part, without its type.
    "alone_none": (": Option (Fin 9) := none", "@none (Fin 9)", 0),
    "said_vector": ("(y : Nat) : Vector Nat 2 × Nat := (#v[y, 1], 3)", "fun y => (#v[y, 1], 3)", 0),
    "said_mk": (": Fin 9 × Nat := (⟨1, by decide⟩, 3)", re.compile(r"^\(⟨1, .*⟩, 3\)$"), 1),
    "said_none": ("(x : Option (Fin 9)) : Prop := x = none", "fun x => x = none", 0),
    "said_size": ("(x : BitVec 9) : Nat := x.toNat", "fun x => x.toNat", 0),
    "said_type": ("(x : Nat) : List Nat := [x + 1]", "fun x => [x + 1]", 0),
    "pasted_var": ("(g : Hides) (m : Nat) : Prop := @g 7 m", "fun g m => @g 7 m", 0),      # The text that `check` offers to an author must compile.
    "pasted_plain": ("(g : {n : Nat} → Nat → Prop) (m : Nat) : Prop := @g 7 m", "fun g m => @g 7 m", 0),
    "pasted_exists": ("(g : Nat → Prop) : Prop := ∃ _ : Unit, g 7", re.compile(r"^fun g => ∃ \(\w+ : Unit\), g 7$"), 0),
    "open_result": ("(R : Kept) : Prop := ∃ y, R.val y", re.compile(r"^fun R => ∃ \(?y.*, .*R.* y$"), 0),
    # Two variables must not get one name: the body uses the second.
    "names_fun": ("(n : Nat) : Prop := (fun (_ _ : Nat) => ‹Nat› = 3) = fun _ _ => n = 3", re.compile(r"\(fun \((\w+) : Nat\) \((?!\1 )(\w+) : Nat\) => \2 = 3\)"), 0),
    "names_all": (": Prop := ∀ (_ _ : Nat), ‹Nat› = 3", re.compile(r"∀ \((\w+)(?: : Nat\) \(| )(?!\1 )(\w+) : Nat\), \2 = 3$"), 0),
    "names_head": ("(_ _ : Nat) : Prop := ‹Nat› = 3", re.compile(r"^fun (\w+) (?!\1 )(\w+) => \2 = 3$"), 0),
    # The first is true, the second is false.
    "int_minus": (": Prop := (2 - 3 : Int) < 0", "(2 : Int) - (3 : Int) < (0 : Int)", 0),
    "nat_minus": (": Prop := (2 - 3 : Nat) < 0", "2 - 3 < 0", 0),
    "cast_int": ("(n : Nat) : Prop := (n : Int) - 5 < 0", "fun n => ↑n - (5 : Int) < (0 : Int)", 0),
    "cast_nat": ("(n : Nat) : Prop := (Nat.cast n : Nat) - 5 < 0", re.compile(r"@Nat.cast Nat .*n.* - 5 < 0$"), 0),
    "cast_int_int": ("(i : Int) : Prop := (Int.cast i : Int) < i", re.compile(r"@Int.cast Int .*i.* < i$"), 0),
    # An instance that Lean would not take by itself at that place.
    "instance_var": ("(i : LE Nat) (x y : Nat) : Prop := @LE.le Nat i x y", re.compile(r"LE.le Nat i x y$"), 0),
    "instance_applied": ("(f : Nat → LE Nat) (x y : Nat) : Prop := @LE.le Nat (f 3) x y", re.compile(r"LE.le Nat \(f 3\) x y$"), 0),
    "instance_made": ("(x y : Nat) : Prop := @LE.le Nat (@leOfOrd Nat (Ord.opposite (inferInstanceAs (Ord Nat)))) x y", re.compile(r"opposite"), 0),
    "instance_made_of": ("[o : Ord Nat] (x y : Nat) : Prop := @LE.le Nat (@leOfOrd Nat o.opposite) x y", re.compile(r"opposite"), 0),
    "instance_inside": ("(i : Ord Nat) (x y : Nat) : Prop := @LT.lt Nat (@ltOfOrd Nat i) x y", re.compile(r"ltOfOrd Nat i\b"), 0),
    "instance_number": ("(i : OfNat Nat (nat_lit 3)) (x : Nat) : Prop := x = @OfNat.ofNat Nat (nat_lit 3) i", re.compile(r"OfNat.ofNat Nat 3 i"), 0),
    "instance_not_the_near_one": ("[LE Nat] (x y : Nat) : Prop := @LE.le Nat instLENat x y", re.compile(r"LE.le Nat instLENat x y$"), 0),
    "instance_bracket": ("[LE Nat] (x y : Nat) : Prop := y ≤ x", re.compile(r"^fun \[.*LE Nat\] x y => y ≤ x$"), 0),      # Not the term of `instance_var`: of equal terms the export keeps one.
    # What Lean would take depends on the [ ] around the place: an answer from outside doesn't count inside.
    "near_after": (": Prop := (∀ x y : Nat, x ≤ y) ∨ ∀ [LE Nat] (x y : Nat), @LE.le Nat instLENat x y", re.compile(r"^\(∀ \(x y : Nat\), x ≤ y\) ∨ .*LE.le Nat instLENat x y$"), 0),
    "near_same": (": Prop := 1 ≤ 2 ∧ ∀ [LE Nat], @LE.le Nat instLENat 1 2", re.compile(r"^1 ≤ 2 ∧ .*LE.le Nat instLENat 1 2$"), 0),
    "near_same_later": (": Prop := 1 ≤ 2 ∧ ∀ (z : Nat) [LE Nat], @LE.le Nat instLENat 1 2 ∨ z = 3", re.compile(r"^1 ≤ 2 ∧ .*LE.le Nat instLENat 1 2 ∨ z = 3$"), 0),
    "near_same_fun": (": Prop := 1 ≤ 2 ∧ (fun (z : Nat) [LE Nat] => @LE.le Nat instLENat 1 2) = fun _ _ => True", re.compile(r"^1 ≤ 2 ∧ .*LE.le Nat instLENat 1 2\) = "), 0),
    "near_before": (": Prop := (∀ [LE Nat], @LE.le Nat instLENat 1 2) ∧ 1 ≤ 2", re.compile(r"LE.le Nat instLENat 1 2\) ∧ 1 ≤ 2$"), 0),
    "instance_usual": ("(x y : Nat) : Prop := x ≤ y ∧ x ∣ y", "fun x y => x ≤ y ∧ x ∣ y", 0),
    "instance_usual_sized": ("(x y : BitVec 9) : Prop := x + y < x ∨ x = y &&& x", "fun x y => x + y < x ∨ x = y &&& x", 0),
    "a_proof": (": Fin 300 := ⟨7, Nat.lt_of_le_of_lt (Nat.le_refl 7) (by omega)⟩", re.compile(r"^⟨7, .*⟩$"), 1),      # A proof may be left out.
}
SOURCE = ("import CertiFFI.Card.Entry.CallSafety.JointClaim\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option linter.unusedVariables false\nnamespace OpenDoor.shown\n"
          "abbrev Two := BitVec 64 → BitVec 64 × BitVec 64\ndef Kind := Type\ndef Pair : Kind := BitVec 64 × BitVec 64\n"
          "structure Own where\n  low : Nat := 5\n  pair : Nat × Nat := (3, 4)\n"
          "def Hides := {n : Nat} → Nat → Prop\ndef HidesStrict := ⦃n : Nat⦄ → Nat → Prop\ndef HidesInstance := [Inhabited Nat] → Nat → Prop\ndef HasDefault := (k : Nat := 7) → Prop\n"
          "def hides : Hides := fun {n} m => n = m\ndef chosen (b : Bool) : Hides := fun {n} m => n = m ∧ b = true\n"
          "structure Holder where\n  named : Hides\n  plain : {n : Nat} → Nat → Prop\ndef Test := Nat → Prop\ndef takes (α : Type) (f : α → Nat) : Prop := ∃ x, f x = 1\ndef Kept := {R : Test // ∃ y, R y}\n"
          "open Lean Elab Term in\nelab \"put% \" t:term : term => do\n  let e ← elabTermAndSynthesize t none\n  return e.headBeta\n"
          "open Lean Elab Tactic in\nelab \"doubled\" : tactic => withMainContext do\n  let some n := (← getLCtx).findFromUserName? `n | throwError \"no n\"\n  let mut e := n.toExpr\n"
          "  for _ in [0:25] do e := mkNatAdd e e\n  (← getMainGoal).assign e\n"
          + "".join(f"def {name} {text}\n" for name, (text, *_) in TRIALS.items()) + "end OpenDoor.shown\n")
MAIN = """open Lean OpenDoor.Judge in
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← getBuildDir)
  let dir :: names := args | throw <| .userError "no folder"
  let (library, env, new, _) ← load dir [`OpenDoor.shown] fun m i => s!"{m} imports {i}"
  let full := withNames library env
  for name in names do
    let n := `OpenDoor.shown ++ name.toName
    let some (.defnInfo d) := new[n]? | throw <| .userError s!"no {n}"
    let text ← try shown full d.value (hide := name.startsWith "pasted_") (beside := !name.startsWith "alone_") (what := n.toString) catch why => pure s!"REFUSED {why}"
    IO.println (Json.mkObj [("name", toJson name), ("text", toJson text)]).compress
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    opts = parser.parse_args()
    folder = opts.dir.resolve()
    (folder / "OpenDoor").mkdir(parents=True)
    source = folder / "OpenDoor/shown.lean"
    source.write_text(SOURCE, encoding="utf-8")
    judge, end = check.JUDGE.read_text(encoding="utf-8"), "unsafe def main := OpenDoor.Judge.main"
    if judge.count(end) != 1:
        raise SystemExit("judge.lean ends in another way than this file expects")
    (folder / "reader.lean").write_text(judge.replace(end, MAIN), encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    check.compile_file(command, folder, source)
    with tempfile.TemporaryDirectory() as place:
        check.for_judge(command, folder, ["OpenDoor.shown"], pathlib.Path(place))
        done = subprocess.run([*command, "--run", str(folder / "reader.lean"), place, *TRIALS], capture_output=True, text=True, cwd=folder)
        if done.returncode:
            raise SystemExit((done.stdout + done.stderr)[-3000:])
    found = {x["name"]: x["text"] for x in map(json.loads, (line for line in done.stdout.splitlines() if line.startswith("{")))}      # Lean may print warnings in front.
    bad = 0
    for name, (_, wanted, dots) in TRIALS.items():
        said = found[name]
        flat = " ".join(said.split())       # Lean breaks a long line where it likes.
        right = (said == wanted if isinstance(wanted, str) else bool(wanted.search(flat))) and said.count("⋯") <= dots
        bad += not right
        print(f"{'ok' if right else 'BAD'} {name}: " + (said if len(said) < 400 else f"{said[:150]} ... {said[-150:]}"), flush=True)
    print(f"END: {len(TRIALS)} trials, " + (f"{bad} BAD" if bad else "all as expected"))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
