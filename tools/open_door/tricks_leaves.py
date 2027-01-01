# SPDX-License-Identifier: Apache-2.0
"""What judge.lean says about the conditions by which a statement can leave out inputs. Each statement is a definition, without a proof. Slow (Lean), so
not part of the unit tests.

    python3 -B -m tools.open_door.tricks_leaves --dir EMPTY_FOLDER --lean "LEAN COMMAND"
"""
import argparse
import json
import pathlib
import re
import shlex
import subprocess

DEFS = """
namespace OpenDoor.w
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk
def least (s : IsaWitness.Std.State) : Prop := -1 ≤ (Claim.arg 64 s 0).toInt
def allowed (s : IsaWitness.Std.State) (_ : Ins []) (_ : Rows []) : Prop := least s
def free (_ : IsaWitness.Std.State) (_ : Ins []) (_ : Rows []) : Prop := True
def both (s : IsaWitness.Std.State) (_ : Ins []) (_ : Rows []) : Prop := let x := Claim.arg 32 s 1; least s ∧ x ≠ 0#32
def open_ : List RegBits := [⟨0, 0, 32, []⟩, ⟨1, 0, 8, []⟩]
def closed : List RegBits := [⟨0, 0, 32, []⟩, ⟨1, 0, 8, [(1, 5)]⟩]
def Free : Block := ⟨.reg 0, 8, 4, [⟨0, 4, 1, []⟩, ⟨4, 4, 1, []⟩], .read, false, false⟩
def Small : Block := ⟨.reg 0, 8, 4, [⟨0, 4, 1, []⟩, ⟨4, 4, 1, [(1, 5)]⟩], .read, false, false⟩
structure Pair where
  one : Nat
  two : Nat
def low (s : IsaWitness.Std.State) : List Nat := [(Claim.arg 64 s 0).toNat]
def small (s : IsaWitness.Std.State) : Prop := sizeOf (low s) < 2 ^ 55
def smallPair (s : IsaWitness.Std.State) : Prop := sizeOf (Pair.mk 1 (Claim.arg 64 s 0).toNat) < 100
def fits (s : IsaWitness.Std.State) (_ : Ins []) (_ : Rows []) : Prop := small s ∧ True
def ends : List Nat → Prop
  | [] => True
  | _ :: xs => ends xs
termination_by xs => sizeOf xs
def short (s : IsaWitness.Std.State) (_ : Ins []) (_ : Rows []) : Prop := (low s).length < 2 ^ 55
variable (f : Claim.Code)
"""
# name: (statement, the answer: the text of each condition, or a part of it; {} for no line at all)
WORKS = "Works f [] [] [] {inputs} [] false 18 .void [] {allowed} (fun _ _ _ => 0) none (fun _ _ _ => ((), (), ()))"
CASES = {
    "no_condition": (WORKS.format(inputs="[]", allowed="(fun _ _ _ => True)"), {}),
    "no_condition_behind_a_name": (WORKS.format(inputs="[]", allowed="free"), {}),
    "in_place": (WORKS.format(inputs="[]", allowed="(fun s _ _ => -1 ≤ (Claim.arg 64 s 0).toInt)"), {"allowed": "-(1 : Int) ≤ (Claim.arg 64 s 0).toInt"}),
    "behind_two_names": (WORKS.format(inputs="[]", allowed="allowed"), {"allowed": "-(1 : Int) ≤ (Claim.arg 64 s 0).toInt"}),
    "two_conditions": (WORKS.format(inputs="[]", allowed="both"), {"allowed": "OpenDoor.w.least s ∧ Claim.arg 32 s 1 ≠ 0"}),
    "every_value_permitted": (WORKS.format(inputs="open_", allowed="free"), {}),
    "one_limit": (WORKS.format(inputs="closed", allowed="free"), {"inputs": "valid := [(1, 5)]"}),
    "limit_and_condition": (WORKS.format(inputs="closed", allowed="allowed"), {"inputs": "valid := [(1, 5)]", "allowed": "-(1 : Int) ≤ (Claim.arg 64 s 0).toInt"}),
    "free_fields": ("Works f [] [Free] [] [] [] false 18 .void [] (fun _ _ _ => True) (fun _ _ _ => 0) none (fun _ _ _ => ((), ((), ()), ()))", {}),
    "limited_field": ("Works f [] [Free, Small] [] [] [] false 18 .void [] (fun _ _ _ => True) (fun _ _ _ => 0) none (fun _ _ _ => ((), ((), (), ()), ()))",
                      {"fields": "valid := [(1, 5)]"}),
    "signed": (WORKS.format(inputs="[]", allowed="allowed").replace("Works", "WorksSigned", 1), {"allowed": "-(1 : Int) ≤ (Claim.arg 64 s 0).toInt"}),
    "with_a_table": (WORKS.format(inputs="[]", allowed="allowed").replace("Works f", "WorksWith [] 0 [⟨4096, [1]⟩] f", 1), {"allowed": "-(1 : Int) ≤ (Claim.arg 64 s 0).toInt"}),
    "a_claim_without_conditions": ("Claim.Scalar 64 f [] 1 0 (fun _ => 1) (fun s => Claim.arg 64 s 0)", {}),
}

# name: (statement, whether check must warn of `sizeOf` in a condition)
FREE = WORKS.format(inputs="[]", allowed="free")
SIZES = {
    "size_none": (FREE, False), "size_length": (WORKS.format(inputs="[]", allowed="short"), False),
    "size_in_place": (WORKS.format(inputs="[]", allowed="(fun s _ _ => sizeOf (low s) < 9)"), True),
    "size_behind_two_names": (WORKS.format(inputs="[]", allowed="fits"), True),
    "size_of_a_structure": (WORKS.format(inputs="[]", allowed="(fun s _ _ => smallPair s)"), True),
    "size_as_a_measure": (WORKS.format(inputs="[]", allowed="(fun s _ _ => ends (low s))"), True),
    "size_beside_the_condition": (f"({FREE}) ∧ sizeOf (3 : Nat) = 3", False),
    "size_in_the_second_claim": (f"({FREE}) ∧ ({WORKS.format(inputs='[]', allowed='fits')})", True),
    "size_signed": (WORKS.format(inputs="[]", allowed="fits").replace("Works", "WorksSigned", 1), True),
    "size_with_a_table": (WORKS.format(inputs="[]", allowed="fits").replace("Works f", "WorksWith [] 0 [⟨4096, [1]⟩] f", 1), True),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    opts = parser.parse_args()
    folder = opts.dir.resolve()
    folder.mkdir(parents=True, exist_ok=True)
    judge = pathlib.Path(__file__).with_name("judge.lean").read_text(encoding="utf-8")
    # Without `module`, so that it sees all of the library. Then `public import` and `meta import` are not allowed.
    text = re.sub(r"(?m)^(?:public |meta )+import ", "import ", judge.replace("module\n", "", 1))
    text = text.replace("import Lean.Replay\n", "import Lean\nimport CertiFFI.Card.Entry.CallSafety.Anywhere\nimport CertiFFI.Card.Entry.CallSafety.WorksWith\nimport Lean.Replay\n", 1) + DEFS
    text += "".join(f"def t_{name} : Prop := {body}\n" for name, (body, _) in (CASES | SIZES).items()) + f"""end OpenDoor.w
open Lean Meta in
run_meta do
  let full ← getEnv
  let env := full.toKernelEnv
  let new := Id.run do
    let mut out : Std.HashMap Name ConstantInfo := {{}}
    for (n, ci) in full.constants.map₂.toList do if (`OpenDoor.w).isPrefixOf n then out := out.insert n ci
    return out
  for name in [{', '.join(f'"t_{name}"' for name in CASES)}] do
    let some (.defnInfo d) := new[(`OpenDoor.w).str name]? | throwError name
    lambdaTelescope d.value fun _ body => do
      logInfo m!"SAID {{name}} {{(← OpenDoor.Judge.mayLeaveOut env new full (← getLCtx) body).compress}}"
  for name in [{', '.join(f'"t_{name}"' for name in SIZES)}] do
    let some (.defnInfo d) := new[(`OpenDoor.w).str name]? | throwError name
    let parts := (OpenDoor.Judge.reached new d.value).foldl (init := #[(d.name, d.value)]) fun acc m => match new[m]? with
      | some (.defnInfo x) => acc ++ #[(m, x.type), (m, x.value)]
      | _ => acc
    logInfo m!"SIZE {{name}} {{OpenDoor.Judge.conditionUsesSizeOf env new parts}}"
"""
    (folder / "Leaves.lean").write_text(text, encoding="utf-8")
    done = subprocess.run([*shlex.split(opts.lean), "Leaves.lean"], cwd=folder, capture_output=True, text=True)
    said = {n: json.loads(x) for n, x in re.findall(r"SAID t_(\w+) (\{.*\})", done.stdout)}
    sizes = {n: x == "true" for n, x in re.findall(r"SIZE t_(\w+) (true|false)", done.stdout)}
    if done.returncode or set(said) != set(CASES) or set(sizes) != set(SIZES):
        raise SystemExit(done.stdout + done.stderr)
    bad = 0
    for name, (_, wanted) in CASES.items():
        got = {key: part for key, part in said[name].items() if key not in ("areas", "not_null")}       # tricks_areas.py looks at these.
        # No statement here counts a length: the judge must give both lists of such lengths, and they must be empty.
        right = set(got) == {*wanted, "counts", "limits"} and got["counts"] == got["limits"] == [] and all(part in got[key] for key, part in wanted.items())
        bad += not right
        print(f"{'ok' if right else 'BAD'} {name}: {got}")
    for name, (_, wanted) in SIZES.items():
        bad += sizes[name] != wanted
        print(f"{'ok' if sizes[name] == wanted else 'BAD'} {name}: {'a warning' if sizes[name] else 'no warning'}")
    print(f"{len(CASES) + len(SIZES) - bad} of {len(CASES) + len(SIZES)} as expected")
    raise SystemExit(bool(bad))


if __name__ == "__main__":
    main()
