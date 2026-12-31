# SPDX-License-Identifier: Apache-2.0
"""Statements that name registers. judge.lean must refuse a claim of the library with `kept` above 18, with a result register above x30, with a result of 0 bits or with bits above the 64 of a register, however the author writes the
number, and say which results stand in x2 to x30. Slow (Lean), so not part of the unit tests.

    python3 -B -m tools.open_door.tricks_registers --work NEW --lean COMMAND

COMMAND as for tricks.py. The statements are only propositions: nothing is proved about them, and they say nothing about a program. The judge is asked only its question
`--registers` about each `NAME.statement`. Its table of all claims is held against CLAIMS: a new claim, or one with new names for its numbers, must be written there by
somebody who has looked where it takes `kept` and its results.
"""
import argparse
import json
import pathlib
import sys

from tools.open_door import check, tricks_common

# Of each claim of the library about a code, and of each part of claims that takes `kept` ("no claim"): `kept` and what names its result registers | its other numbers. Those are sizes, limits, addresses and registers of arguments.
CLAIMS = {
    "Array": "kept result | size ptr bound bits", "ArrayCalls": "kept result | size ptr bound bits frame", "ArrayCalls.Satisfiable": " | size ptr bound frame",
    "ArrayLoop": "kept result | size ptr bound", "Called": " | ", "Calls": "kept result | bits frame", "Calls.Satisfiable": " | frame", "Exact": "result | ",
    "Fills": "no claim: kept | size ptr n steps", "Frame": "kept result | bits frame", "FrameSigned": "kept result | bits frame", "Guarded": "kept result | bits frame",
    "InPlace": "kept | count ptr steps", "Kept": "no claim: kept | ", "Memory.Certified": "kept answer results | maxStack",
    "Memory.CertifiedGuarded": "kept answer results | slot maxStack", "Memory.CertifiedVars": "kept answer results | maxStack",
    "Memory.CertifiedVector": "kept answer results | maxStack", "Memory.CertifiedWith": "kept answer results | maxStack", "Memory.Chained": "kept answer node results | ",
    "Memory.EndsWith": "no claim: kept answer results | ", "Memory.EveryRun": "kept answer results | ", "Memory.EveryRunVector": "kept answer results | ",
    "Memory.KeptAbi": "no claim: kept | ", "Memory.Satisfiable": " | maxStack", "Memory.SatisfiableGuarded": " | slot maxStack", "Memory.SatisfiableVars": " | maxStack",
    "Memory.SatisfiableVector": " | maxStack", "Memory.SatisfiableWith": " | maxStack", "Memory.ShapeCertified": "kept answer node results | ",
    "Memory.ShapeSatisfiable": " | ", "Memory.Shaped": "kept answer node results | ", "Memory.SmallWith": " | ", "Memory.WhenInterrupted": "kept answer results | ",
    "Memory.Works": "kept answer results | ", "Memory.WorksGuarded": "kept answer results | slot", "Memory.WorksSigned": "kept answer results | ",
    "Memory.WorksVars": "kept answer results | ", "Memory.WorksVector": "kept answer results | ", "Memory.WorksWith": "kept answer results | ",
    "NumberLoop": "kept result | ", "Overlap": "kept | ptr src bound", "ReadsBlocks": "kept result | bits", "ReadsBlocks.Satisfiable": " | ",
    "Records": "kept result | size align ptr bound", "Scalar": "kept result | bits", "Scalar.Satisfiable": " | ", "Search": "kept result | size ptr bound",
    "SearchTwo": "kept result | size ptr bound size' ptr'", "Tables": "kept result | bits steps", "Through.CertifiedBehind": "kept answer results | maxStack",
    "Through.Witnessed": " | k maxStack", "Through.WorksBehind": "kept answer results | ", "TwoArrays": "kept result | size ptr bound size' ptr' bits",
    "Updates": "kept | size ptr bound", "Writes": "kept | size ptr bound",
}
HEAD = """import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.ArrayCalls
import CertiFFI.Card.Entry.CallSafety.ShapeCertified
import CertiFFI.Card.Entry.CallSafety.StructClaim
import CertiFFI.Card.Entry.CallSafety.ThroughClaim
import CertiFFI.Card.Entry.CallSafety.WorksEnd
import CertiFFI.Card.Entry.CallSafety.WorksVectorEnd
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
noncomputable section
"""
NOTHING = {"results": [], "kept": [], "unread": []}


def scalar(kept, result):
    return f"Scalar 64 f [] {kept} {result} (fun _ => 1) (fun _ => 0)"


def width(bits, claim="Scalar", more="[] 18 0"):
    return f"∀ steps value, {claim} {bits} f {more} steps value"


def works(kept, answer, results="[]", claim="Works"):
    return f"∀ v, {claim} f [] [] [] [] [] true {kept} {answer} {results} (fun _ _ _ => True) (fun _ _ _ => 0) none v"


def chained(node):
    return f"∀ c b steps value, Chained f [] [] c b [] true 18 .void {node} [] steps value"


def shaped(node, kept=18, claim="Shaped", more="(fun _ _ _ => True)"):
    return f"∀ D steps value, {claim} f [] [] D [] true {kept} .void {node} [] {more} steps value"


def says(body, before=""):
    return f"{before}\ndef statement : Prop := ∀ f : Code, {body}"


BITS = "(.bits 0 0 64)"
TRICKS = {      # name: (what stands in the namespace, a part of the refusal, or what the judge says if it accepts)
    "right": (says(scalar(18, 0)), NOTHING),
    "result_in_x1": (says(scalar(18, 1)), NOTHING),
    "own_name_for_18": (says(scalar("mine", 0), "def mine : Nat := 18"), NOTHING),
    "kept_19": (says(scalar(19, 0)), "with `kept` = 19. "),
    "kept_20": (says(scalar(20, 0)), "with `kept` = 20. "),
    "kept_31": (says(scalar(31, 0)), "with `kept` = 31. "),
    "own_name_for_20": (says(scalar("mine", 0), "def mine : Nat := 20"), "with `kept` = 20 (written as "),
    "a_sum": (says(scalar("(9 + 11)", 0)), "with `kept` = 20 (written as "),
    "result_31": (says(scalar(18, 31)), "its `result` names x31"),
    "result_9": (says(scalar(18, 9)), {"results": [9], "kept": [], "unread": []}),
    "result_30": (says(scalar(18, 30)), {"results": [30], "kept": [], "unread": []}),
    "behind_a_definition": (says("Mine f 20", f"def Mine (f : Code) (k : Nat) : Prop := {scalar('k', 0)}"), "with `kept` = 20. "),
    "behind_a_definition_18": (says("Mine f 18", f"def Mine (f : Code) (k : Nat) : Prop := {scalar('k', 0)}"), NOTHING),
    "a_claim_without_its_last_words": (says("Mine f [] 20 0 (fun _ => 1) (fun _ => 0)", "def Mine := @Scalar 64"), "with `kept` = 20. "),
    "in_a_structure": (says("Mine f", f"structure Mine (f : Code) : Prop where\n  first : True\n  second : {scalar(20, 0)}"), "with `kept` = 20. "),
    "in_a_structure_18": (says("Mine f", f"structure Mine (f : Code) : Prop where\n  first : True\n  second : {scalar(18, 0)}"), NOTHING),
    "in_an_inductive": (says("Mine f 3", f"inductive Mine (f : Code) : Nat → Prop\n  | one : Mine f 0\n  | next (n : Nat) : Mine f n → {scalar(20, 0)} → Mine f (n + 1)"), "with `kept` = 20. "),
    "in_a_pair": (says("(mine f).1", f"def mine (f : Code) : Prop × Nat := ({scalar(20, 0)}, 3)"), "with `kept` = 20. "),
    "behind_and": (says(f"True ∧ {scalar(18, 0)} ∧ {scalar(20, 0)}"), "with `kept` = 20. "),
    "behind_or": (says(f"{scalar(20, 0)} ∨ True"), "with `kept` = 20. "),
    "in_a_premise": (says(f"∀ g : Code, {scalar(20, 0).replace(' f ', ' g ')} → {scalar(18, 0)}"), "with `kept` = 20. "),
    "in_a_let": (says(f"let k := 20; {scalar('k', 0)}"), "with `kept` = 20. "),
    "in_an_if": (says(f"if 1 < 2 then {scalar(20, 0)} else True"), "with `kept` = 20. "),
    "in_a_match": (says(f"match (3 : Nat) with | 0 => True | _ => {scalar(20, 0)}"), "with `kept` = 20. "),
    "marked_head": (says("(no_index (Scalar 64 f [] 20 0 (fun _ => 1))) (fun _ => 0)"), "with `kept` = 20. "),
    "marked_early": (says("(no_index (no_index (Scalar 64 f)) []) 20 0 (fun _ => 1) (fun _ => 0)"), "with `kept` = 20. "),
    "marked_18": (says("(no_index (Scalar 64 f [])) 18 0 (fun _ => 1) (fun _ => 0)"), NOTHING),
    "marked_number": (says(scalar("(no_index 20)", 0)), "with `kept` = 20"),
    "passed_on": (says(f"mine fun k => {scalar('k', 0)}", "def mine (P : Nat → Prop) : Prop := P 20"), "with `kept` = 20. "),
    "in_a_list": (says(f"∀ k ∈ [18, 20], {scalar('k', 0)}"), "its `kept` can't be read as a number here: k. "),
    "any_number": (says(f"∀ k, k ≤ 18 → {scalar('k', 0)}"), "its `kept` can't be read as a number here: k. "),
    "any_result": (says(f"∀ r, r ≤ 1 → {scalar(18, 'r')}"), "its `result` can't be read as a number here: r. "),
    "a_closed_number": (says(scalar("mine", 0), "opaque mine : Nat"), "its `kept` can't be read as a number here: "),
    "bits_0": (says(width(0)), "uses the claim Scalar for a result of 0 bits. "),
    "bits_1": (says(width(1)), NOTHING),
    "bits_own_name_for_0": (says(width("mine"), "def mine : Nat := 0"), "for a result of 0 bits. "),
    "bits_a_difference": (says(width("(8 - 8)")), "for a result of 0 bits. "),
    "bits_0_in_a_premise": (says(f"∀ g : Code, ({width(0).replace(' f ', ' g ')}) → {scalar(18, 0)}"), "for a result of 0 bits. "),
    "bits_any": (says(f"∀ n, {width('n')}"), "its `bits` can't be read as a number here: n. "),
    "bits_0_calls": (says(width(0, "Calls", "[] 18 0 0")), "uses the claim Calls for a result of 0 bits. "),
    "bits_0_frame": (says(width(0, "Frame", "18 0 0")), "uses the claim Frame for a result of 0 bits. "),
    "works": (says(works(18, BITS)), NOTHING),
    "works_void": (says(works(18, ".void")), NOTHING),
    "works_bits_0": (says(works(18, "(.bits 0 0 0)")), "uses the claim Memory.Works for a result of 0 bits (x0 in its `answer`). "),
    "works_both_bits_0": (says(works(18, "(.both (.bits 0 0 64) (.bits 1 0 0))")), "for a result of 0 bits (x1 in its `answer`). "),
    "works_own_answer_bits_0": (says(works(18, "mine"), "def mine : Answer := .bits 0 0 (8 - 8)"), "for a result of 0 bits (x0 in its `answer`). "),
    "works_either_tag_0": (says(works(18, "(.either 0 0 0 [(0, 0)] [(1, 1)] .void .void)")), "for a result of 0 bits (x0 in its `answer`). "),
    "works_either_case_0": (says(works(18, "(.either 0 0 32 [(0, 0)] [(1, 1)] .void (.bits 1 0 0))")), "for a result of 0 bits (x1 in its `answer`). "),
    "works_either": (says(works(18, "(.either 0 0 32 [(0, 0)] [(1, 1)] .void (.bits 1 0 64))")), NOTHING),
    "works_upper_half": (says(works(18, "(.bits 0 32 32)")), NOTHING),
    "works_above": (says(works(18, "(.bits 0 64 32)")), "its `answer` names bits 64 to 95 of x0. "),
    "works_partly_above": (says(works(18, "(.both (.bits 0 0 64) (.bits 1 33 32))")), "its `answer` names bits 33 to 64 of x1. "),
    "works_tag_above": (says(works(18, "(.either 0 64 8 [(0, 0)] [(1, 1)] .void .void)")), "its `answer` names bits 64 to 71 of x0. "),
    "works_second_result_above": (says(works(18, BITS, "[⟨0, 0, 64, []⟩, ⟨1, 64, 8, []⟩]")), "its `results` names bits 64 to 71 of x1. "),
    "works_second_result_bits_0": (says(works(18, BITS, "[⟨0, 0, 64, []⟩, ⟨1, 0, 0, []⟩]")), "for a result of 0 bits (x1 in its `results`). "),
    "works_any_width": (says(f"∀ n, {works(18, '(.bits 0 0 n)')}"), "its `answer` can't be read as a number here: "),
    "vector_bits_0": (says(works(18, "(.bits 0 0 0)", claim="WorksVector")), "uses the claim Memory.WorksVector for a result of 0 bits (x0 in its `answer`). "),
    "chained_bits_0": (says(chained("none").replace(" .void ", " (.bits 0 0 0) ")), "uses the claim Memory.Chained for a result of 0 bits (x0 in its `answer`). "),
    "works_kept_20": (says(works(20, BITS)), "uses the claim Memory.Works with `kept` = 20. "),
    "vector_kept_20": (says(works(20, BITS, claim="WorksVector")), "uses the claim Memory.WorksVector with `kept` = 20. "),
    "works_answer_31": (says(works(18, "(.bits 31 0 64)")), "its `answer` names x31"),
    "works_answer_9": (says(works(18, "(.bits 9 0 64)")), {"results": [9], "kept": [], "unread": []}),
    "works_wide": (says(works(18, "(.wide 0 1)")), NOTHING),
    "works_wide_31": (says(works(18, "(.wide 0 31)")), "its `answer` names x31"),
    "works_both": (says(works(18, "(.both (.bits 0 0 64) (.bits 8 0 64))")), {"results": [8], "kept": [], "unread": []}),
    "works_both_31": (says(works(18, "(.both (.bits 0 0 64) (.bits 31 0 64))")), "its `answer` names x31"),
    "works_same_pointer": (says(works(18, "(.input 3 0)")), NOTHING),
    "works_second_result_31": (says(works(18, BITS, "[⟨0, 0, 64, []⟩, ⟨31, 0, 64, []⟩]")), "its `results` names x31"),
    "works_second_result_9": (says(works(18, BITS, "[⟨0, 0, 64, []⟩, ⟨9, 0, 64, []⟩]")), {"results": [9], "kept": [], "unread": []}),
    "works_own_list": (says(works(18, BITS, "mine"), "def mine : List RegBits := (List.range 3).map fun r => ⟨r + 29, 0, 64, []⟩"), "its `results` names x31"),
    "works_any_list": (says(f"∀ l : List RegBits, {works(18, BITS, 'l')}"), "its `results` can't be read as a number here: l. "),
    "a_node": (says(chained("(some 0)")), NOTHING),
    "no_node": (says(chained("none")), NOTHING),
    "node_31": (says(chained("(some 31)")), "its `node` names x31"),
    "node_9": (says(chained("(some 9)")), {"results": [9], "kept": [], "unread": []}),
    "any_node": (says(f"∀ n, {chained('n')}"), "its `node` can't be read as a number here: n. "),
    "shaped_node": (says(shaped("(some (1, 0, 0))")), NOTHING),
    "shaped_no_node": (says(shaped("none")), NOTHING),
    "shaped_node_31": (says(shaped("(some (31, 0, 0))")), "its `node` names x31"),
    "shaped_node_9": (says(shaped("(some (9, 2, 16))")), {"results": [9], "kept": [], "unread": []}),
    "shaped_any_node": (says(f"∀ n, {shaped('n')}"), "its `node` can't be read as a number here: n. "),
    "shaped_any_register": (says(f"∀ r, {shaped('(some (r, 0, 0))')}"), "its `node` can't be read as a number here: "),
    "shaped_kept_20": (says(shaped("none", kept=20)), "uses the claim Memory.Shaped with `kept` = 20. "),
    "certified_node_9": (says(shaped("(some (9, 0, 0))", claim="ShapeCertified", more="[] [] [] (fun _ _ _ => True)")), {"results": [9], "kept": [], "unread": []}),
    "certified_node_31": (says(shaped("(some (31, 0, 0))", claim="ShapeCertified", more="[] [] [] (fun _ _ _ => True)")), "its `node` names x31"),
    "own_words_19": (says("∀ s g, Kept 19 s g"), NOTHING),
    "own_words_20": (says("∀ s g, Kept 20 s g"), {"results": [], "kept": [20], "unread": []}),
    "own_words_abi_22": (says("∀ s g, KeptAbi true 22 s g"), {"results": [], "kept": [22], "unread": []}),
    "own_words_fills_20": (says("∀ plan E s scope out, Fills plan E s scope 4 0 false 20 1 1 out"), {"results": [], "kept": [20], "unread": []}),
    "own_words_fills_18": (says("∀ plan E s scope out, Fills plan E s scope 4 0 false 18 1 1 out"), NOTHING),
    "own_words_any": (says("∀ s g k, Kept k s g"), {"results": [], "kept": [], "unread": ["k"]}),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--work", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    opts = parser.parse_args()
    folder = opts.work.resolve()
    folder.mkdir(parents=True)
    command = opts.lean.replace("{dir}", str(folder)).split()
    file = folder / "Registers.lean"
    file.write_text(HEAD + "".join(f"\nnamespace {n}\n{text.strip()}\nend {n}\n" for n, (text, _) in TRICKS.items()), encoding="utf-8")
    _, said = check.run(command, folder, file, "-o", str(file.with_suffix(".olean")))
    if not file.with_suffix(".olean").is_file():
        print(f"NOT TRIED: {file.name} does not compile: {said[:3000]}")
        return 1
    status, said = tricks_common.ask(command, folder, "--registers", ["Registers"], *TRICKS)
    try:
        found = json.loads(said.strip().splitlines()[-1])
        claims, answers = found["claims"], {n: found["answers"][n] for n in TRICKS}
    except (ValueError, IndexError, KeyError, TypeError):
        print(f"NOT TRIED: the judge ended with {status}: {said[:3000]}")
        return 1
    bad = 0
    for name, (_, wanted) in TRICKS.items():
        fine = isinstance(answers[name], str) and wanted in answers[name] if isinstance(wanted, str) else answers[name] == wanted
        bad += not fine
        print(f"{name}: {'ok' if fine else 'BAD'}, {answers[name]}")
    for name in sorted({*claims, *CLAIMS}):
        if claims.get(name) != CLAIMS.get(name):
            bad += 1
            print(f"the claim {name}: BAD, the judge finds {claims.get(name, 'no such claim')}, written here is {CLAIMS.get(name, 'nothing')}. Look where it takes `kept` and its results")
    print(f"END: {len(TRICKS)} statements, {len(claims)} claims, {bad} BAD")
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
