# SPDX-License-Identifier: Apache-2.0
"""Pass 1 with the author's helpers in a reduction, and with other brackets in a value read from tables.

PASS_ONE_LEAN=file python3 -m unittest walk_gen.safety.test_pass_one writes value goals for `lake env lean file`:
pass 1 closes them for the right models and leaves them open for the wrong ones.
"""
import os
import re
from types import SimpleNamespace
import unittest

from ..compose_cases import listing
from . import matrix, table_lookup, table_spec

HEAD = "abbrev U := BitVec 64\nabbrev U32 := BitVec 32\nlayout Demo from image using AAPCS64\n"
LARGEST = "def model (xs : List U32) : U := (xs.foldl larger 2147483648).setWidth 64"
SPREAD = "def spread (x : U) : U := x ||| x <<< 7 ||| x >>> 3\n"
MIX = "def mix (h x : U) : U := spread x ||| h\ndef model (xs : List U) : U := xs.foldl mix 0"
# The element type, the start, one round of the program on the old value s and the element x, the author's definitions
# and wrong ones.
FOLDS = {
    # The program compares signed words, as `cmp` and `csel ge` do.
    "largest": ("U32", "2147483648",
                "BitVec.setWidth 64 (if (BitVec.setWidth 32 (BitVec.setWidth 64 x)).toInt ≤ (BitVec.setWidth 32 s).toInt "
                "then BitVec.setWidth 32 s else BitVec.setWidth 32 (BitVec.setWidth 64 x))",
                "def larger (m x : U32) : U32 := if m.slt x then x else m\n" + LARGEST,
                ["def larger (m x : U32) : U32 := if x.slt m then x else m\n" + LARGEST,
                 "def larger (m x : U32) : U32 := if m < x then x else m\n" + LARGEST]),
    # One helper uses another one.
    "mixed": ("U", "0", "(s ||| (x >>> 3)) ||| ((x <<< 7) ||| x)", SPREAD + MIX,
              [SPREAD.replace(">>> 3", ">>> 4") + MIX, SPREAD.replace(" ||| x >>> 3", "") + MIX,
               SPREAD + MIX.replace("|||", "^^^")]),
    "minus": ("U32", "0", "BitVec.setWidth 64 x - s",
              "def turn (s : U) (x : U32) : U := x.setWidth 64 - s\ndef model (xs : List U32) : U := xs.foldl turn 0",
              ["def turn (s : U) (x : U32) : U := s - x.setWidth 64\ndef model (xs : List U32) : U := xs.foldl turn 0"]),
}
# A recursive helper stays closed, so this goal stays open and the search ends.
RECURSIVE = ("def grow (x : U) : Nat → U\n  | 0 => x\n  | n + 1 => grow x n + x\n"
             "def step (s x : U) : U := s + grow x x.toNat\ndef model (xs : List U) : U := xs.foldl step 0")
OPS = {"|||": "orr", "^^^": "eorShift", "&&&": "andShift", "+": "addShift", "-": "subShift"}
# The number of words, the operation between the pairs, the one in each pair, and the wrong ones for these two.
TABLES = ((1, "|||", "^^^", None, "+"), (4, "|||", "^^^", "^^^", "|||"), (4, "+", "-", "^^^", "+"), (4, "^^^", "&&&", "|||", "|||"),
          (4, "&&&", "|||", "+", "^^^"), (16, "|||", "^^^", None, "+"))


def fold_text(ty, definitions):
    return (HEAD + f"{definitions}\ncertify Demo.f (xs : roArray {ty} @ x0 length x1) returns x0 frame 0 keeps abi\n"
            "  loop xs.prefix p => model p\n  models model")


def fold_goal(ty, start, round_, definitions):
    """The three equations of a reduction, as the certify line leaves them."""
    tactic = matrix.author(fold_text(ty, definitions), "Test", 1)[0].split("models model\n    by ")[1].strip()
    step = re.sub(r"\bs\b", "(model p)", round_)
    claim = (f"({start} = model []) ∧ (∀ (p : List {ty}) (x : {ty}), {step} = model (p ++ [x])) "
             "∧ (∀ p, model p = model p)")
    return definitions + "\n", claim, f"refine ⟨?_, ?_, ?_⟩\n  all_goals intros\n  {tactic}"


def table_text(n, model):
    return (HEAD + f"def model (a b : List U) : U :=\n  {model}\ncertify Demo.f (a : roTable U @ x0 fixed {n}) "
            f"(b : roTable U @ x1 fixed {n}) returns x0 frame 0 keeps abi\n  models model")


def table_program(n, outer, inner):
    """Combine a[i] with b[i], and join the results in pairs as a compiler does."""
    code, ready = [], []
    for i in range(n):
        rd = 4 + len(ready)
        code += [("ldrU", 1, i, 0, 2), ("ldrU", 1, i, 1, 3), (OPS[inner], 1, 0, 3, 0, 2, rd)]
        ready.append((rd, 1))
        while len(ready) > 1 and ready[-1][1] == ready[-2][1]:
            (rm, k), (rn, m) = ready.pop(), ready.pop()
            code.append((OPS[outer], 1, 0, rm, 0, rn, rn))
            ready.append((rn, k + m))
    return [*code, ("orr", 1, 0, ready[0][0], 0, 31, 0), ("ret", 30)]


def table_models(n, outer, inner, other, wrong):
    """The model with brackets to the left, then wrong ones."""
    terms = [f"(a[{i}]?.getD 0 {inner} b[{i}]?.getD 0)" for i in range(n)]
    *most, last = terms
    models = [terms, [*most, last.replace(inner, wrong)]]
    if n > 1:
        models.append(most)
    if inner == "-":
        models.append([*most, f"(b[{n - 1}]?.getD 0 - a[{n - 1}]?.getD 0)"])
    models = [f" {outer} ".join(m) for m in models]
    return models + ([f"({f' {outer} '.join(most)}) {other} {last}"] if other else [])


def table_goal(n, outer, inner, model):
    text = table_text(n, model)
    fn, abi = SimpleNamespace(rows=tuple(listing(*table_program(n, outer, inner)))), table_spec.interfaces(text)[1]["f"]
    body = table_lookup.reduction(fn, abi, table_lookup.plan(fn, abi))
    shown = body[body.index("def tableValue"):].split("\n\n")[0]
    tactic = matrix.author(text, "Test", 1)[0].split("models model\n    by ")[1].strip()
    return (f"namespace Demo.f\n{shown}\nend Demo.f\ndef model (a b : List U) : U :=\n  {model}\n",
            f"∀ (a b : List U) (la : a.length = {n}) (lb : b.length = {n}), Demo.f.tableValue a b la lb = model a b",
            f"intro a b la lb\n  {tactic}")


def cases():
    """Label, definitions, claim, tactic and whether pass 1 closes the claim."""
    for name, (ty, start, round_, right, wrong) in FOLDS.items():
        for k, definitions in enumerate([right, *wrong]):
            yield (f"{name}{k}", *fold_goal(ty, start, round_, definitions), k == 0)
    yield ("recursive", *fold_goal("U", "0", "s + x", RECURSIVE), False)
    for t, (n, outer, inner, other, wrong) in enumerate(TABLES):
        for k, model in enumerate(table_models(n, outer, inner, other, wrong)):
            yield (f"table{t}_{k}", *table_goal(n, outer, inner, model), k == 0)


def goals():
    text = ["import CertiFFI.Card.Entry.CallSafety.LoopScalar", "import CertiFFI.Card.Entry.CallSafety.BranchValue",
            "import CertiFFI.Card.Entry.CallSafety.Table", "set_option linter.all false",
            "abbrev U := BitVec 64", "abbrev U32 := BitVec 32", ""]
    for label, definitions, claim, tactic, accepted in cases():
        inner = tactic.replace("\n", "\n  ")
        proof = (f"example : {claim} := by\n  {tactic}\n" if accepted else
                 f"example : True := by\n  fail_if_success (have : {claim} := by (\n    {inner}))\n  trivial\n")
        # Pass 1 names a helper as `_root_.larger`, so the definitions cannot stand in a namespace of their own.
        text.append(re.sub(r"(?<![\w'?])(Demo\.f|model|larger|spread|mix|turn|grow|step)(?![\w'])", rf"\1_{label}",
                           definitions + proof))
    return "\n".join(text)


class PassOneTests(unittest.TestCase):
    def test_helpers_in_reductions(self):
        ty, *_, definitions, _ = FOLDS["mixed"]
        text = fold_text(ty, definitions)
        first, helped, full, full_helped, shown = author(text).split("| rfl | ((try simp [model, ")[1].split(" | ((try simp [model, ") + [
            author(text).split(f"{matrix.FULL}) | ")[-1]]
        self.assertTrue(first.startswith("List.foldl_append"))
        # The author's own definitions by their full names, only after the attempt without them.
        self.assertTrue(helped.startswith("_root_.spread, _root_.mix, List.foldl_append"))
        # The same two once more with a full rfl, after both.
        self.assertEqual([matrix.CASES in s for s in (first, helped, full, full_helped)], [True, True, False, False])
        self.assertEqual([matrix.FULL in s for s in (first, helped, full, full_helped)], [False, False, True, True])
        self.assertEqual((full.split("]")[0], full_helped.split("]")[0]), (first.split("]")[0], helped.split("]")[0]))
        # The goal that the author sees does not depend on them.
        self.assertEqual(shown, "simp [model, List.foldl_append, BitVec.xor_comm, BitVec.add_comm, BitVec.mul_comm]\n")
        self.assertNotIn("_root_", matrix.author(text, "Test", 1, short=True)[0])

    def test_only_the_helpers_of_the_model_are_unfolded(self):
        ty, *_, definitions, _ = FOLDS["mixed"]
        for change, names in (
                ("def unused (x : U) : U := x\n" + definitions, ["spread", "mix"]),
                (definitions.replace("def mix", "theorem same (x : U) : spread x = spread x := rfl\ndef mix"), ["spread", "mix"]),
                ("namespace A\nend A\n" + definitions, []),
                ("section\nend\n" + definitions, []),
                (RECURSIVE, ["step"]),
                ("def model (xs : List U) : U := xs.foldl BitVec.add 0", [])):
            with self.subTest(names=names, change=change[:20]):
                self.assertEqual(re.findall(r"_root_\.(\w+)", author(fold_text(ty, change))), names * 2)

    def test_an_index_that_the_load_extends(self):
        """UXTW: one more attempt, which must close the goal, and only if a number is narrower than a register."""
        text = ("abbrev U := BitVec 64\nabbrev U8 := BitVec 8\nabbrev U32 := BitVec 32\nlayout Demo from image using AAPCS64\n"
                "def m (t : List U8) (x : U32) : U := (t[(x &&& 15#32).toNat]?.getD 0).setWidth 64\n"
                "certify Demo.f (t : roTable U8 @ x0 fixed 16) (x : U32 @ x1) returns x0 frame 0 keeps abi models m")
        step = "BitVec.toNat_setWidth_of_le, BitVec.setWidth_eq] <;> with_reducible ac_rfl; done"
        self.assertEqual(author(text).count(step), 1)
        self.assertNotIn(step, matrix.author(text, "Test", 1, short=True)[0])
        self.assertNotIn(step, author(text.replace("x : U32", "x : U").replace("15#32", "15#64")))

    def test_brackets_are_tried_last(self):
        text = table_text(4, "a[0]?.getD 0")
        last = " <;> first | with_reducible ac_rfl | skip\n"
        self.assertTrue(author(text).endswith("BitVec.xor_comm]" + last))
        self.assertEqual(matrix.author(text, "Test", 1, short=True)[0], author(text).replace(last, "\n"))
        self.assertNotIn("ac_rfl", matrix.author(text + " by rfl", "Test", 2)[0])

    def test_bits_of_structs_are_tried_before_the_goal_is_shown(self):
        text = (HEAD.replace("AAPCS64\n", "AAPCS64\n  struct Token size 8 [kind : U8 @ 0, len : U32 @ 4]\n") +
                "def model (t : Token) : U32 := t.len\n"
                "certify Demo.f (t : roStruct Token @ x0) returns U32 @ x0 frame 0 keeps abi models model")
        before, after = author(text).split(matrix.SAME_BITS)
        self.assertGreater(before.count(" | "), 3)
        self.assertEqual(after.count(" | ("), 2)
        self.assertNotIn(matrix.FULL, before)
        self.assertEqual(after.count(matrix.FULL), 1)
        # The values that bitfield_value.py writes for REV, ASR, RBIT, ROR and SXTB.
        for value in ("reverseValue true", "reverseValue false", "_sshiftRight", "_reverse,", "_rotateRight", "_signExtend"):
            self.assertIn(value, matrix.SAME_BITS)
        self.assertNotIn(matrix.SAME_BITS, matrix.author(text, "Test", 1, short=True)[0])
        self.assertNotIn(matrix.SAME_BITS, author(table_text(4, "a[0]?.getD 0")))

    def test_rotations_are_turned_before_the_bits(self):
        text = (HEAD.replace("AAPCS64\n", "AAPCS64\n  struct Token size 8 [kind : U8 @ 0, len : U32 @ 4]\n") +
                "def model (t : Token) : U32 := t.len.rotateLeft 8\n"
                "certify Demo.f (t : roStruct Token @ x0) returns U32 @ x0 frame 0 keeps abi models model")
        before, after = author(text).split(matrix.SAME_BITS)
        self.assertEqual((before.count(matrix.TURNED), after.count(matrix.TURNED)), (1, 0))
        self.assertNotIn(matrix.TURNED, matrix.author(text, "Test", 1, short=True)[0])
        self.assertNotIn(matrix.TURNED, author(text.replace(".rotateLeft 8", "")))
        shifts = author(text.replace("t.len.rotateLeft 8", "t.len >>> 24 ||| t.len <<< 8"))
        self.assertIn(matrix.TURNED, shifts)
        # A smaller number of steps loses right models: two of them passed only with more than 20000.
        self.assertIn("maxSteps := 200000", matrix.SAME_BITS)

    def test_goals(self):
        text, all_ = goals(), list(cases())
        self.assertEqual((text.count("example"), text.count("fail_if_success")), (len(all_), sum(not c[-1] for c in all_)))
        if path := os.environ.get("PASS_ONE_LEAN"):
            with open(path, "w", encoding="utf-8") as stream:
                stream.write(text)


def author(text):
    return matrix.author(text, "Test", 1)[0]


if __name__ == "__main__":
    unittest.main()
