# SPDX-License-Identifier: Apache-2.0
"""Blocks, joins and conditions of scalar functions with branches.

BRANCH_LEAN=file python3 -m unittest walk_gen.safety.test_scalar_flow writes value goals
for `lake env lean file`: the pass-one tactic closes the natural models and rejects them
for the mutated programs.
"""
import os
import re
from dataclasses import replace
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from ..compose_cases import listing
from . import certification, compose_render, matrix, scalar_blocks, scalar_path, word_checks
from .compose import ENCODINGS, Gap, compose
from .compose_render import render
from .scalar import reduction
from .scalar_flow import budget, cases
from .typed_spec import Interface

RET = ("ret", 30)


def rows(*ops):
    return listing(*ops, encodings=ENCODINGS)


def compare(rn, imm):
    return ("subsImm", 1, 31, rn, imm, 0)


def branch(cond, offset):
    return ("condBranch", offset, cond)


def add(rd, rn, imm):
    return ("addImm", 1, rd, rn, imm, 0)


def value(text):
    """The definition shown to the author."""
    return text[text.index("def scalarValue"):].split("\n\n")[0]


def block_proofs():
    """Use the block proofs also where the path proofs would do."""
    return patch.object(scalar_path, "covers", return_value=False)


class ConditionalCompareTests(unittest.TestCase):
    """The kernel must see the flags that a conditional comparison leaves. If it has to compute them, it runs out of memory."""
    START = (("subsImm", 0, 31, 1, 9, 0), ("ccmpImm", 0, 3, 8, 0, 0))
    SELECT = ("csel", 0, 1, 9, 0, 0)
    ONE, ADD, MUL = ("movz", 0, 0, 1, 0), ("addShift", 0, 0, 0, 0, 1, 0), ("madd", 0, 1, 31, 0, 0)
    READ = "(congrArg (fun o => Option.getD o 0#4) "

    def text(self, *ops):
        code, abi = rows(*ops), Interface(0, 0, extra_inputs=(1,), input_bits=(32, 32), result_bits=32)
        program = (compose(code, inputs=abi.scalar_inputs) if scalar_path.covers(code, abi) else
                   scalar_blocks.program(code, abi.scalar_inputs))
        return reduction(code, abi, program)[1]

    def test_the_branch_uses_what_the_state_holds(self):
        proof = self.text(*self.START, branch(9, 3), self.ONE, RET, ("tbnz", 0, 0, 3, 1), self.ADD, RET, self.MUL, RET)
        self.assertEqual(proof.count("have opened1 : "), 1)
        self.assertEqual(proof.count("⟨f1, opened1, "), 2)
        self.assertNotIn("congrArg some flags1", proof)

    def test_a_later_block_reads_the_flags(self):
        proof = self.text(*self.START, branch(9, 3), self.ONE, RET, branch(0, 3), self.ADD, RET, self.MUL, RET)
        for block in ("block0", "block5"):
            text = proof[proof.index(f"theorem {block} "):].split("\n\n")[0]
            self.assertLess(text.index("have opened1 : "), text.index("⟨f1, opened1, "))
            self.assertIn(f"{self.READ}opened1)", text)

    def test_one_branch(self):
        proof = self.text(*self.START, branch(9, 3), self.ONE, RET, self.MUL, RET)
        self.assertEqual(proof.count("have opened1 : "), 2)
        self.assertEqual(proof.count("exact ⟨f1, opened1, test.trans edge⟩"), 2)
        self.assertNotIn("rfl, ?_⟩", proof)

    def test_a_select_stores_the_flags_again(self):
        proof = self.text(*self.START, self.SELECT, self.SELECT, branch(9, 3), self.ONE, RET,
                          ("tbnz", 0, 0, 3, 1), self.ADD, RET, self.MUL, RET)
        self.assertIn(f":= {self.READ}held2)", proof)
        self.assertEqual(proof.count("⟨f1, held3, "), 2)

    def test_other_comparisons_keep_their_text(self):
        for ops in ((branch(9, 3), self.ONE, RET, self.MUL, RET), (self.SELECT, RET)):
            proof = self.text(self.START[0], *ops)
            self.assertNotIn("opened", proof)
            self.assertNotIn("held", proof)

    def test_a_reader_gets_the_flags_as_the_state_holds_them(self):
        def body(*ops):
            code = rows(*ops)
            program = compose(code, inputs={0: "x0", 1: "x1"})
            return render(program, program.paths[0], scope="P", pre="t", post="out", image_type="Image", base="base")
        text = body(*self.START, self.MUL, self.SELECT, self.SELECT, RET)
        for i, before in ((3, 2), (4, 3)):
            self.assertIn(f"have stored{i} := (show (after{before} img t).fl = some _ from rfl)", text)
            self.assertIn(f"step{i} v{before} a{before} ready{i}", text)
        self.assertNotIn("stored", body(self.START[0], self.SELECT, self.SELECT, RET))


class LongTests(unittest.TestCase):
    def test_constants_are_proved_for_any_registers(self):
        code = rows(("movz", 1, 0, 9, 1), ("eorShift", 1, 1, 0, 13, 0, 0), ("movz", 1, 0, 10, 1), RET)
        abi = Interface(0, 0)
        _, proof = reduction(code, abi, scalar_blocks.program(code, abi.scalar_inputs))
        self.assertEqual(proof.count("have stepEq := fun (baseRegs"), 3)

    def test_steps_behind_a_signed_product_are_proved_for_any_registers(self):
        # gcc writes x / 7 as SMULH, ASR and SUB. Lean ran out of budget in the ASR.
        code, abi = rows(("smulh", 0, 0, 0), ("sbfm", 1, 1, 1, 63, 0, 0), ("subShift", 1, 0, 0, 63, 0, 0), RET), Interface(0, 0)
        program = scalar_blocks.program(code, abi.scalar_inputs)
        path = scalar_path._reduce(program, abi, 0, None)[1]
        for name, proof in (("path", path if isinstance(path, str) else "\n".join(path)), ("reduction", reduction(code, abi, program)[1])):
            with self.subTest(name=name):
                self.assertEqual(proof.count("have stepEq := fun (baseRegs"), 3)

    def test_word_steps_are_proved_for_any_registers(self):
        steps = {"xor": ("eorShift", 0, 1, 0, 13, 0, 0), "add": ("addShift", 0, 1, 0, 31, 0, 0),
                 "asr": ("sbfm", 0, 0, 2, 31, 0, 0), "field": ("ubfm", 0, 0, 3, 7, 0, 0), "mul": ("madd", 0, 0, 31, 0, 0)}
        for name, step in steps.items():
            for sf in (0, 1):
                wide = (step[0], sf, sf, *step[3:4], 63 if name == "asr" else step[4], *step[5:]) if "bfm" in step[0] else (
                    step[0], sf, *step[2:])
                code, abi = rows(*[wide if sf else step] * 2, RET), Interface(0, 0)
                _, proof = reduction(code, abi, scalar_blocks.program(code, abi.scalar_inputs))
                with self.subTest(name=name, sf=sf):
                    self.assertEqual(proof.count("have stepEq := fun (baseRegs"), 2)

    def test_long_functions_get_a_larger_budget(self):
        for n, line in ((20, ""), (21, "set_option maxHeartbeats 2205000 in\n"),
                        (40, "set_option maxHeartbeats 8000000 in\n")):
            code = rows(*[add(0, 0, 1)] * (n - 1), RET)
            abi = Interface(0, 0)
            _, proof = reduction(code, abi, scalar_blocks.program(code, abi.scalar_inputs))
            self.assertIn("\n\n" + line + "theorem prove ", proof)
            self.assertEqual(proof.count("maxHeartbeats"), len(line) > 0)

    def test_one_branch(self):
        abi = Interface(0, 0)
        for n, line in ((20, ""), (21, "set_option maxHeartbeats 2205000 in\n")):
            code = rows(compare(0, 0), branch(12, 3), *[add(0, 0, 1)] * (n - 3), RET)
            _, proof = reduction(code, abi, compose(code, inputs=abi.scalar_inputs))
            self.assertIn("def onTaken", proof)
            self.assertIn("\n\n" + line + "theorem prove ", proof)
            self.assertEqual(proof.count("maxHeartbeats"), len(line) > 0)


class FlowTests(unittest.TestCase):
    def setUp(self):
        forced = block_proofs()
        forced.start()
        self.addCleanup(forced.stop)

    def reduce(self, code, **kw):
        code = rows(*code)
        abi = Interface(0, 0, **kw)
        return reduction(code, abi, scalar_blocks.program(code, abi.scalar_inputs))

    def test_long_blocks_get_a_larger_budget(self):
        self.assertEqual(budget(20), "")
        self.assertEqual(budget(40), "set_option maxHeartbeats 8000000 in\n")

    def test_shared_return(self):
        # if 0 < x (signed) return x - 1 else x + 1, with one RET.
        cost, proof = self.reduce([compare(0, 0), branch(12, 3), add(0, 0, 1), RET,
                                   ("subImm", 1, 0, 0, 1, 0), ("jump", (1 << 26) - 2)])
        self.assertIn("if (0#64).toInt < x.toInt then x - 1#64 else x + 1#64", value(proof))
        self.assertIn("def steps0 (x : BitVec 64) : Nat :=\n"
                      "  1 + 1 + (if (0#64).toInt < x.toInt then steps4 else steps2)", cost.prelude)
        self.assertIn("def steps4 : Nat :=\n  2 + steps3", cost.prelude)
        self.assertIn("def steps2 : Nat :=\n  1 + steps3", cost.prelude)
        self.assertEqual(cost.expr, "steps0 s.regs.gpr[0]")
        self.assertEqual(proof.count("Finish.atRet"), 1)
        # Only the result changes, so the whole register file is known.
        self.assertEqual(proof.count("apply Vector.ext"), 1)

    def test_a_new_state_stands_with_its_type(self):
        _, proof = self.reduce([compare(0, 0), branch(12, 3), add(0, 0, 1), RET,
                                ("subImm", 1, 0, 0, 1, 0), ("jump", (1 << 26) - 2)])
        typed = proof.count("(by have typed : atSnap s ⟨")
        self.assertGreaterEqual(typed, 2)
        self.assertEqual(typed, len(re.findall(r"\n *cur[12] ", proof)))
        self.assertNotRegex(proof, r"\n *cur[12] snap")

    def test_distinct_returns(self):
        # A NOP preserves the comparison. One side returns the input.
        cost, proof = self.reduce([compare(0, 0), ("nop",), branch(1, 3), add(0, 0, 1), RET, RET],
                                  input_bits=(32,), result_bits=32)
        self.assertIn("if x ≠ 0#64 then x else x + 1#64", value(proof))
        self.assertIn("2 + 1 + (if x ≠ 0#64 then steps5 else steps3)", cost.prelude)
        self.assertEqual(proof.count("Finish.atRet"), 2)
        # A value computed in the returning block is read first, then folded into its definition.
        self.assertRegex(proof, r"have reached : .*\[0\] = v3 := by simp")
        self.assertIn("= value3 x := reached", proof)
        self.assertIn("extractLsb' 0 32", proof)

    def test_inverted_condition_and_swapped_targets(self):
        code = [compare(0, 9), branch(3, 3), add(0, 0, 1), RET, add(0, 0, 2), RET]
        self.assertIn("if x < 9#64 then x + 2#64 else x + 1#64", value(self.reduce(code)[1]))
        code[1] = branch(2, 3)
        self.assertIn("if 9#64 ≤ x then x + 2#64 else x + 1#64", value(self.reduce(code)[1]))
        code[1], code[2], code[4] = branch(3, 3), code[4], code[2]
        self.assertIn("if x < 9#64 then x + 1#64 else x + 2#64", value(self.reduce(code)[1]))

    def test_one_comparison_for_two_branches(self):
        # Three-way sign. The second branch reads the flags of the first block.
        cost, proof = self.reduce([compare(0, 0), branch(11, 4), branch(12, 5), ("movz", 1, 0, 0, 0), RET,
                                   ("movn", 1, 0, 0, 0), RET, ("movz", 1, 0, 1, 0), RET])
        self.assertIn(f"if x.toInt < (0#64).toInt then {2**64-1}#64 else "
                      "(if (0#64).toInt < x.toInt then 1#64 else 0#64)", value(proof))
        self.assertIn("(flagsIn : fl = some (let f0 : BitVec 4 := FlagValue.arithmetic true x 0#64; f0))", proof)
        self.assertIn("block2 l good det low lr (x := x)", proof)

    def test_joined_registers(self):
        # if x < 5 then (x, y) := (x + 1, y) else (x, y + 2). Return x + y.
        code = [compare(0, 5), branch(3, 3), add(1, 1, 2), ("jump", 2), add(0, 0, 1),
                ("addShift", 1, 0, 1, 0, 0, 0), RET]
        text = self.reduce(code, extra_inputs=(1,))[1]
        self.assertIn("let y0 : BitVec 64 := if x0 < 5#64 then x0 + 1#64 else x0", value(text))
        self.assertIn("let y1 : BitVec 64 := if x0 < 5#64 then x1 else x1 + 2#64", value(text))
        self.assertIn("y0 + y1", value(text))
        # Each argument of the joined value is a term of its own.
        self.assertIn("value5 (x0 + 1#64) (x1) =", text)
        self.assertIn("value5 (x0) (x1 + 2#64) =", text)
        # A value that is not read after the join does not get a name.
        code[5] = add(0, 0, 0)
        self.assertNotIn("x1 + 2#64", value(self.reduce(code, extra_inputs=(1,))[1]))

    def test_growth(self):
        """Independent decisions in a row add up. There are 2^n paths."""
        def size(n):
            code = []
            for k in range(n):
                code += [compare(0, k), branch(9, 2), add(0, 0, k + 1)]
            cost, text = self.reduce([*code, RET])
            self.assertEqual(text.count("theorem block"), 2 * n + 1)
            self.assertEqual(value(text).count("if "), n)
            return len(text) + len(cost.prelude)
        self.assertLess(size(40), 6 * size(8))

    def test_too_many_shared_tails(self):
        # Each step goes to the next one or skips it, and any of them can be the last.
        code = []
        for k in range(40):
            code += [compare(0, k), branch(9, 3), add(0, 0, k)]
            code[-2] = branch(9, 5 if k < 38 else 2 + 3 * (39 - k))
        with self.assertRaisesRegex(Gap, "too many paths share code"):
            self.reduce([*code, RET])

    def test_branch_check_is_shared(self):
        code = rows(compare(0, 5), branch(3, 2), add(0, 0, 1), ("cbz", 1, 2, 0), add(0, 0, 1), ("tbz", 0, 1, 2, 0),
                    add(0, 0, 1), RET)
        text = certification.path_source(SimpleNamespace(name="f", rows=code), scalar_blocks.program(code, {0: "x"}))
        for name in ("edge1 : Loop.edgeOK listing 1 3 2#19", "edge3 : Loop.edgeOK listing 3 5 2#19"):
            self.assertEqual(text.count("theorem " + name), 1)
        self.assertEqual(text.count("true rfl edge1") + text.count("false rfl edge1"), 2)
        self.assertEqual(text.count("rfl edge3"), 2)

    def test_branch_checks_together(self):
        # Only tools.open_door: one kernel check for all displacements, and every path takes its edge from there.
        code = rows(compare(0, 5), branch(3, 2), add(0, 0, 1), ("cbz", 1, 2, 0), add(0, 0, 1), RET)
        program = scalar_blocks.program(code, {0: "x"})
        fn = SimpleNamespace(name="f", rows=code)
        text = certification.path_source(fn, replace(program, edges_together=True))
        self.assertIn("theorem edges_ok : [(1, 3, 2#19), (3, 5, 2#19)].all ", text)
        # The words and the displacements share one kernel check: it proves both, and `edges_ok` is its second half.
        both = text[text.index("theorem words_ok.all : "):text.index("theorem words_ok.map ")]
        self.assertEqual(both.count("decide +kernel"), 1)
        self.assertIn("∧\n    ([(1, 3, 2#19), (3, 5, 2#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true)", both)
        self.assertIn("Loop.edgeOK listing e.1 e.2.1 e.2.2) = true :=\n  words_ok.all.2\n", text)
        # The words of that check are compared with the listing on their own.
        self.assertIn("have h : checkedWords.map listing.words = words_ok.words := by decide +kernel", text)
        # Without the program, and above the limit of words, the displacements keep a check of their own.
        alone = "Loop.edgeOK listing e.1 e.2.1 e.2.2) = true := by\n  decide +kernel"
        self.assertEqual("".join(compose_render.branch_checks(code, [1, 3])).count(alone), 1)
        with patch.object(word_checks, "MOST", 2):
            self.assertEqual(certification.path_source(fn, replace(program, edges_together=True)).count(alone), 1)
        for name, row in (("edge1", "1, 3, 2#19"), ("edge3", "3, 5, 2#19")):
            self.assertIn(f"List.all_eq_true.mp edges_ok ({row}) (by decide)", text)
            self.assertGreater(text.count(f"rfl {name} "), 0)
        self.assertNotRegex(text, r"(true|false) rfl \(by decide \+kernel\)")
        self.assertNotIn("edges_ok", certification.path_source(fn, program))

    def test_short_context(self):
        # Only tools.open_door: behind each step, no fact of an earlier step is left except the joined run and record.
        code = rows(compare(0, 5), branch(3, 2), add(0, 0, 1), add(0, 0, 2), ("tbz", 0, 1, 2, 0), add(0, 0, 1), RET)
        program = scalar_blocks.program(code, {0: "x"})
        fn = SimpleNamespace(name="f", rows=code)
        plain = certification.path_source(fn, program)
        self.assertNotIn("  clear ", plain)
        self.assertNotRegex(plain, r"have (run|log)\d")
        for separate in (False, True):
            program = replace(program, separate=separate)
            text = certification.path_source(fn, replace(program, short_context=True))
            long = certification.path_source(fn, program)
            bodies = re.findall(r"theorem body.*?(?=\n\nend path)", text, re.S)
            self.assertEqual(len(bodies), long.count("theorem body"))
            for body, before in zip(bodies, re.findall(r"theorem body.*?(?=\n\nend path)", long, re.S)):
                statement = body.partition(":= by\n  intro u")[0]
                self.assertEqual(statement, before.partition(":= by\n  intro u")[0])
                steps = [int(i) for i in re.findall(r"(?m)^  obtain ⟨v(\d+)", body)]
                known = {"u", "cur", "snap"}
                for line in body[len(statement):].split("\n"):
                    if m := re.match(r"  have (\w+)", line):
                        known.add(m[1])
                    elif m := re.match(r"  obtain ⟨(.*?)⟩", line):
                        known.update(m[1].replace("_,", "").split(","))
                    elif m := re.match(r"  clear (.*)", line):
                        self.assertLessEqual(set(m[1].split()), known)
                        known -= set(m[1].split())
                last = steps[-1]
                run, log = (f"run{last}", f"log{last}") if len(steps) > 1 else (f"r{last}", f"h{last}")
                self.assertTrue(body.endswith(f"  exact ⟨v{last},{run},a{last},s{last},{log}⟩"), body[-200:])
                self.assertEqual(known, {"u", "cur", "snap", *(f"v{i}" for i in steps), f"a{last}", f"s{last}", run, log})

    def test_names_for_one_use(self):
        def shown(*code):
            return value(self.reduce([*code, RET], extra_inputs=(1,))[1])
        select = ("csel", 1, 31, 8, 1, 2)
        amount = [compare(0, 5), select, ("subShift", 1, 0, 2, 0, 0, 0)]
        # The amount that is subtracted, or zero, stands where it is used.
        self.assertIn("\n  x0 - (if 5#64 < x0 then x1 else 0#64)", shown(*amount))
        # A value with two uses keeps its name, and so does an operand of an operation.
        self.assertIn("let v1 : BitVec 64 := if 5#64 < x0 then x1 else 0#64",
                      shown(*amount, ("addShift", 1, 0, 2, 0, 0, 0)))
        self.assertIn("let v0 : BitVec 64 := x0 + 1#64\n  v0 * x1", shown(add(0, 0, 1), ("madd", 1, 1, 31, 0, 0)))
        self.assertIn("\n  if x1 = 7#64 then x0 + 1#64 else x0",
                      shown(add(2, 0, 1), compare(1, 7), ("csel", 1, 0, 0, 2, 0)))
        self.assertIn("if (x0 + 1#64) = 7#64 then x1 else x0",
                      shown(add(2, 0, 1), compare(2, 7), ("csel", 1, 0, 0, 1, 0)))

    def test_cases(self):
        self.assertEqual(cases(rows(*fee())), 3)
        self.assertEqual(cases(rows(*chain())), 1024)
        select = ("csel", 1, 1, 3, 0, 0)
        self.assertEqual(cases(rows(compare(0, 1), select, select, RET)), 4)
        self.assertEqual(cases(rows(compare(0, 1), select, branch(3, 2), select, RET)), 6)

    def test_local_names_do_not_hide_blocks(self):
        # Blocks at words 1 and 2 are called next to the hypotheses run1 and run2.
        for code in ([("cbz", 1, 3, 0), add(0, 0, 1), RET, RET], [compare(0, 0), branch(1, 3), add(0, 0, 1), RET, RET]):
            text = self.reduce(code)[1]
            stated = set(re.findall(r"^theorem (\w+)", text, re.M))
            local = set()
            for names in re.findall(r"(?:obtain ⟨|have |let )([\w,]+)", text):
                local.update(names.split(","))
            self.assertFalse(stated & local)

    def test_shared_tail_after_early_return(self):
        # if x < 3 ∧ x ≠ 1 fall into the shared tail, otherwise return early on one side.
        code = [compare(0, 3), branch(2, 5), compare(0, 1), branch(0, 3), add(0, 0, 7), RET,
                add(0, 0, 9), RET]
        # Word 6 is reached from both branches and is not a join of either alone.
        text = self.reduce(code)[1]
        self.assertEqual(text.count("theorem block6"), 1)
        self.assertIn("if 3#64 ≤ x then x + 9#64 else (if x = 1#64 then x + 9#64 else x + 7#64)", value(text))

    def test_bit_tests(self):
        def shown(tag, b5, b40, **kw):
            text = self.reduce([(tag, b5, b40, 3, 0), add(0, 0, 1), RET, RET], **kw)[1]
            return re.search(r"if (.*?) then", value(text))[1], text
        narrow = dict(input_bits=(32,), result_bits=32)
        w = "(BitVec.setWidth 32 x)"
        for args, kw, prop, rule in (
                (("tbz", 0, 0), {}, "x &&& 1#64 = 0#64", "bitLClear"),
                (("tbnz", 0, 3), {}, "x &&& 8#64 ≠ 0#64", "bitLSet"),
                (("tbz", 0, 3), narrow, f"{w} &&& 8#32 = 0#32", "bitWClear"),
                (("tbnz", 0, 3), narrow, f"{w} &&& 8#32 ≠ 0#32", "bitWSet"),
                (("tbz", 1, 0), {}, f"x &&& {2**32}#64 = 0#64", "bitXClear"),
                (("tbnz", 1, 30), {}, f"x &&& {2**62}#64 ≠ 0#64", "bitXSet"),
                (("tbz", 1, 31), {}, "0 ≤ x.toInt", "signXClear"),
                (("tbnz", 1, 31), {}, "x.toInt < 0", "signXSet"),
                (("tbz", 0, 31), {}, f"0 ≤ {w}.toInt", "signWClear"),
                (("tbnz", 0, 31), narrow, f"{w}.toInt < 0", "signWSet")):
            with self.subTest(args=args, narrow=bool(kw)):
                text, proof = shown(*args, **kw)
                self.assertEqual(text, prop)
                self.assertIn(f"BranchValue.{rule} _ 0", proof)

    def test_renamed_registers(self):
        code = [compare(0, 5), branch(3, 2), add(0, 0, 1), RET]
        moved = [compare(3, 5), branch(3, 2), add(3, 3, 1), RET]
        a = value(self.reduce(code)[1])
        code = rows(*moved)
        abi = Interface(3, 3)
        self.assertEqual(a, value(reduction(code, abi, scalar_blocks.program(code, abi.scalar_inputs))[1]))
        with self.assertRaisesRegex(Gap, r"unbound registers \[3\]"):
            self.reduce(moved)

    @unittest.skipUnless(os.environ.get("BRANCH_LEAN"), "no output file")
    def test_value_goals(self):
        with open(os.environ["BRANCH_LEAN"], "w") as file:
            file.write(goals())

    def test_refusals(self):
        up = (1 << 19) - 1
        for code, message in (
                ([compare(0, 1), branch(3, up), RET], "loop"),
                ([compare(0, 1), branch(3, 1), RET], "both outcomes"),
                ([compare(0, 1), branch(3, 2), RET, RET, add(0, 0, 1), RET], "never reached"),
                ([compare(0, 1), branch(3, 9), RET], "outside the function"),
                ([branch(3, 2), add(0, 0, 1), RET], "NZCV"),
                # A register written on one side only.
                ([compare(0, 1), branch(3, 2), ("movz", 1, 0, 1, 2), ("addShift", 1, 0, 2, 0, 0, 0), RET],
                 r"unbound registers \[2\]"),
                # CBZ drops the flags of an earlier comparison.
                ([compare(0, 1), ("cbz", 1, 2, 0), add(0, 0, 1), branch(3, 2), RET, RET], "NZCV"),
                # Two comparisons reach the same branch.
                ([compare(0, 1), branch(3, 2), compare(0, 7), branch(8, 2), add(0, 0, 1), RET],
                 "two different comparisons"),
                ([("cbz", 1, 2, 0), ("ldrU", 1, 0, 0, 0), RET], "register or NZCV result")):
            with self.subTest(message=message), self.assertRaisesRegex(Gap, message):
                self.reduce(code)


def imm(rd, value):
    return ("movz", 1, 0, value, rd)


def fee(first=9, second=9, small=1, middle=2):
    """Three brackets with early returns, at 10 and 20."""
    return [compare(0, 9), branch(first, 5), compare(0, 19), branch(second, 5), imm(0, 3), RET,
            imm(0, small), RET, imm(0, middle), RET]


def sign(first=11, second=12, below=1, above=1):
    return [compare(0, 0), branch(first, 4), branch(second, 5), imm(0, 0), RET,
            ("movn", 1, 0, below - 1, 0), RET, imm(0, above), RET]


def clamp(low=3, high=9, lo=1, hi=2):
    """Clamp X0 to X1 and X2, then multiply by three and add one."""
    def move(rm):
        return ("orr", 1, 0, rm, 0, 31, 0)
    return [("subsShift", 1, 0, 1, 0, 0, 31), branch(low, 5), ("subsShift", 1, 0, 2, 0, 0, 31),
            branch(high, 4), move(hi), ("jump", 2), move(lo), ("addShift", 1, 0, 0, 1, 0, 0), add(0, 0, 1), RET]


def bit(tag="tbz", b40=3, one=7):
    return [(tag, 0, b40, 3, 0), add(0, 0, one), RET, add(0, 0, 1), RET]


def chain(order=(9, 9, 9, 9, 9, 9, 9, 9, 9, 9), step=1):
    """Ten conditional updates of X0 and X1 in a row. Return the product."""
    code = []
    for k, cond in enumerate(order):
        code += [compare(0, 100 * k), branch(cond, 3), ("subShift", 1, 0, 2, 0, 0, 0), add(1, 1, k + step)]
    return [*code, ("madd", 1, 1, 31, 0, 0), RET]


STEPS = "".join(f"  let b := if x > {100*k} then b + {k+1} else b\n  let x := if x > {100*k} then x - a else x\n"
                for k in range(10))
MODELS = {
    "fee": (fee, "x", "if x < 10 then 1 else if x < 20 then 2 else 3",
            dict(inverted=dict(first=8), wrong_arm=dict(small=2, middle=1), other_constant=dict(middle=4),
                 inverted_second=dict(second=8))),
    "sign": (sign, "x", "if x.toInt < 0 then -1 else if x.toInt > 0 then 1 else 0",
             dict(inverted=dict(first=10), unsigned=dict(second=8, first=3), wrong_arm=dict(above=2))),
    "clamp": (clamp, "x lo hi", "(if x < lo then lo else if x > hi then hi else x) * 3 + 1",
              dict(inverted=dict(low=2), renamed=dict(lo=2, hi=1), signed=dict(low=11))),
    "bit": (bit, "x", "if x.getLsbD 3 then x + 7 else x + 1",
            dict(inverted=dict(tag="tbnz"), other_bit=dict(b40=4), wrong_arm=dict(one=8))),
    "chain": (chain, "x b a", None, dict(inverted=dict(order=(9,) * 7 + (8, 9, 9)), constant=dict(step=2))),
}


def goals():
    text = ["import CertiFFI.Card.Entry.CallSafety.LoopScalar",
            "import CertiFFI.Card.Entry.CallSafety.BranchValue",
            "set_option linter.all false", "abbrev U := BitVec 64", ""]
    for name, (program, args, model, mutations) in MODELS.items():
        body = STEPS + "  x * b" if model is None else "  " + model
        names = args.split()
        text.append(f"def {name}Model ({args} : U) : U :=\n{body}\n")
        for kind, change in {"natural": {}, **mutations}.items():
            code = rows(*program(**change))
            abi = Interface(0, 0, extra_inputs=tuple(range(1, len(names))))
            with block_proofs():
                shown = value(reduction(code, abi, scalar_blocks.program(code, abi.scalar_inputs))[1])
            fn = f"{name}.{kind}"
            tactic = matrix._scalar(fn, f"{name}Model", {}, f"{name}Model, BitVec.add_comm, BitVec.mul_comm",
                                    "BitVec.xor_comm", cases(code), types=["U"])
            claim = f"{fn}.scalarValue {args} = {name}Model {args}"
            text.append(f"namespace {fn}\n{shown}\nend {fn}")
            text.append(f"example ({args} : BitVec 64) : {claim} := by\n  {tactic}\n" if kind == "natural" else
                        f"example ({args} : BitVec 64) : True := by\n"
                        f"  fail_if_success (have : {claim} := by ({tactic}))\n  trivial\n")
    return "\n".join(text)


if __name__ == "__main__":
    unittest.main()
