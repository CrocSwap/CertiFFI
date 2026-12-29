# SPDX-License-Identifier: Apache-2.0
"""The recorded scalar step must agree with its actual pre-state dependencies."""
import unittest

from ..compose_cases import listing
from ..encodings import decode
from .compose import ENCODINGS, Gap, _step, compose
from .compose_listing import emit
from .loop_memory import OPEN_FRAME


class ScalarForms(unittest.TestCase):
    def check_form(self, op, reads, writes, method, *, flags_in=False, flags_out=False):
        rows = listing(op, ("ret", 30))
        inputs = dict.fromkeys(reads, "x")
        if flags_in:
            inputs["NZCV"] = "flags"
        program = compose(rows, inputs=inputs)
        step = program.blocks[0].steps[0]
        self.assertEqual((step.reads, step.writes), (set(reads), set(writes)))
        self.assertEqual((step.flags_in, step.flags_out), (flags_in, flags_out))
        self.assertIsNone(step.access)
        self.assertEqual(step.rule, "step" + method + "Timed")
        source = emit(program, "ScalarForms", finish=False)
        self.assertIn(step.rule + " good det", source)
        self.assertIn("Recorded.noData", source)
        for key in inputs:
            with self.assertRaisesRegex(Gap, "unbound"):
                compose(rows, inputs={k: v for k, v in inputs.items() if k != key})
        return source

    def test_extended_register_roles(self):
        for sf in (0, 1):
            for opt in range(8):
                with self.subTest(sf=sf, opt=opt):
                    self.check_form(("addExtend", sf, 31, opt, 4, 31, 31), [31], [31], "AddExtendSp")
                    self.check_form(("addExtend", sf, 9, opt, 0, 31, 9), [31, 9], [9], "AddExtendGpr")
                    self.check_form(("subExtend", sf, 31, opt, 4, 31, 31), [31], [31], "SubExtendSp")
                    self.check_form(("subExtend", sf, 9, opt, 0, 31, 9), [31, 9], [9], "SubExtendGpr")
                    self.check_form(("subsExtend", sf, 31, opt, 1, 31, 31), [31], [],
                                    "SubsExtend", flags_out=True)
                    self.check_form(("subsExtend", sf, 4, opt, 2, 7, 5), [4, 7], [5],
                                    "SubsExtend", flags_out=True)

    def test_multiply(self):
        for tag, prefix in (("smaddl", ()), ("umaddl", ()), ("msub", (0,)), ("msub", (1,))):
            self.check_form((tag, *prefix, 4, 6, 2, 4), [4, 6, 2], [4], tag.capitalize())
            self.check_form((tag, *prefix, 31, 31, 2, 31), [2], [], tag.capitalize())

    def test_division(self):
        for sf in (0, 1):
            for tag, unsigned in (("udiv", "true"), ("sdiv", "false")):
                source = self.check_form((tag, sf, 4, 6, 5), [4, 6], [5], tag.capitalize())
                self.assertIn(f"Walk.Divide.value {unsigned} (Divide.{tag.capitalize()}.operands", source)
                self.assertIn("import CertiFFI.Card.Walk.OpStepScalar", source)
                self.check_form((tag, sf, 31, 6, 31), [6], [], tag.capitalize())
            source = self.check_form(("eonShift", sf, 1, 4, 3, 6, 5), [4, 6], [5], "EonReg")
            self.assertIn("LogicalShift.result .LogicalOp_EOR true", source)
        self.check_form(("smulh", 4, 6, 5), [4, 6], [5], "Smulh")

    def test_division_values(self):
        from .scalar import operation
        values = {1: "x", 2: "y"}
        def value(*op):
            return operation(0, listing(op, ("ret", 30))[0], "g", values)[0]
        self.assertEqual(value("udiv", 1, 2, 1, 0), "x / y")
        self.assertEqual(value("sdiv", 1, 2, 1, 0), "BitVec.sdiv (x) (y)")
        self.assertEqual(value("udiv", 0, 2, 1, 0),
                         "BitVec.setWidth 64 ((BitVec.setWidth 32 x) / (BitVec.setWidth 32 y))")
        self.assertEqual(value("sdiv", 1, 31, 1, 0), "BitVec.sdiv (x) (0#64)")
        self.assertEqual(value("eonShift", 1, 0, 2, 0, 1, 0), "x ^^^ ~~~ y")

    def test_reverse16(self):
        for sf, shape in ((0, ".W16"), (1, ".X16")):
            source = self.check_form(("rev16", sf, 4, 6), [4], [6], "Rev16")
            self.assertIn(f"Reversal.Byte.value {shape} 4#5", source)
            self.assertIn("import CertiFFI.Card.Walk.OpStepLogic", source)
            self.check_form(("rev16", sf, 4, 31), [4], [], "Rev16")

    def test_count_zeros_only_by_hand(self):
        # clz x3, x0; clz w5, w1; clz x0, xzr: only the paths of a proof by hand take them.
        for word, reads, write in ((0xdac01003, {0}, 3), (0x5ac01025, {1}, 5), (0xdac013e0, set(), 0)):
            row = decode("test", 0, word, ENCODINGS)
            step = _step(0, row, frame=OPEN_FRAME)
            self.assertEqual((step.reads, step.writes, step.access), (reads, {write}, None))
            self.assertEqual(step.rule, "stepClzTimed")
            with self.assertRaisesRegex(ValueError, "no recorded step theorem for clz"):
                _step(0, row)

    def test_adr(self):
        self.check_form(("adr", 3, -1, 31), [], [], "Adr")
        self.check_form(("adr", 1, 7, 6), [], [6], "Adr")

    def test_nop_visits(self):
        from .scalar import emit as scalar_proof
        from .typed_spec import Interface
        padding = compose(listing(("ret", 30), ("nop",)))
        self.assertEqual(padding.paths[0].words, (0,))
        self.assertNotIn("Recorded.nop ", emit(padding, "Padding"))
        rows = listing(("nop",), ("addImm", 1, 0, 0, 1, 0), ("nop",), ("ret", 30))
        program = compose(rows, inputs={0: "x"})
        self.assertEqual(program.paths[0].words, (0, 1, 2, 3))
        text = emit(program, "WithNop")
        self.assertEqual(text.count("stepNopTimed good det"), 2)
        self.assertEqual(text.count("Recorded.nop "), 2)
        self.assertIn("h0.append h1", text)
        self.assertIn(".append h2", text)
        self.assertIn("let v1 : BitVec 64 := x + 1#64", scalar_proof(rows, Interface(0, 0), program))

    def test_other_hint_is_not_nop(self):
        from ..encodings import decode
        from .compose import ENCODINGS
        with self.assertRaises(ValueError):
            decode("hint", 0, 0xd503203f, ENCODINGS)

    def test_conditional_comparison(self):
        for tag in ("ccmpImm", "ccmnImm", "ccmpReg"):
            for sf in (0, 1):
                for rn in (5, 31):
                    rs = ([rn] if rn != 31 else []) + ([9] if tag == "ccmpReg" else [])
                    self.check_form((tag, sf, 9, 3, rn, 11), rs, [], tag[0].upper()+tag[1:],
                                    flags_in=True, flags_out=True)

    def test_register_branches(self):
        ret = ("ret", 30)
        for tag, bits in (("cbnz", (1,)), ("tbz", (0, 31)), ("tbnz", (1, 31))):
            for rt in (9, 31):
                inputs = {rt: "r"} if rt < 31 else {}
                rows = listing(("adr", 0, 0, 31), (tag, *bits, 2, rt), ("adr", 0, 0, 31), ret)
                program = compose(rows, inputs=inputs)
                step = program.blocks[0].steps[1]
                self.assertEqual(step.reads, set(inputs))
                self.assertFalse(step.writes or step.flags_in or step.flags_out or step.access)
                self.assertEqual(len(program.paths), 2)
                for path in program.paths:
                    source = program.render(path)
                    target = dict(path.edges)[1]
                    self.assertIn("step"+tag.capitalize()+"Timed good det", source)
                    self.assertIn(f"(l.code {target} (by decide))", source)
                    self.assertIn(f" = {str(target == 3).lower()})", source)
                    self.assertIn("step1 v0 a0 s0", source)
                    self.assertIn("with fl := none", source)
                    self.assertIn("guard1 : " + ("tbzIsZero" if tag == "tbz" else "(!"), source)
                rows = listing((tag, *bits, 2, rt), ("adr", 0, 0, 31), ("ccmpImm", 1, 0, 1, 31, 0), ret)
                with self.assertRaisesRegex(Gap, "unbound NZCV"):
                    compose(rows, inputs={**inputs, "NZCV": "fl"})
