# SPDX-License-Identifier: Apache-2.0
"""Framed scalar proofs. The model must not mention SP, a slot or a saved register."""
import re
import unittest

from ..compose_cases import listing
from ..encodings import decode
from ..kernel_encodings import ALL_ENCODINGS
from .compose import compose
from .scalar import emit
from .scalar_frame import compose_inputs, grouped
from .typed_spec import Interface
from .typed_spec import emit as spec

ret = ("ret", 30)
save = ("stpPre", 1, -2, 19, 31, 30)
restore = ("ldpPost", 1, 2, 19, 31, 30)
push, pop = ("strPre", 1, -16, 31, 30), ("ldrPost", 1, 16, 31, 30)
down, up = ("subImm", 1, 31, 31, 16, 0), ("addImm", 1, 31, 31, 16, 0)


def proof(size, *ops, regs=(0,)):
    rows = listing(*ops)
    abi = Interface(regs[0], 0, frame=size, extra_inputs=regs[1:])
    return emit(rows, abi, compose(rows, inputs=compose_inputs(rows, abi)))


def model(text):
    return text.split("theorem prove")[0]


class FlagsInFrameTests(unittest.TestCase):
    """Each step of a function that stores to the stack is proved for any earlier state, so it gets the flags as a fact."""
    compare, conditional = ("subsImm", 1, 31, 0, 3, 0), ("ccmpImm", 1, 9, 8, 1, 0)
    select, setter = ("csel", 1, 1, 9, 0, 0), ("csinc", 1, 31, 8, 31, 0)

    def body(self, *ops, frame=16):
        rows = listing(*ops)
        abi = Interface(0, 0, frame=frame, extra_inputs=(1,))
        program = compose(rows, inputs=compose_inputs(rows, abi))
        return program.render(program.paths[0])

    def test_every_reader_is_told_what_the_state_holds(self):
        for readers in ((self.select,), (self.setter,), (self.conditional,), (self.conditional, self.select, self.setter)):
            with self.subTest(readers=readers):
                text = self.body(save, self.compare, *readers, restore, ret)
                statement = text[text.index("theorem body"):].split(":= by")[0]
                for i in range(2, 2 + len(readers)):
                    self.assertIn(f"have flags{i} : (after{i-1} img t).fl = some ((after{i-1} img t).fl.getD 0#4)", text)
                    self.assertIn(f"part{i} (after{i-1} img t) flags{i} ", text)
                    self.assertIn(f"step{i} u cur ready{i}", text)
                    self.assertNotIn(f"flags{i}", statement)

    def test_a_step_that_reads_no_flags_is_not_told(self):
        text = self.body(save, self.compare, ("addImm", 1, 0, 0, 1, 0), restore, ret)
        self.assertNotIn("stored", text)
        self.assertNotIn("flags", text.split("theorem body")[1])


class FramedScalarTests(unittest.TestCase):
    def test_saved_pair(self):
        text = proof(16, save, restore, ret)
        self.assertEqual(model(text), "def scalarValue (x : BitVec 64) : BitVec 64 :=\n  x\n\n")
        self.assertIn("path0.body l good det s (stackScope s) (initial s) (s.regs.gpr[30]'(by decide)) "
                      "(s.regs.gpr[19]'(by decide)) span0 stack0 perm0 span1 stack1 perm1 s start", text)
        self.assertIn("grantAt grant 0 16 16", text)
        self.assertNotRegex(text.split("theorem prove")[1], r"\.(g|gpr)\[\d+\](?!')")
        self.assertIn("by_cases e19", text)
        self.assertIn("by_cases e30", text)
        # The pair sets X19 after X30.
        self.assertIn("exact by simp (disch := decide +kernel) only [write1, "
                      "Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]", text)

    def test_link_register_alone(self):
        work = ("addImm", 1, 0, 0, 1, 0)
        # Clang restores X30 after the last operation, GCC before it.
        for ops in ((push, work, pop, ret), (push, pop, work, ret)):
            text = proof(16, *ops)
            self.assertRegex(model(text), r"let (v\d) : BitVec 64 := x \+ 1#64\n  \1\n")
            self.assertNotIn("gpr", model(text))
            # Eight bytes at the bottom are stored and loaded. The other eight stay out of the proof.
            self.assertEqual(text.count("grantAt grant 0 8 8"), 2)
            self.assertNotIn("grantAt grant 8", text)
            self.assertIn("FrameSlots.storeWord", text)
            self.assertIn("FrameSlots.readWord", text)
            self.assertIn("by_cases e30", text)
            self.assertNotIn("by_cases e19", text)

    def test_link_register_and_a_spill(self):
        text = proof(32, push, down, ("strU", 1, 0, 31, 0), ("movz", 1, 0, 7, 0), ("ldrU", 1, 0, 31, 0),
                     up, pop, ret)
        self.assertTrue(model(text).rstrip().endswith("x"))
        self.assertIn("FrameSlots.carry slot2_16", text)

    def test_spill_above_the_link_register(self):
        # The pair leaves eight of its sixteen bytes free for another value.
        text = proof(16, push, ("strU", 1, 1, 31, 0), ("movz", 1, 0, 7, 0), ("ldrU", 1, 1, 31, 0), pop, ret)
        self.assertTrue(model(text).rstrip().endswith("x"))
        self.assertIn("grantAt grant 8 8 8", text)
        self.assertIn("FrameSlots.carry slot1_0", text)

    def test_link_store_keeps_flags(self):
        # Unlike STP, the single store keeps NZCV, so a comparison may come before it.
        ops = ("subsImm", 1, 31, 0, 5, 0), push, pop, ("csinc", 1, 31, 0, 31, 0), ret
        self.assertIn("5#64", model(proof(16, *ops)))

    def test_only_the_link_pair(self):
        other = "Only|only"
        for why, size, ops in [
                (other, 32, (("strPre", 1, -32, 31, 30), ("ldrPost", 1, 32, 31, 30), ret)),
                (other, 16, (("strPre", 1, -16, 31, 19), ("ldrPost", 1, 16, 31, 19), ret)),
                (other, 16, (push, ("ldrPost", 1, 16, 31, 1), ret)),
                ("strPre is supported on SP only", 0, (("strPre", 1, 8, 1, 0), ret)),
                ("x30", 16, (push, ("movz", 1, 0, 1, 30), up, ret)),
                ("uninitialized", 16, (push, ("ldrU", 1, 1, 31, 1), pop, ret)),
                ("uninitialized", 16, (down, pop, ret)),
                ("full 64-bit", 16, (("strPre", 0, -16, 31, 30), up, ret)),
                ("uses 16 bytes below SP, the header says 32", 32, (push, pop, ret)),
                ("uses 16 bytes below SP, the header says 0", 0, (push, pop, ret))]:
            with self.subTest(why=why, ops=ops), self.assertRaisesRegex(ValueError, why):
                proof(size, *ops)

    def test_link_words(self):
        rows = [decode("leaf", i, w, ALL_ENCODINGS) for i, w in
                enumerate((0xf81f0ffe, 0x91000400, 0xf84107fe, 0xd65f03c0))]
        self.assertEqual([(r.tag, *r.fields) for r in rows[::2]],
                         [("strPre", 1, 496, 31, 30), ("ldrPost", 1, 16, 31, 30)])

    def test_computed_spill(self):
        # The sum goes through a slot, while its register is overwritten.
        text = proof(16, down, ("addShift", 1, 0, 1, 0, 0, 0), ("strU", 1, 1, 31, 0),
                     ("movz", 1, 0, 7, 0), ("ldrU", 1, 1, 31, 0), up, ret, regs=(0, 1))
        self.assertIn("let v1 : BitVec 64 :=", model(text))
        self.assertTrue(model(text).rstrip().endswith("v1"))
        self.assertIn("(Transfer.loadX _)", text)
        self.assertIn("FrameSlots.lower sp0", text)
        self.assertIn("FrameSlots.move sp5", text)

    def test_overwritten_slot(self):
        text = proof(16, down, ("strU", 1, 0, 31, 0), ("strU", 1, 1, 31, 0), ("strU", 1, 0, 31, 1),
                     ("ldrU", 1, 0, 31, 0), up, ret, regs=(0, 1))
        self.assertTrue(model(text).rstrip().endswith("x1"))
        self.assertIn("FrameSlots.carry slot2_0", text)
        self.assertNotIn("FrameSlots.carry slot3_0", text)

    def test_zero_register(self):
        text = proof(16, down, ("strU", 1, 0, 31, 31), ("ldrU", 1, 0, 31, 0), up, ret)
        self.assertTrue(model(text).rstrip().endswith("0#64"))

    def test_each_branch_reads_its_own_slot(self):
        text = proof(16, down, ("strU", 1, 0, 31, 1), ("cbz", 1, 2, 0), ("strU", 1, 0, 31, 0),
                     ("ldrU", 1, 0, 31, 0), up, ret, regs=(0, 1))
        defs = model(text)
        self.assertIn("def onFall (x0 _x1 : BitVec 64) : BitVec 64 :=\n  x0", defs)
        self.assertIn("def onTaken (_x0 x1 : BitVec 64) : BitVec 64 :=\n  x1", defs)
        self.assertEqual(text.count("have spEnd"), 2)

    def test_each_step_holds_for_any_state(self):
        rows = listing(down, ("strU", 1, 0, 31, 0), ("cbz", 1, 2, 0), ("strU", 1, 0, 31, 0),
                       ("ldrU", 1, 0, 31, 0), up, ret)
        abi = Interface(0, 0, frame=16)
        program = compose(rows, inputs=compose_inputs(rows, abi))
        for path in program.paths:
            text = program.render(path)
            later = path.words[:path.before_ret]
            self.assertEqual(re.findall(r"have part(\d+) \(a : StateSnap\)", text), [str(i) for i in later])
            body = text.split("have part")[1:]
            for i, part in zip(later, body, strict=True):
                # The proof of the step names no concrete state.
                inner = part.split(f"obtain ⟨v{i},r{i},a{i},s{i},h{i}⟩ := part{i}")[0]
                self.assertNotRegex(inner, r"after\d+|_after")
            branch, target = path.edges[0]
            self.assertIn(f"RecordedContractN plan E P 1 (site img {branch}) (site img {target})", text)

    def test_reject(self):
        for why, size, ops in [
                ("uses 16 bytes below SP, the header says 32. Write frame 16", 32, (save, restore, ret)),
                ("uses 16 bytes below SP, the header says 0. Write frame 16", 0, (save, restore, ret)),
                # The first excess is 32 bytes. The report names all 48.
                ("uses 48 bytes below SP, the header says 16. Write frame 48", 16,
                 (("subImm", 1, 31, 31, 32, 0), down, up, ("addImm", 1, 31, 31, 32, 0), ret)),
                ("uses 0 bytes below SP, the header says 16", 16, (("addImm", 1, 0, 0, 1, 0), ret)),
                ("uses 32 bytes below SP", 16, (("stpPre", 1, -4, 19, 31, 30), ("ldpPost", 1, 4, 19, 31, 30), ret)),
                ("uninitialized", 16, (down, ("ldrU", 1, 0, 31, 0), up, ret)),
                ("x19", 16, (down, ("strU", 1, 0, 31, 19), ("movz", 1, 0, 1, 19), up, ret)),
                ("external access", 16, (down, ("ldrU", 1, 0, 0, 0), up, ret)),
                # A saved register is not an argument.
                ("undeclared operands", 16, (save, ("addImm", 1, 0, 19, 1, 0), restore, ret))]:
            with self.subTest(why=why), self.assertRaisesRegex(ValueError, why):
                proof(size, *ops)

    def test_two_branches_with_a_frame(self):
        """The block proofs do not know frames yet, and the path proofs know one branch."""
        two = (save, ("cbz", 1, 3, 0), ("cbz", 1, 2, 0), ("addImm", 1, 0, 0, 1, 0), restore, ret)
        with self.assertRaisesRegex(ValueError, "word 2 cbz .*a function with a stack frame may have one conditional"):
            proof(16, *two)
        bit = (save, ("tbz", 0, 3, 2, 0), ("addImm", 1, 0, 0, 1, 0), restore, ret)
        with self.assertRaisesRegex(ValueError, "word 1 tbz .*a function with a stack frame may have one conditional"):
            proof(16, *bit)

    def test_sp_load_without_a_frame(self):
        rows = listing(("ldrU", 1, 0, 31, 0), ret)
        for inputs in (None, {0: "x"}):
            with self.assertRaisesRegex(ValueError, "ldrU needs an ordinary base"):
                compose(rows, inputs=inputs)

    def test_contract(self):
        text = spec(listing(save, restore, ret), Interface(0, 0, frame=16))
        for part in ("⟨0, none, 0, 16⟩", "ByteBudget E s (bottom s) abi.frame →",
                     "abi.frame ≤ s.regs.SP_EL0.toNat ∧ s.regs.SP_EL0.toNat ≤ 2^55",
                     "Recorded plan E (stackScope s) steps s dst",
                     "Versions.Effect (initial s).V V (bottom s) abi.frame",
                     "atState s g s.regs.SP_EL0 none V u"):
            self.assertIn(part, text)
        for bad in (8, -16, 16.0):
            with self.assertRaises(ValueError):
                Interface(0, 0, frame=bad)
        with self.assertRaisesRegex(ValueError, "scalar interface"):
            Interface(0, 0, 1, frame=16)

    def test_register_reads_as_arguments(self):
        """Lean parses `f x[0]'h` only with parentheses around the read."""
        g = "(path0.after0 img (initial s)).g"
        for text, expected in ((f"{g}[0] + {g}[1]", f"{g}[0] + {g}[1]"),
                               (f"BitVec.sshiftRight {g}[0] 3", f"BitVec.sshiftRight ({g}[0]) 3"),
                               (f"f {g}[0] {g}[1]", f"f ({g}[0]) ({g}[1])"),
                               (f"({g}[0] <<< 3)", f"({g}[0] <<< 3)")):
            with self.subTest(text=text):
                self.assertEqual(grouped(text), expected)

    def test_frameless_text_is_unchanged(self):
        rows = listing(("addImm", 1, 0, 0, 1, 0), ret)
        text = spec(rows, Interface(0, 0))
        self.assertNotIn("bottom", text)
        self.assertNotIn("ByteBudget", text)
        self.assertNotIn("FrameSlots", proof(0, ("addImm", 1, 0, 0, 1, 0), ret))
        program = compose(listing(("addImm", 1, 0, 0, 1, 0), ("addImm", 1, 0, 0, 1, 0), ret))
        self.assertNotIn("have part", program.render(program.paths[0]))
