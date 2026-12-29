# SPDX-License-Identifier: Apache-2.0
"""The statement for interrupted runs is read from the generated Spec."""
from pathlib import Path
from types import SimpleNamespace
import re
import unittest
from unittest.mock import patch

from ..encodings import decode
from . import certification, interrupted, test_known_call as known, test_known_return as returning
from .call_graph import calls
from .compose import ENCODINGS, _step
from .linked import _function
from .compose import BY_HAND
from .step_table import TABLE

ADD1, RET, cert = known.ADD1, known.RET, known.cert
LISTINGS = {**known.KnownCallTests.NESTED, "same": (0x1030, (ADD1, ADD1, RET))}
TEXT = cert("bump") + cert("thrice") + cert("again", known.KnownCallTests.PAIR) + cert("same")


def functions(listings):
    pcs = {n: pc for n, (pc, _) in listings.items()}
    entries = {pc: {n} for n, pc in pcs.items()}
    out = {}
    for n, (pc, words) in listings.items():
        rows = [decode(n, i, w, ENCODINGS) for i, w in enumerate(words)]
        out[n] = _function(n, pc, tuple(words), calls(n, rows, pc, pcs, entries))
    return out


class InterruptedTests(unittest.TestCase):
    def setUp(self):
        self.functions = functions(LISTINGS)
        self.image = known.KnownCallTests().generate(LISTINGS, TEXT)["Image"]

    def modules(self, image=None):
        return interrupted.emit(image or self.image, self.functions, "Test", "Demo", "Test.Author")

    def emit(self, image=None):
        """The text of both modules. The first one does not see the author's file."""
        modules, gaps = self.modules(image)
        return modules.get("Retry", "") + modules.get("Interrupted", ""), gaps

    def test_only_the_last_step_sees_the_author(self):
        modules, _ = self.modules()
        self.assertEqual(list(modules), ["Retry", "Interrupted"])
        self.assertNotIn("Author", modules["Retry"])
        self.assertNotIn("certified", modules["Retry"])
        self.assertIn("\nimport Test.Gen.Image\n", modules["Retry"])
        last = modules["Interrupted"].split("import Test.Author\n")[1]
        for name in re.findall(r"[\w.]*\bDemo\.[\w.]+", last):
            self.assertTrue(name.startswith("_root_."), name)
        self.assertNotRegex(last, r"\b(open|namespace|def)\b")
        self.assertEqual(set(interrupted.statements(modules["Retry"], "Test.Demo")), set(LISTINGS))

    def test_statement(self):
        text, gaps = self.emit()
        self.assertEqual(gaps, {})
        # The author's file is used, not changed. The library brings the signer modules only here.
        self.assertIn("import CertiFFI.Card.Entry.CallSafety.RetryCalls\nimport Test.Gen.Image\n", text)
        # Without calls no call module is imported.
        self.functions = {n: self.functions[n] for n in ("bump", "same")}
        alone = self.emit()[0]
        self.assertIn("import CertiFFI.Card.Entry.CallSafety.RetryPlan\nimport Test.Gen.Image\n", alone)
        self.assertNotIn("RetryPlan.both", alone)
        for fn in LISTINGS:
            self.assertEqual(text.count(f"theorem _root_.Demo.{fn}.interrupted :"), 1)
            self.assertIn(f"interruptedOf _root_.Demo.{fn}.certified", text)
        # Same entry conditions and result as Spec, plus the new conditions.
        self.assertIn("""    Loaded img accessPlan E →
    E.Safe →
    CodeDet E.code →
    At E (site img 0) s →
    E.ret.toNat < 2^55 →
    s.regs.gpr[30] = E.ret →
    (∀ p w, E.code p w → ∀ i < 4, declared (p + BitVec.ofNat 64 i)) →
    Interrupted.Entry declared kernel s →
    Interrupted.Outcome launch declared kernel E s (fun dst => Done s (f s.regs.gpr[0]) dst)""", text)

    def test_table_at_any_byte_address(self):
        """A 64-bit table that is read by whole words only may start anywhere, so its loads are listed at alignment 1."""
        header = "layout Demo from image using AAPCS64\ndef f (t : List (BitVec 64)) := t[1]?.getD 0\n"
        words = (0xF9400400, RET)  # ldr x0, [x0, #8]
        fn = _function("f", 0x1000, words, calls("f", [decode("f", i, w, ENCODINGS) for i, w in enumerate(words)],
                                                 0x1000, {"f": 0x1000}, {0x1000: {"f"}}))
        self.assertEqual(fn.widths, (8, 1))
        text = header + ("certify Demo.f (t : roTable (BitVec 64) @ x0 fixed 2) returns x0 frame 0 keeps abi\n"
                         "  models f\n")
        with patch.object(certification.linked, "load_image", lambda *_: {"f": fn}):
            image = certification.generate(None, text, "Test")
            functions = certification.listings(None, text, ["f"])
        self.assertIn("def width (_ : Nat) : Nat := 1\n", image["Paths"])
        self.assertEqual(functions["f"].widths, (1, 1))
        modules, gaps = interrupted.emit(image["Image"], functions, "Test", "Demo", "Test.Author")
        self.assertEqual(gaps, {})
        self.assertIn("Replayable (.ldrU ⟨1, 1, 0, 0⟩) 1 := by replay_row", modules["Retry"])

    def test_direct_entry(self):
        """The certificate is used where every step clears the branch type. The statement does not say so."""
        text = self.emit()[0]
        hyps = " ".join(f"(by clear_entry h{i})" for i in range(6))
        self.assertIn(f"(spec.2 accessPlan (Interrupted.cleared E) s {hyps})", text)
        self.assertEqual(text.count("(Interrupted.cleared E) s "), len(LISTINGS))
        for part in text.split("def InterruptedSpec")[1:]:
            self.assertNotIn("clear", part[:part.index("theorem interruptedOf")])

    def test_rows(self):
        text = self.emit()[0]
        same = text[text.index("namespace Test.Demo.same\n"):]
        # Two equal instructions share one proof. Every position has one.
        self.assertEqual(same.count("by replay_row"), 2)
        self.assertIn("  | 0, _ => fun h => retry0 h\n  | 1, _ => fun h => retry0 h\n  | 2, _ => fun h => retry1 h\n"
                      "  | _ + 3, h => absurd h", same)

    def test_saved_pair(self):
        """The save of a register pair is listed at 16 bytes. Its retry proof is made at 8."""
        words = (0xA9BF7BFD, 0xA8C17BFD, RET)  # stp x29, x30, [sp, #-16]!; ldp x29, x30, [sp], #16
        fn = _function("f", 0x1000, words, ())
        self.assertEqual(fn.widths, (16, 8, 1))
        text = interrupted._rows(fn)
        self.assertIn("Replayable (.stpPre ⟨1, 126, 30, 31, 29⟩) 16 := RetryPlan.ofHalf (by replay_row)", text)
        self.assertIn("Replayable (.ldpPost ⟨1, 2, 30, 31, 29⟩) 8 := by replay_row", text)

    def test_calls_join_all_plans(self):
        text = self.emit()[0]
        again = text[text.index("namespace Test.Demo.again\n"):text.index("end Test.Demo.again\n")]
        self.assertIn("Linked img jointPlan E →", again)
        self.assertNotIn("accessPlan E", again)
        order = self.image[self.image.index("namespace Test.Demo.again\n"):].split("def jointPlan : AccessPlan := ")[1]
        order = order.split("\n")[0].replace("KnownCall.both", "RetryPlan.both").replace("accessPlan", "retries")
        self.assertIn(f"code (fun _ h => h.elim) {order} entry", again)

    def test_missing_form(self):
        with patch.object(interrupted, "PLAIN", interrupted.PLAIN - {"addImm"}):
            text, gaps = self.emit()
        # The message names the function that contains the instruction, also for its callers.
        self.assertEqual(text, "")
        self.assertEqual({n: (g.function, g.word, g.instruction.split(", ")[1]) for n, g in gaps.items()},
                         {"bump": ("bump", 0, "addImm"), "thrice": ("bump", 0, "addImm"),
                          "again": ("bump", 0, "addImm"), "same": ("same", 0, "addImm")})
        # A user can look up the word itself in a listing.
        self.assertEqual(gaps["again"].instruction, f"{self.functions['bump'].words[0]:#010x}, addImm")
        with patch.object(interrupted, "PLAIN", interrupted.PLAIN - {"addShift"}):
            text, gaps = self.emit()
        self.assertEqual(set(gaps), {"thrice", "again"})
        self.assertIn("theorem _root_.Demo.bump.interrupted", text)
        self.assertNotIn("Demo.thrice", text)

    def test_every_recorded_form_is_listed(self):
        plain, memory, none = interrupted.PLAIN, interrupted.MEMORY, interrupted.NO_RETRY
        self.assertFalse(plain & memory or plain & none or memory & none)
        recorded = {t for t, e in TABLE.items() if e.mode != "system"} - {"br", "blr"}
        # `paths` writes the step of CLZ, but a CLZ that is cut off has no retry proof, and it has no row in the Lean table.
        self.assertEqual(recorded, plain | memory | none | BY_HAND | {"clz"})
        self.assertNotIn("clz", plain | memory | none | BY_HAND)
        self.assertEqual(interrupted.row_gap(SimpleNamespace(tag="clz", fields=(0, 1, 2)), 8), "no retry proof for this instruction")
        # `load_image` refuses these, and they have no row in the Lean table.
        self.assertFalse(BY_HAND & interrupted.LOOKUP)
        for tag in BY_HAND:
            self.assertTrue(interrupted.no_entry(SimpleNamespace(tag=tag, fields=()), 1))

    def test_forms_without_retry_proof_are_refused(self):
        self.assertEqual(interrupted.NO_RETRY, {"ldrsbPost", "ldrshPost", "ldrswPost"})
        for tag in interrupted.NO_RETRY:
            for width in (1, 2, 4, 8, 16):
                with self.subTest(tag=tag, width=width):
                    self.assertEqual(interrupted.row_gap(SimpleNamespace(tag=tag, fields=(0, 1, 2, 3)), width),
                                     "no retry proof for this instruction")

    def test_the_table_is_the_one_in_lean(self):
        """`retryOk` in RetryLookup.lean decides. The names here are only for the message."""
        text = (Path(__file__).parents[3] / "CertiFFI/Card/Entry/CallSafety/RetryLookup.lean").read_text()
        body = text[text.index("def retryOk"):text.index("theorem retryOf")]
        rows = dict(re.findall(r"^  \| \.(\w+)[^=]*=> (.*)$", body, re.M))
        self.assertEqual(set(rows), interrupted.LOOKUP)
        for tag, test in rows.items():
            with self.subTest(tag):
                if tag in interrupted.PLAIN:
                    self.assertEqual(test, "true")
                # Lean names an alignment only where one can be missing: not for one byte, nor for loads of 4 and 8 bytes.
                gaps = [w for w in (1, 2, 4, 8) if interrupted.no_entry(self.row(tag), w)]
                self.assertEqual(bool(gaps), "∣ d" in test and tag not in ("strbU", "strbPost", "strbPre", "sturb", "strbReg"))

    def test_what_the_table_rejects_is_refused_earlier(self):
        """The generator refuses each case that `retryOk` rejects, so every certified function can have the second theorem.
        This is why no complete run shows a pass without the paragraph INTERRUPTED RUNS.
        If one of these is accepted some day, the guide must say which functions have none."""
        ret = 0xD65F03C0
        for text, word in (("ldr x0, [x0], #8", 0xF8408400), ("str x0, [x0], #8", 0xF8008400), ("str x0, [x0, #8]!", 0xF8008C00),
                           ("ldp x0, x0, [x1]", 0xA9400020), ("ldp x0, x1, [x0], #16", 0xA8C10400),
                           ("stp x0, x1, [x0], #16", 0xA8810400), ("stp x0, x1, [x0, #-16]!", 0xA9BF0400),
                           ("register offset, option 0", 0xF8620820), ("sb", 0xD50330FF), ("mrs x0, nzcv", 0xD53B4200),
                           ("br x1", 0xD61F0020), ("blr x1", 0xD63F0020), ("ldp x0, x1, [x0, #16]!", 0xA9C10400),
                           ("ldp x0, x0, [x1, #16]!", 0xA9C10020), ("ldr x0, [x0, #8]!", 0xF8408C00), ("ldrb w0, [x0, #1]!", 0x38401C00),
                           ("ldrh w0, [x0, #2]!", 0x78402C00), ("strb w0, [x0, #1]!", 0x38001C00), ("strh w0, [x0, #2]!", 0x78002C00),
                           ("strh w0, [x0], #2", 0x78002400), ("bti c", 0xD503245F),
                           ("paciasp", 0xD503233F), ("autiasp", 0xD50323BF)):
            with self.subTest(text), self.assertRaises(ValueError):
                _function("f", 0x1000, (word, ret), ())
        # clz x0, x1: loading accepts it for the proofs by hand; `compose` refuses it, so no certificate has it.
        f = _function("f", 0x1000, (0xDAC01020, ret), ())
        self.assertEqual(f.rows[0].tag, "clz")
        with self.assertRaisesRegex(ValueError, "no recorded step theorem for clz"):
            _step(0, f.rows[0])
        self.assertEqual(interrupted.row_gap(f.rows[0], f.widths[0]), "no retry proof for this instruction")
        self.assertIsNotNone(interrupted.no_entry(f.rows[0], f.widths[0]))
        for text, word in (("ldp w0, w1, [x2]", 0x29400440), ("ldrh w0, [x1]", 0x79400020), ("str x0, [x1]", 0xF9000020),
                           ("strh w0, [x1]", 0x79000020), ("ldr x0, [x1, x2]", 0xF8626820), ("ldp x0, x1, [x2, #16]!", 0xA9C10440),
                           ("ldr x0, [x1, #8]!", 0xF8408C20), ("ldrh w0, [x1, #2]!", 0x78402C20), ("strh w0, [x1], #2", 0x78002420),
                           ("ldurh w0, [x1, #-2]", 0x785FE020), ("sturh w0, [x1, #-2]", 0x781FE020), ("udiv x0, x1, x2", 0x9AC20820),
                           ("smulh x0, x1, x2", 0x9B427C20), ("eon x0, x1, x2", 0xCA220020)):
            with self.subTest(text):
                f = _function("f", 0x1000, (word, ret), ())
                self.assertIsNone(interrupted.no_entry(f.rows[0], f.widths[0]))

    @staticmethod
    def row(tag):
        """The instruction with registers of 32 bits (the first field is 0), all different."""
        for n in range(2, 8):
            row = SimpleNamespace(tag=tag, fields=tuple(range(n)))
            try:
                interrupted.memory(row)
                return row
            except ValueError:
                pass
        return SimpleNamespace(tag=tag, fields=())

    def test_alignment(self):
        def gap(tag, width, *fields):
            return interrupted.row_gap(SimpleNamespace(tag=tag, fields=fields), width)
        self.assertIsNone(gap("ldrU", 1, 1, 3, 1, 0))
        self.assertIsNone(gap("ldur", 1, 1, 7, 1, 0))
        self.assertIsNone(gap("strU", 8, 1, 3, 1, 0))
        self.assertIsNone(gap("stpPre", 16, 1, 126, 30, 31, 29))
        self.assertIsNone(gap("strPre", 8, 1, 496, 31, 30))  # STR X30, [SP, #-16]!
        self.assertIn("8-byte elements at alignment 4", gap("strPre", 4, 1, 496, 31, 30))
        self.assertIn("8-byte elements at alignment 1", gap("strU", 1, 1, 3, 1, 0))
        self.assertIn("2-byte elements at alignment 1", gap("ldrhU", 1, 3, 1, 0))
        self.assertIn("8-byte elements at alignment 4", gap("strReg", 4, 1, 2, 3, 1, 1, 0))
        self.assertIn("no retry proof", gap("mrs", 1))

    def test_call_that_returns(self):
        # The caller continues after its BL. Both ways to save X30 have a retry proof.
        link = (0xF81F0FFE, returning.TRIPLE, returning.b(2, 0x1010, 0x1000, link=True), 0xF84107FE, RET)
        for name, top in (("pair", returning.once(0x1010)), ("x30 alone", (0x1010, link))):
            with self.subTest(name):
                listings = {**returning.BUMP, "top": top}
                image = returning.KnownReturnTests().image(listings, cert("bump") + returning.framed("top", 16))
                modules, gaps = interrupted.emit(image, functions(listings), "Test", "Demo", "Test.Author")
                text = modules["Retry"] + modules["Interrupted"]
                self.assertIn("theorem _root_.Demo.bump.interrupted", text)
                self.assertEqual(gaps, {})
                self.assertIn("theorem _root_.Demo.top.interrupted", text)
                self.assertIn("RetryPlan.both retries _root_.Test.Demo.bump.retries", text)

    def test_unexpected_spec(self):
        for old, new in (("    Loaded img plan E → E.Safe →", "    E.Safe → Loaded img plan E →"),
                         ("(E : Env) (s : State),", "(E : Env) (s : State) (kernel : Nat),"),
                         ("∃ dst, Run E steps s dst", "∃ dst, Run E 7 s dst"),
                         ("def Spec (img", "def Spec' (img")):
            self.assertIn(old, self.image)
            with self.subTest(new), self.assertRaises(ValueError):
                self.emit(self.image.replace(old, new))


if __name__ == "__main__":
    unittest.main()
