# SPDX-License-Identifier: Apache-2.0
"""Vector registers in the tools for proofs by hand. Python only, no Lean."""
import contextlib
import io
from pathlib import Path
import re
import tempfile
import unittest
from unittest import mock

from tools.open_door import check, listing, paths, vectors
from tools.open_door.test_open_door import program
from tools.walk_gen.encodings import decode

ROOT = Path(__file__).resolve().parents[2]
RET, ADD = 0xD65F03C0, 0x8B010000
# word: form, registers, base, offset, bytes; compared with GNU objdump
KNOWN = {
    0xAD400420: ("ldpV", ["q0", "q1"], 1, 0, 32),            # ldp q0, q1, [x1]
    0xAD000400: ("stpV", ["q0", "q1"], 0, 0, 32),            # stp q0, q1, [x0]
    0x6D7F27E8: ("ldpV", ["d8", "d9"], 31, -16, 16),         # ldp d8, d9, [sp, #-16]
    0x3DC00020: ("ldrU", ["q0"], 1, 0, 16),                  # ldr q0, [x1]
    0x3D800000: ("strU", ["q0"], 0, 0, 16),                  # str q0, [x0]
    0xFD400420: ("ldrU", ["d0"], 1, 8, 8),                   # ldr d0, [x1, #8]
    0x3D400420: ("ldrU", ["b0"], 1, 1, 1),                   # ldr b0, [x1, #1]
    0x3CDF0020: ("ldur", ["q0"], 1, -16, 16),                # ldur q0, [x1, #-16]
    0xBC001000: ("stur", ["s0"], 0, 1, 4),                   # stur s0, [x0, #1]
}
# Near neighbours that must stay without a name: reserved sizes, LDP into one register twice, write-back, register offset, arithmetic.
OTHERS = {0x7DC00020: "size 1 with the high bit", 0xED400420: "opc 3", 0xAD400020: "ldp q0, q0", 0x3CC10420: "ldr q0, [x1], #16", 0xACC10420: "ldp q0, q1, [x1], #32",
          0x6DBF27E8: "stp d8, d9, [sp, #-16]!", 0x3CE26820: "ldr q0, [x1, x2]", 0x6E221C20: "eor v0.16b, v1.16b, v2.16b"}


def described(*words):
    with tempfile.TemporaryDirectory() as folder:
        elf = Path(folder) / "p.elf"
        elf.write_bytes(program({"f": words}))
        return listing.describe(elf, "f")


class VectorTests(unittest.TestCase):
    def test_the_six_forms(self):
        for word, (form, names, base, offset, size) in KNOWN.items():
            row = vectors.decode(3, word)
            self.assertEqual((form, names, (base, size, (31,), offset, None), (4,)),
                             (row.form, vectors.registers(row), vectors.memory(row), row.targets), hex(word))
        self.assertEqual({k[0] for k in KNOWN.values()}, set(vectors.FORMS))

    def test_everything_else_has_no_name(self):
        for word, what in OTHERS.items():
            self.assertIsNone(vectors.decode(0, word), what)
            self.assertIsNone(described(word, RET)[1], what)

    def test_no_word_is_both_an_ordinary_and_a_vector_instruction(self):
        for word in KNOWN:
            with self.assertRaises(ValueError):          # Also: the tool for certificates still refuses them.
                decode("f", 0, word)
        for word in (0xF9400020, 0xA9400420, 0xF8410020, ADD, RET):
            self.assertIsNone(vectors.decode(0, word))

    def test_the_library_has_the_names(self):
        text = (ROOT / "CertiFFI/Card/Walk/Listing.lean").read_text() + (ROOT / "CertiFFI/Card/Walk/VecOp.lean").read_text()
        theorems = (ROOT / "CertiFFI/Card/Entry/CallSafety/SimdSteps.lean").read_text()
        for form in vectors.FORMS:
            self.assertRegex(text, rf"(?m)^  \| {form} :")
            self.assertRegex(theorems, rf"(?m)^theorem {form} ")

    def test_listing(self):
        report, text = described(0xAD400420, 0xAD000400, RET)
        self.assertIn("| 0 => .ldpV ⟨2, 0, 1, 1, 0⟩\n  | 1 => .stpV ⟨2, 0, 1, 0, 0⟩\n", text)
        self.assertIn("def width (_ : Nat) : Nat := 1\n", text)               # Claim.align gives 1 for a vector register.
        self.assertIn("| 0 => .vec (.ldrU ⟨0, 1, 0, 1, 0⟩)", described(0x3DC00020, 0x3D800000, RET)[1])
        self.assertEqual({"store": False, "base": "x1", "offset": 0, "index": None, "bytes": 32, "element": 16, "registers": ["q0", "q1"], "base_moves_by": None},
                         report["instructions"][0]["data"])
        self.assertEqual([], report["instructions"][0]["writes"])             # No ordinary register.

    def test_only_the_claim_for_vector_registers_fits(self):
        forms = {f["form"].split("Claim.")[1]: f for f in described(0xAD400420, 0xAD000400, RET)[0]["forms"]}
        self.assertEqual(["Memory.WorksVector"], [n for n, f in forms.items() if f["fits"] != "no"])
        self.assertIn("instruction 0 uses one", forms["Memory.Works"]["why"][0])
        said = " ".join(forms["Memory.WorksVector"]["must_check"])
        for part in ("may run vector instructions", "double, float, a vector or a struct made of these", "a caller of the function needs this claim text"):
            self.assertIn(part, said)
        self.assertNotIn("Memory.WorksVector", {f["form"].split("Claim.")[1] for f in described(ADD, RET)[0]["forms"]})

    def written(self, *words):
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "p.elf"
            elf.write_bytes(program({"f": words}))
            lines, target = paths.write(elf, "f", [], folder)
            return lines, target.read_text()

    def test_paths_writes_one_step_for_each(self):
        lines, text = self.written(*KNOWN, RET)
        self.assertEqual([f"vector{i}" for i in range(len(KNOWN))], [line.split(":")[0] for line in lines])      # No way with only the return.
        for i, (word, (form, *_)) in enumerate(KNOWN.items()):
            row = vectors.decode(i, word)
            self.assertIn(f"\n  | {i} => {vectors.operand(row)}\n", text)
            self.assertEqual(1, text.count(f"\nnamespace vector{i}\n"))
            self.assertIn(f"  SimdRecord.{form} (sz := ", vectors.step(i, row))
        self.assertNotIn(".vector ", text)
        self.assertEqual(1, text.count("theorem keeps :"))
        self.assertIn("(stack : stackOK x.core.sp 31)", vectors.step(0, vectors.decode(0, 0x6D7F27E8)))
        self.assertNotIn("stack :", vectors.step(0, vectors.decode(0, 0xAD400420)))

    def test_ways_end_before_a_vector_instruction(self):
        lines, text = self.written(ADD, 0x3DC00020, ADD, ADD, 0x3D800000, ADD, RET)
        self.assertEqual(["path0: from 0 to the vector instruction 1, instructions 0; no branch", "path1: from 2 to the vector instruction 4, instructions 2 3; no branch",
                          "path2: from 5 to return at 6, instructions 5 6; no branch", "vector1: from 1 to 2, instruction 1 (ldrU q0)",
                          "vector4: from 4 to 5, instruction 4 (strU q0)"], lines)
        self.assertEqual(3, text.count("theorem body "))
        self.assertNotIn("SimdSteps", self.written(ADD, RET)[1])                     # Without vector registers the file is as before.

    def test_a_loop_through_one_needs_no_cut(self):
        lines, _ = self.written(ADD, 0x3DC00020, 0xB5FFFFC2, RET)                    # 2: cbnz x2, 0
        self.assertEqual(["path0", "path1", "path2", "vector1"], [line.split(":")[0] for line in lines])
        self.assertIn("from 2 to cut 0", lines[1] + lines[2])

    def test_flags_are_kept_over_one(self):
        cmp, cbz, csel = 0xF100007F, 0xB4000043, 0x9A820000                          # cmp x3, #0; cbz x3, +2; csel x0, x0, x2, eq
        rows = [vectors.decode(i, w) or paths.decode("f", i, w, paths.ENCODINGS) for i, w in enumerate((cmp, cbz, 0x3DC00020, csel, RET))]
        self.assertEqual(frozenset({1}), paths.program(rows, [0, 2, 3], frozenset({2})).keep_flags)
        with self.assertRaisesRegex(ValueError, "inside a way"):
            paths.program(rows, [0])

    def test_a_caller_of_one(self):
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "p.elf"
            elf.write_bytes(program({"g": (0x3DC00020, 0x3D800000, RET), "f": (ADD, 0x97FFFFFC, ADD, RET)}))      # f: add; bl g; add; ret
            lines, target = paths.write(elf, "f", [], folder, callees=["g"])
            self.assertEqual(["path0", "path1", "call at 1", "VECTOR REGISTERS"], [line.split(":")[0] for line in lines])
            self.assertIn("f reaches functions that use them: g.", lines[-1])
            example = lines[-1].rsplit(" ", 1)[1]
            self.assertTrue((check.ROOT / example / "Proof.lean").is_file(), example)
            text = target.read_text()
            self.assertEqual((1, 1, 0), (text.count("theorem keeps :"), text.count("import CertiFFI.Card.Entry.CallSafety.SimdSteps\n"), text.count("namespace vector")))

    def test_an_example_for_them(self):
        self.assertEqual("copy4", paths.closest(listing.rows_of("f", (0xAD400420, 0xAD000400, RET))[0]))

    def test_check_asks_what_the_function_returns(self):
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "p.elf"
            elf.write_bytes(program({"f": (0x3DC00020, 0x3D800000, RET), "g": (ADD, RET)}))
            def ends(name, *more):
                argv = ["check", "--elf", str(elf), "--function", name, "--dir", folder, *more]
                with mock.patch("sys.argv", argv), contextlib.redirect_stderr(io.StringIO()) as err, self.assertRaises(SystemExit) as end:
                    check.main()
                return f"{end.exception} {err.getvalue()}"
            self.assertIn("add --result none, --result integer or --result pointer", ends("f"))
            self.assertIn("missing", ends("f", "--result", "none"))           # It goes on, to the files that are not there.
            self.assertIn("missing", ends("g"))
            for other in ("double", "float", "vector"):
                self.assertIn("invalid choice", ends("f", "--result", other))

    def test_check_also_asks_if_a_called_function_uses_them(self):
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "p.elf"
            elf.write_bytes(program({"g": (0x3DC00020, 0x3D800000, RET), "f": (0x97FFFFFD, RET)}))          # f: bl g
            with mock.patch("sys.argv", ["check", "--elf", str(elf), "--function", "f", "--dir", folder, "--callee", "g"]), \
                 self.assertRaisesRegex(SystemExit, "f reaches g, and there vector registers are used.*add --result none"):
                check.main()

    def test_an_assumed_function_may_not_use_them(self):
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "p.elf"
            for word in KNOWN:
                elf.write_bytes(program({"g": (word, RET), "f": (0x97FFFFFE, RET)}))
                with self.assertRaisesRegex(SystemExit, "--assumed g: instruction 0 of g: it loads or stores a vector register"):
                    check.follow(elf, ["g"], ["g"])
            elf.write_bytes(program({"g": (0xF9400020, RET), "f": (0x97FFFFFE, RET)}))      # ldr x0, [x1]: no vector register.
            self.assertEqual({"g": ([], [0], True)}, check.follow(elf, ["g"], ["g"]))

    def test_the_words_of_check(self):
        works, vector = (check.CLAIMS + n for n in ("Memory.Works", "Memory.CertifiedVector"))
        self.assertEqual([], check.vector_lines(works, [], None))
        self.assertEqual([], check.vector_lines(works, ["g"], "none"))        # Proved: V0 to V31 are as before.
        said = " ".join(check.vector_lines(vector, ["f"], "none"))
        for part in ("d8 to d15", "v0 to v7, v16 to v31 and the upper halves of v8 to v15", "also of secret data", "--result: none", "most kernel code is not",
                     "Nobody has checked this against the declaration", "returns double, float, a vector or a struct made of these, this result says nothing about it"):
            self.assertIn(part, said)
        own = " ".join(check.vector_lines("", ["g"], "none"))
        self.assertIn("Your statement is not the library's claim", own)
        self.assertNotIn("needs this claim text", own)
        self.assertIn("needs this claim text", said)
        self.assertIn("Interrupted calls", " ".join(check.limits(vector)))

    def test_the_judge_knows_the_claims(self):
        text = (ROOT / "tools/open_door/judge.lean").read_text()
        yes, no = (re.search(rf"def {n} : List Name :=\n(.*?)\.map", text, re.S)[1] for n in ("withCallees", "notWithCallees"))
        self.assertTrue("`Memory.WorksVector" in yes and "`Memory.CertifiedVector" in yes and "`Memory.SatisfiableVector" in no)


if __name__ == "__main__":
    unittest.main()
