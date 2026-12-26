# SPDX-License-Identifier: Apache-2.0
"""What a user reads when a function or a certify line is refused. The code is from compiled functions."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from . import compose, linked, matrix
from ..encodings import BY_HAND, PROTECTION, decode, protection
from ..kernel_encodings import ALL_ENCODINGS

ARRAY = "certify Demo.f (xs : roArray {} @ x0 length x1) returns x0 frame 0 keeps abi\n{}  models m\n"
FOLD = "  loop xs.prefix p => m p\n"
# rustc 1.99.1, opt-level=1: the largest of 32-bit elements. X9 holds the bytes that remain.
BYTES = (0xB4000141, 0xD37EF429, 0x2A1F03E8, 0xB840440A, 0x6B08015F, 0x1A888148, 0xF1001129, 0x54FFFF81,
         0x2A0803E0, 0xD65F03C0, 0x2A1F03E8, 0x2A0803E0, 0xD65F03C0)
# The same compiler and level: whether all bytes are zero, four at a time and the rest one by one.
UNROLLED = (0xB4000161, 0xF2400429, 0xAA0003E8, 0x540000C0, 0xAA0003E8, 0x3840150A, 0x3500028A, 0xF1000529,
            0x54FFFFA1, 0xF100103F, 0x54000062, 0x52800020, 0xD65F03C0, 0x8B010009, 0x3940010A, 0x3500016A,
            0x3940050A, 0x3500012A, 0x3940090A, 0x350000EA, 0x39400D0A, 0x350000AA, 0x91001108, 0xEB09011F,
            0x54FFFEC1, 0x17FFFFF2, 0x2A1F03E0, 0xD65F03C0)
# gcc -O1: a CRC with a table of 16 words.
LOOKUP = (0xB4000261, 0xAA0003E2, 0x8B010004, 0x12800000, 0x90000003, 0x910A2063, 0x91004063, 0x38401441,
          0x4A000021, 0x92400C20, 0xB8607860, 0x4A411001, 0x92400C20, 0xB8607860, 0x4A411000, 0xEB04005F,
          0x54FFFEE1, 0x2A2003E0, 0xD65F03C0, 0x12800000, 0x17FFFFFD)
# Bytes copied to 32-bit elements, with ldrsb w4, [x1, x3].
COPY = (0xB40000E2, 0xD2800003, 0x38E36824, 0xB8237804, 0x91000463, 0xEB03005F, 0x54FFFF81, 0xD65F03C0)
# gcc 13.3 -O1: the sum of the 32-bit field scale over the records whose tag is k, with ldrsw x1, [x3, #4] at word 11.
RECORD = (0xB40001C1, 0xAA0003E3, 0x8B011004, 0xD2800000, 0x14000004, 0x91004063, 0xEB04007F, 0x54000100, 0xB9400061,
          0x6B02003F, 0x54FFFF61, 0xB9800461, 0x8B010000, 0x17FFFFF8, 0xD2800000, 0xD65F03C0)
ADRP, RET = 0x90000001, 0xD65F03C0


class RefusalTests(unittest.TestCase):
    def reason(self, certify, *words, layout="layout Demo from image using AAPCS64\n"):
        """The front half of a run, up to the first command."""
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            source, report = out / "Input.lean", {"sources": {}, "commands": {}}
            source.write_text("abbrev U := BitVec 64\nabbrev U32 := BitVec 32\nabbrev U8 := BitVec 8\n" + layout + certify)
            fn = linked._function("f", 0x4000, words, ()) if words else None
            with (patch.object(linked, "load_image", return_value={"f": fn}),
                  patch.object(matrix, "record_command", side_effect=RuntimeError("nothing was refused"))):
                matrix.run_case(out / "f.elf", source, 1, out, "Test", out / "gen", report)
            return report["reason"]

    def test_loops(self):
        for certify, words, reason in (
                (ARRAY.format("U32", FOLD), BYTES, "The loop counts x9 down by 4, which often is the number of bytes"),
                (ARRAY.format("U8", ""), UNROLLED, "expected one loop, found 2. Often the compiler has unrolled"),
                (ARRAY.format("U8", FOLD), LOOKUP, "the address at word 10 depends on a register that the tool cannot follow")):
            with self.subTest(reason=reason):
                self.assertIn(reason, self.reason(certify, *words))

    def test_sentence_about_the_count(self):
        """gcc -O2, `for (unsigned i = 0; i < n; i++) d[i] += 7`: cbz w1, then add x2, x0, w1, uxtw #2."""
        certify = "certify Demo.f (d : rwArray U32 @ x0 length x1) returns void frame 0 keeps abi\n  models m\n"
        code = (0x340000E1, 0x8B214802, 0xB9400001, 0x11001C21, 0xB8004401, 0xEB02001F, 0x54FFFF81, RET)
        says = "The count in x1 seems to be read as 32 bits, but length x1 means all 64 bits. Use size_t for the count."
        with patch.object(matrix.elfwords, "read", return_value=(None, {"f": (0x4000, code)})):
            reason = self.reason(certify, *code)
        self.assertIn("cannot compute the end of this loop", reason)
        self.assertTrue(reason.endswith(f"not a fault found in your function. {says}"), reason)

    def test_a_refusal_names_the_way_by_hand(self):
        """Only a refusal before the proof. After an open goal or a fault in the author file the next step is another one."""
        page = (Path(matrix.__file__).parents[3] / "docs/by-hand/README.md").read_text()
        self.assertIn("### Before you stop\n", page)
        self.assertIn('"Before you stop" in docs/by-hand/README.md', matrix.NOT_THE_END)
        for more in ({}, {"abi": "structwrite"}, {"by_hand": True}):
            lines = matrix.summary(dict(status="gap", stage="generate", reason="why", **more)).split("\n")
            self.assertTrue(lines[0].endswith("why"))
            self.assertEqual(lines[1:], [matrix.NOT_THE_END])
        for other in (dict(status="invalid", stage="author syntax", reason="why"), dict(status="command_failed", stage="Gen.Image"),
                      dict(status="command_failed", stage="Author", first_error="why")):
            self.assertNotIn(matrix.NOT_THE_END, matrix.summary(other))
        # tools/open_door has a step for paciasp, autiasp and bti. It refuses the others, too, so there the lines would lead nowhere.
        self.assertEqual({PROTECTION[word].split()[0] for word in BY_HAND}, {"paciasp", "autiasp", "bti"})
        for word, name in PROTECTION.items():
            with self.subTest(name=name):
                said = matrix.summary(dict(status="gap", stage="generate", reason=f"instruction 1 of f is {protection(word)}"))
                self.assertIn("-mbranch-protection=none", said)
                self.assertEqual(word in BY_HAND, matrix.NOT_THE_END in said)

    def test_addresses(self):
        scalar = "certify Demo.f (x : U @ x0) returns x0 frame 0 keeps abi\n  models m\n"
        self.assertIn("declare it with roTable", self.reason(scalar, ADRP, RET))
        self.assertIn("Often this is a local array", compose.address_reason("addImm"))

    def test_signed_elements(self):
        # The proof of this form reads every element with zeros above it.
        copy = ("certify Demo.f (d : woArray U32 @ x0 length x2) (s : roArray U8 @ x1 length x2)\n"
                "  returns void disjoint d s frame 0 keeps abi\n  models m\n")
        signed = self.reason(copy, *COPY)
        self.assertIn("the code extends an element with its sign", signed)
        self.assertNotIn("its sign", self.reason(copy, *COPY[:2], 0x38636824, *COPY[3:]))  # ldrb w4, [x1, x3]

    def test_signed_record_field(self):
        # A loop over records refuses every load that advances the pointer, so it gets no advice to use one (R1).
        layout = ("layout Demo from image using AAPCS64\n"
                  "  record Pair stride 16 [tag : U32 @ 0, scale : U32 @ 4, value : I64 @ 8]\n")
        certify = ("certify Demo.f (rows : roArray Pair @ x0 length x1)\n"
                   "  (k : U32 @ x2) returns x0 frame 0 keeps abi models total\n")
        signed = self.reason(certify, *RECORD, layout=layout)
        self.assertIn("Loops of this form support only loads that extend with zeros", signed)
        self.assertNotIn("post-index", signed)
        # The same loop with ldr x1, [x3, #8], the unsigned load of value, is not refused at all.
        self.assertEqual(self.reason(certify, *RECORD[:11], 0xF9400461, *RECORD[12:], layout=layout),
                         "nothing was refused")

    def test_vector_words(self):
        for word, vector in ((0x6F00E400, True), (0x4EA16C42, True), (0x3DC00000, True), (0xFC408400, True),
                             (0x1E222820, True), (0x9BC17C00, False), (0xD4000001, False)):
            with self.subTest(word=hex(word)):
                self.assertEqual(bool(matrix.vector(f"unsupported or ambiguous walker form at f[3] {word:#010x}")), vector)
        self.assertEqual(matrix.vector("another reason"), "")

    def test_divisions(self):
        # udiv x0, x1, x2; sdiv w0, w1, w2; smulh x0, x1, x2 decode since D4298.
        for word, tag in ((0x9AC20820, "udiv"), (0x1AC20C20, "sdiv"), (0x9B427C20, "smulh")):
            self.assertEqual(decode("f", 4, word, ALL_ENCODINGS).tag, tag)
            self.assertEqual(matrix.vector(f"unsupported or ambiguous walker form at f[4] {word:#010x}"), "")

    def test_signed_post_index(self):
        # ldrsb x1, [x2], #1; ldrsh x1, [x2], #2; ldrsw x1, [x2], #4; ldrsb w1, [x2], #1 now decode.
        for word, tag in ((0x38801441, "ldrsbPost"), (0x78802441, "ldrshPost"), (0xB8804441, "ldrswPost"),
                          (0x38C01441, "ldrsbPost")):
            self.assertEqual(decode("f", 4, word, ALL_ENCODINGS).tag, tag)
        # ldrsb w4, [x1, #1]! still does not, and the message says why.
        pre = matrix.vector("unsupported or ambiguous walker form at f[4] 0x38c01c24")
        self.assertIn("This instruction extends an element with its sign and moves the pointer before", pre)
        self.assertNotIn("only loads that extend with zeros", pre)
        # ldrb w4, [x1], #1; ldr x4, [x1], #8; ldrsb w4, [x1, x3]; ldursb w4, [x1, #1]; ldaddal w1, w2, [x0]
        # and, as R2 found, the unallocated LDRSW with bit 22 set, post- and pre-index: 0xB8C01441, 0xB8C01C41.
        for word in (0x38401424, 0xF8408424, 0x38E36824, 0x38C01024, 0xB8E10002, 0xB8C01441, 0xB8C01C41):
            self.assertEqual(matrix.vector(f"unsupported or ambiguous walker form at f[4] {word:#010x}"), "")

    def test_certify_line_without_its_first_bracket(self):
        """D3929: three of 35 author files of tasks-745b broke the line before the first bracket."""
        from . import typed_spec
        head = "layout Demo from image using AAPCS64\n"
        with self.assertRaises(Exception) as caught:
            typed_spec.declarations(head + "certify Demo.f\n  (x : U @ x0) returns x0 frame 0 keeps abi\n")
        self.assertIn("the certify line has no argument. Put the first one on the same line, as in `certify Demo.f "
                      "(x : U @ x0) ...`. You can break the line after its first bracket. A function without arguments "
                      "is not supported.", str(caught.exception))
        with self.assertRaises(Exception) as caught:
            typed_spec.declarations(head + "certify Demo.count returns U @ x0 frame 0 keeps abi\n")
        self.assertIn("as in `certify Demo.count (x : U @ x0) ...`", str(caught.exception))
        with self.assertRaises(Exception) as caught:
            typed_spec.declarations(head + "certify Other.f (x : U @ x0) returns x0 frame 0 keeps abi\n")
        self.assertIn("expected a function of the declared layout", str(caught.exception))
        self.assertEqual(typed_spec.declarations(head + "certify Demo.f (x : U @ x0)\n  returns x0 frame 0 keeps abi\n"),
                         ("Demo", ("f",)))

    def test_declarations(self):
        self.assertIn("(k : U @ x2), and write k.setWidth 32", self.reason(
            "certify Demo.f (xs : roArray U32 @ x0 length x1) (k : U32 @ x2) returns x0 frame 0 keeps abi\n"
            "  loop xs.prefix p => m p k\n  models m\n"))
        layout = "layout Demo from image using AAPCS64\n  record Row stride 16 [n : U32 @ 0, price : U64 @ 8]\n"
        line = "certify Demo.f (rows : roArray Row @ x0 length x1){} returns x0 frame 0 keeps abi\n  models m\n"
        reason = self.reason(line.format(""), layout=layout)
        self.assertIn("a loop over records needs a selector", reason)
        self.assertIn("An argument added only for the tool does not help", reason)
        # A line with a selector and another fault does not get this advice.
        reason = self.reason(line.format(" (k : U64 @ x2)"), layout=layout)
        self.assertIn("expected one record layout and selector fold", reason)
        self.assertNotIn("needs a selector", reason)
