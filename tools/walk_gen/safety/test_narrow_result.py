"""Results of 8 and 16 bits: the header, the statement and the line in the pass message."""
import unittest

from . import exit_spec, matrix, result_regs, typed_spec

HEADER = ("layout Demo from image using AAPCS64\ndef m (x : BitVec 64) : BitVec 64 := x\n"
          "certify Demo.f (x : U @ x0) returns {} frame 0 keeps abi\n  models m by\n  rfl\n")


class NarrowResultTests(unittest.TestCase):
    # R3 633d, after reader no. 31: a pass must also warn if the return type is larger than the clause.
    U8 = ("This pass checks only the low 8 bits of X0. Bits 8 to 63 of X0 are not checked. If your return type has more "
          "than 8 bits, such as `uint16_t` or `int`, the caller reads bits that this pass has not checked. Then use "
          "`returns U16`, `returns U32` or `returns x0`. ")
    U16 = ("This pass checks only the low 16 bits of X0. Bits 16 to 63 of X0 are not checked. If your return type has more "
           "than 16 bits, such as `int` or a pointer, the caller reads bits that this pass has not checked. Then use "
           "`returns U32` or `returns x0`. ")
    U32 = ("This pass checks only W0, the low 32 bits of X0. Bits 32 to 63 of X0 are not checked. If your return type has "
           "more than 32 bits, such as `uint64_t` or a pointer, the caller reads bits that this pass has not checked. Then "
           "use `returns x0`. ")
    STRUCT = "If your function returns a small struct, another field can be there."

    def read(self, result):
        return typed_spec.interfaces(HEADER.format(result))[1]["f"]

    def test_header(self):
        for result, bits in (("x0", 64), ("U32 @ x0", 32), ("U16 @ x0", 16), ("U8 @ x0", 8)):
            with self.subTest(result):
                self.assertEqual(self.read(result).result_bits, bits)
                self.assertEqual(self.read(result).scalar_type, f"BitVec 64 → BitVec {bits}")

    def test_other_names_are_refused(self):
        for result in ("I8 @ x0", "I16 @ x0", "I32 @ x0", "U4 @ x0", "U64 @ x0", "bool @ x0"):
            with self.subTest(result), self.assertRaisesRegex(ValueError, "use the U type of the same width"):
                self.read(result)

    def test_searches_keep_their_signed_name(self):
        """A search has its own header. There I32 stays accepted, and the new names are not."""
        text = HEADER.replace("(x : U @ x0)", "(xs : roArray U8 @ x0 length x1)").replace("\\n  models", " models")
        self.assertTrue(exit_spec.matches(text.format("I32 @ x0")))
        self.assertEqual(matrix.form(text.format("I32 @ x0")), "search")
        for name in ("U8", "I8"):
            with self.subTest(name), self.assertRaisesRegex(ValueError, "U32 @ xN or I32 @ xN"):
                exit_spec.interfaces(text.format(name + " @ x0"))

    def test_low_bits(self):
        self.assertEqual(typed_spec.narrowed("p", 64), "p")
        for bits in (8, 16, 32):
            self.assertIn(f"extractLsb' 0 {bits})", typed_spec.narrowed("p", bits))

    def test_message(self):
        """W0 has 32 bits, so the line may not call the low 8 bits W0."""
        for bits, first, after in (
                (8, self.U8, result_regs.BOOL), (16, self.U16, " " + result_regs.BYTE),
                (32, self.U32, " " + result_regs.BYTES + result_regs.BYTES_USE)):
            report = {"accepted": {"certificates": [1], "interface": [f"certifyDemo.f(x:U@x0)returnsU{bits}@x0frame0"]}}
            self.assertEqual(matrix.narrow(report), first + self.STRUCT + after + "\n")

    def test_message_for_two_functions_and_for_a_search(self):
        two = {"accepted": {"certificates": [1, 2], "interface": [
            "certifyDemo.mix8(x:U@x0)returnsU8@x0frame0", "certifyDemo.g(x:U@x0)returnsU32@x1frame0"]}}
        other = self.U32.replace("W0", "W1").replace("X0", "X1").replace("x0", "x1")
        self.assertEqual(matrix.narrow(two), "For mix8, t" + self.U8[1:] + self.STRUCT + result_regs.BOOL + "\nFor g, t" + other[1:] + self.STRUCT
                         + " " + result_regs.BYTES + result_regs.BYTES_USE + "\n")
        search = {"abi": "search", "accepted": {"certificates": [1], "interface": [
            "certifyDemo.find(a:roArrayU8@x0lengthx2)returnsU32@x0frame0"]}}
        self.assertEqual(matrix.narrow(search), self.U32 + self.STRUCT + " " + result_regs.BYTES + "\n")

    def test_model_of_another_type(self):
        """Lean's words for a uint8_t function whose model gives U32. The goals behind this error have a hole."""
        first = ("error: Author.lean:8:0: Type mismatch\n  m\nhas type\n  U32 → U32 → U32\n"
                 "but is expected to have type\n  U32 → U32 → U8\n")
        second = ("error: Author.lean:9:9: Application type mismatch: The argument\n  m\nhas type\n  U32 →\n    U8\n"
                  "but is expected to have type\n  BitVec 32 → BitVec 8\nin the application\n  prove m\n")
        goal = "error: Author.lean:8:0: unsolved goals\n⊢ BitVec.extractLsb' 0 8 a = sorry () a"
        self.assertEqual(matrix.wrong_type(first + second + goal, ["m"]), ["m", "U32 → U32 → U32", "U32 → U32 → U8"])
        self.assertEqual(matrix.wrong_type(second + goal, ["m"]), ["m", "U32 → U8", "BitVec 32 → BitVec 8"])
        self.assertIsNone(matrix.wrong_type(first, ["other"]))
        self.assertIsNone(matrix.wrong_type(goal, ["m"]))
        shown = matrix._summary({"status": "command_failed", "stage": "Author", "attempt": 1,
                                "wrong_type": ["m", "U32 → U32", "U32 → U8"]})
        self.assertIn("It is U32 → U32, and the certify line needs U32 → U8.", shown)
        self.assertNotIn("pass 2", shown)
        self.assertNotIn("In your file", shown)

    def test_a_width_under_another_name(self):
        """The author's U8 is BitVec 32. Without the sentence, `U32 → U8` looks right to them."""
        text = "abbrev U8 := BitVec 32  -- a byte\nabbrev U32 := BitVec 32\n/- abbrev U32 := BitVec 5 -/\ndef m (a : U32) : U8 := a\n"
        self.assertEqual(matrix.other_widths("U32 → U8", "BitVec 32 → BitVec 8", text), [("U8", 32)])
        self.assertEqual(matrix.other_widths("U32 → U8", "BitVec 32 → BitVec 32", text), [])
        self.assertEqual(matrix.other_widths("BitVec 32 → BitVec 16", "BitVec 32 → BitVec 8", text), [])
        self.assertEqual(matrix.other_widths("U32", "BitVec 32 → BitVec 8", text), [])
        shown = matrix._summary({"status": "command_failed", "stage": "Author", "attempt": 1,
                                "wrong_type": ["m", "U32 → U8", "BitVec 32 → BitVec 8"], "other_widths": [("U8", 32)]})
        self.assertIn("and the certify line needs BitVec 32 → BitVec 8. In your file, `U8` stands for `BitVec 32`. "
                      "Look first which width your function really returns,", shown)


if __name__ == "__main__":
    unittest.main()
