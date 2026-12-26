# SPDX-License-Identifier: Apache-2.0
"""The messages about structs, and how matrix.py treats a file that declares one."""
from pathlib import Path
import re
import struct
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from ..compose_cases import listing
from . import certification, linked, matrix, struct_spec, struct_text, test_premises, wraps
from .compose import ENCODINGS

TOKEN = "  struct Token size 24 [kind : U8 @ 0, len : U32 @ 4, pos : U64 @ 8, line : U16 @ 16]\n"
HIST = "  struct Hist size 40 [n : U64 @ 0, bin : U32[8] @ 8]\n"
LINE = "  struct Line size 20 [fromX \"from.x\" : I32 @ 0, toX \"to.x\" : I32 @ 8]\n"
LEN = "def tokenLen : Option Token → BitVec 32 | some t => t.len | none => 0\n"


def author(structs, header, model="tokenLen", defs=LEN):
    return (f"layout Demo from image using AAPCS64\n{structs}{defs}certify Demo.f {header} frame 0 keeps abi models "
            f"{model}\n")


def report(text, unread=()):
    abi = struct_spec.interfaces(text)[1]["f"]
    return dict(stage="complete", status="pass", abi="struct", structs=struct_text.record("f", abi) | dict(unread=list(unread)),
                accepted={"certificates": [{"theorem": "Demo.f.certified", "model": "tokenLen"}], "claims": ["f: compared"]})


def run(text, *ops, **options):
    """The report of a run that stops before Lean starts. The code is a list of steps, or the words that a compiler wrote."""
    words = ops if isinstance(ops[0], int) else tuple(row.word for row in listing(*ops, encodings=ENCODINGS))
    load = lambda *_, **__: {"f": linked._function("f", 0x1000, words, ())}  # An unknown word is refused here, as in a run.
    with TemporaryDirectory() as tmp, patch.object(linked, "load_image", side_effect=load):
        out = Path(tmp)
        (out / "Input.lean").write_text(text)
        found = {"sources": {}, "commands": {}}
        with patch.object(matrix, "record_command", side_effect=AssertionError("Lean was started")):
            matrix.run_case(out / "f.elf", out / "Input.lean", 1, out, "Test", out / "tmp", found, **options)
        return found, matrix.summary(found)


class StructTextTests(unittest.TestCase):
    def test_pass_of_token(self):
        text = matrix.summary(report(author(TOKEN, "(t : roStruct Token @ x0 or null) returns U32 @ x0"), ["t.kind"]))
        for line in (
                "- The caller must supply for t (x0): 0, or the address of 24 readable bytes of ordinary memory, a multiple of 8, "
                "ending at or below 2^55. All 24 bytes, also those that the function does not read. For any other address "
                "nothing is said. For 0 the model gets none, and nothing is read through the pointer.",
                "Layout used, from the `struct` line in your author file, not from your source. The numbers are bytes:\n"
                "  Token, size 24, alignment 8: kind 0, len 4-7, pos 8-15, line 16-17. In no field: 1-3, 18-23.\n"
                "A byte is in no field if the `struct` line names no field for it. If a byte is in no field of any struct of the "
                "call, its value does not change the part of the result that this pass checks.\n",
                struct_text.LOADS + "\n",
                "Pointer fields are numbers here. Nothing is said about the memory that they point to.",
                # The runner's own conditions, which name the structs in place of arrays.
                "- All pages of the code, and of the structs that the certify line declares, must already be in memory when "
                "the function is entered.\n",
                "- No other thread, other process, signal handler or device changes memory that the function reads or writes, or any other byte of its arrays, structs and tables.",
                "NOTES. In the generated proof no load reads t.kind. The certificate itself says only that all loads stay "
                "inside the struct.\n",
                "The tool does not compare this layout with your C or Rust type. The tool alone can miss a wrong size, a wrong "
                "type of a field or exchanged names. It only refuses machine code that contradicts the `struct` line, for example "
                "code that loads bytes that are in no field.\n",
                "So compile the assertion lines at the end of this message with your source. They compare the size and "
                "alignment of the struct, and the place and size of each field in the `struct` line. So they also find "
                "exchanged names of fields. They do not find a wrong "
                "sign or a field that you left out, nor in Rust a field that is not an integer. For a float or an array the certificate speaks "
                "about the raw bits. They also do not look at the parameters of your function. Compare them with the certify "
                "line yourself: each parameter must point to the struct that the certify line names for its register. The tool "
                "does not notice another struct with the same layout. A successful compile says nothing about an ELF file that was built from another source or with "
                "other flags. If you change the source or build again, run the tool again on the new file.\n",
                "If an assertion about a size, an offset or the alignment fails, the certificate is about another layout. "
                "Correct the `struct` line and run the tool again. In C, if only `field types` fails, a field is not an integer in your source, such as a `double`. The certificate then "
                "speaks about its raw bits. If a name is unknown, replace it by the name "
                "that your source gives to the same field. If your source has bit fields there, see \"Bit fields\" in "
                "docs/MATRIX.md. If Token has no typedef in C, put `typedef struct Token Token;` above the lines.",
                "A register has no sign. If the caller reads x0 as signed, compare the model with the signed value."):
            self.assertIn("\n" + line, text)
        # The order of the runner: the claim, the hints, what is proved, the conditions. The code comes last.
        places = [text.index(s) for s in ("PASS  ", matrix.PLACES, matrix.DEPENDS, struct_text.LOADS, "Layout used", matrix.TIME,
                                          "WHAT IS PROVED", "CONDITIONS, not checked", "The caller must supply",
                                          "ASSERTION LINES")]
        self.assertEqual(places, sorted(places))
        self.assertEqual(len(re.findall("No other thread|One thread", text)), 1)
        # A C programmer reads "header" as the .h file, which the tool never sees.
        self.assertNotIn("header", text)
        self.assertIn("ASSERTION LINES. Paste them below the type in your source, and compile with the same compiler and "
                      "flags. If C and Rust code share the type, compile both sets. The Rust type needs #[repr(C)]. "
                      f"W{struct_text.ORDER}\n", text)

    def test_words_of_the_table_in_other_cases(self):
        """The guide's table is searched for the words of the message, also if one byte is meant or no place is known."""
        token = "(t : roStruct Token @ x0) returns U32 @ x0"
        guide = (Path(__file__).resolve().parents[3] / "docs/MATRIX.md").read_text()
        for words, *ops in (("in no field of Token", ("ldrhU", 0, 0, 0)), ("the code writes", ("strbU", 0, 0, 31)),
                            ("the code writes", ("ldrU", 1, 1, 0, 1), ("strU", 0, 0, 1, 31))):
            with self.subTest(ops=ops):
                self.assertIn(f"| `{words}` |", guide)
                self.assertIn(words, run(author(TOKEN, token), *ops, ("ret", 30))[1])
        words = "needs an ordinary base and data register"
        self.assertIn(f"`{words}`", guide)
        self.assertIn(words, run(author(TOKEN, token), ("strU", 0, 3, 31, 0), ("ret", 30))[1])

    def test_exchanged_types_stop_the_run(self):
        structs = "  struct Point size 8 [x : I32 @ 0, y : I32 @ 4]\n  struct Size size 8 [w : I32 @ 0, h : I32 @ 4]\n"
        found, message = run(author(structs, "(p : roStruct Point @ x0) (s : roStruct Size @ x1) returns U32 @ x0", "gap",
                                    "def gap (size : Size) (pt : Point) : BitVec 32 := pt.x - size.w\n"),
                             ("ldrU", 0, 0, 0, 0), ("ret", 30))
        self.assertEqual((found["stage"], found["commands"]), ("declaration", {}))
        self.assertIn("The certify line passes Point, Size in this order, but `gap` takes Size, Point. Give both the same order",
                      message)

    def test_number_that_may_be_a_pointer(self):
        found = report(author(TOKEN, "(t : roStruct Token @ x0) (who : U64 @ x1) returns U32 @ x0"))
        for kind, wanted in (("U64", True), ("U", True), ("BitVec64", True), ("U32", False)):
            found["accepted"]["interface"] = [f"certifyDemo.f(t:roStructToken@x0)(who:{kind}@x1)returnsU32@x0frame0keepsabi"]
            self.assertEqual("If `who` is a pointer in your function, this pass is about the address, not about what is stored "
                             "there.\n" in matrix.summary(found), wanted, kind)

    def test_c_lines_tell_an_array_from_a_pointer(self):
        """sizeof(p) == 8 and sizeof(p[0]) == 1 also hold for a pointer to bytes. Compiled with gcc and clang once by hand."""
        abi = struct_spec.interfaces(author(HIST, "(h : roStruct Hist @ x0) returns U32 @ x0"))[1]["f"]
        lines = struct_text.c_lines(struct_text.record("f", abi)["layouts"])
        self.assertIn("!CF_PTR(((Hist *)0)->bin)", lines)
        self.assertNotIn("!CF_PTR(((Hist *)0)->n)", lines)

    def test_unread_fields_are_a_note(self):
        """No theorem states which fields are not read, so the line stands under NOTES, behind the other notes."""
        found = report(author(TOKEN + HIST, "(a : roStruct Token @ x0) (b : roStruct Hist @ x1) returns U32 @ x0"),
                       ["a.kind", "a.pos", "b.n"])
        found["wraps"] = dict(ran=False, reason="test")
        text = matrix.summary(found)
        self.assertNotIn("never reads", text)
        # If a and b are equal or overlap, a load of a.len reads bytes of b. So the line speaks about the pointer of the load.
        self.assertIn("\nNOTE  In the generated proof no load through a reads the fields kind or pos and no load through b reads "
                      "the field n. If two of the structs are the same or overlap, a load through another pointer can still read "
                      "these bytes. The certificate itself says only that all loads stay inside the structs.\n", text)
        alone = matrix.summary(report(author(TOKEN, "(t : roStruct Token @ x0) returns U32 @ x0"), ["t.kind"]) |
                               dict(wraps=dict(ran=False, reason="test")))
        self.assertIn("\nNOTE  In the generated proof no load reads t.kind. The certificate itself says only that all loads stay "
                      "inside the struct.\n", alone)
        places = [text.index(s) for s in (struct_text.LOADS, "NOTES. ", "NOTE  In the generated proof", "WHAT IS PROVED")]
        self.assertEqual(places, sorted(places))
        self.assertNotIn("In the generated proof", matrix.summary(found | dict(structs=found["structs"] | dict(unread=[]))))

    def test_two_structs(self):
        text = matrix.summary(report(author(
            TOKEN + HIST, "(a : roStruct Token @ x0) (b : roStruct Hist @ x1 or null) returns U32 @ x0")))
        self.assertIn("0 is not allowed: for a = 0 nothing is said, and the code may crash.", text)
        self.assertIn("For b = 0 the model gets none for b, and nothing is read through b.", text)
        self.assertIn("\n- a and b may be the same struct or overlap.\n", text)
        self.assertIn("\n  Hist, size 40, alignment 8: n 0-7, bin 8-39.\n", text)
        self.assertNotIn("in quotes", text)
        # With two pointers the message names the one that is 0.
        self.assertNotIn("through the pointer", text)

    def test_assertion_lines(self):
        layouts = report(author(HIST + LINE, "(h : roStruct Hist @ x0) (l : roStruct Line @ x1) returns x0"))[
            "structs"]["layouts"]
        c, rust = struct_text.c_lines(layouts), struct_text.rust_lines(layouts)
        for part in ("sizeof(Hist) == 40", "_Alignof(Hist) >= 8", "offsetof(Hist, bin) == 8", "sizeof(((Hist *)0)->bin) == 32",
                     "sizeof(((Hist *)0)->bin[0]) == 4", "CF_INT(((Hist *)0)->bin[0])",
                     "(CF_INT(((Hist *)0)->n) || CF_PTR(((Hist *)0)->n))", "offsetof(Line, to.x) == 8"):
            self.assertIn(part, c)
        for part in ("element(|t: &Hist| &t.bin) == 4", "width(|t: &Hist| &t.bin) == 32", "offset_of!(Line, from.x) == 0"):
            self.assertIn(part, rust)

    def test_exchanged_names(self):
        """The assertion lines ask for a place by the name in the source, so they find exchanged names, but not in quotes."""
        right, wrong, quoted = (struct_text.c_lines(report(author(
            f"  struct Box size 8 [{fields}]\n", "(b : roStruct Box @ x0) returns U32 @ x0"))["structs"]["layouts"])
            for fields in ("width : I32 @ 0, height : I32 @ 4", "height : I32 @ 0, width : I32 @ 4",
                           'height "width" : I32 @ 0, width "height" : I32 @ 4'))
        self.assertIn("offsetof(Box, width) == 0", right)
        self.assertIn("offsetof(Box, width) == 4", wrong)
        self.assertEqual(right, quoted)
        # Only a struct line with quoted names gets the words on them.
        text = matrix.summary(report(author(LINE, "(l : roStruct Line @ x0) returns U32 @ x0")))
        self.assertIn("So they also find exchanged names of fields, except where a field has its source name in quotes. They do "
                      "not find a wrong sign", text)

    def test_nothing_is_written(self):
        """A function in this form writes nothing. Its message says so and has no condition on written memory."""
        text = matrix.summary(report(author(TOKEN, "(t : roStruct Token @ x0) returns U32 @ x0")))
        self.assertIn(f"preserved. {struct_text.UNCHANGED}{matrix.NO_OTHER}\n", text)
        # NO_OTHER speaks of what others may write.
        self.assertNotIn("may write", text.replace(matrix.NO_OTHER, ""))

    def test_rust_without_repr(self):
        """The reason for repr(C) stands once: in the WARNING if the ELF names rustc, or else beside the assertion lines."""
        found = report(author(TOKEN, "(t : roStruct Token @ x0) returns U32 @ x0"))
        for rustc in (False, True):
            found["structs"]["rustc"] = rustc
            text = matrix.summary(found)
            self.assertEqual(text.count(struct_text.ORDER), 1)
            self.assertEqual("\n" + struct_text.RUSTC in text, rustc)
            self.assertEqual("needs #[repr(C)].\nC, with" in text, rustc)
            self.assertIn("The Rust type needs #[repr(C)].", text)
        self.assertIn("before you use this pass. If you add #[repr(C)], build again and run the tool on the new file.\n", text)
        self.assertLess(text.index("Layout used"), text.index(struct_text.RUSTC))
        self.assertLess(text.index(struct_text.RUSTC), text.index("The tool does not compare this layout"))

    def test_names_rustc(self):
        """Only the section .comment counts, not the same words in the data of the program."""
        words, names = b"rustc version 1.99.1\0", b"\0.comment\0.rodata\0.shstrtab\0"
        def elf(name):
            body = words + names
            header = b"\x7fELF\x02\x01\x01" + bytes(9) + struct.pack(
                "<HHIQQQIHHHHHH", 2, 183, 1, 0, 64, 120 + len(body), 0, 64, 56, 1, 64, 3, 2)
            rows = [(0,) * 10, (names.index(name), 1, 0, 0, 120, len(words), 0, 0, 1, 0),
                    (names.index(b".shstrtab"), 3, 0, 0, 120 + len(words), len(names), 0, 0, 1, 0)]
            return header + bytes(56) + body + b"".join(struct.pack("<IIQQQQIIQQ", *row) for row in rows)
        with TemporaryDirectory() as tmp:
            file = Path(tmp) / "f.elf"
            for data, wanted in ((elf(b".comment"), True), (elf(b".rodata"), False), (elf(b".comment")[:200], False),
                                 (elf(b".comment").replace(b"rustc", b"clang"), False), (b"", False)):
                file.write_bytes(data)
                self.assertIs(struct_text.names_rustc(file), wanted)
            self.assertFalse(struct_text.names_rustc(Path(tmp) / "none"))

    def test_bytes_in_no_field(self):
        """The sentence on bytes in no field stands only where there are such bytes."""
        for line, there in (("struct Box size 8 [a : U32 @ 0]", True), ("struct Box size 8 [a : U32 @ 0, b : U32 @ 4]", False)):
            text = matrix.summary(report(author(f"  {line}\n", "(b : roStruct Box @ x0) returns U32 @ x0")))
            self.assertEqual("A byte is in no field if" in text, there)

    def test_number_arguments(self):
        """`Claim.arg` takes the low bits and asks nothing of the others. For 64 bits there are no others."""
        box, other = "  struct Box size 4 [a : U32 @ 0]\n", "The other bits of the register may hold anything."
        for kind, bits in (("U8", 8), ("U16", 16), ("U32", 32), ("U64", 64), ("BitVec 32", 32)):
            text = matrix.summary(report(author(box, f"(b : roStruct Box @ x0) (n : {kind} @ x1) returns U32 @ x0")))
            self.assertEqual(re.findall(r"A number argument of (\d+) bits", text), [str(bits)])
            self.assertEqual(other in text, bits < 64)
            self.assertIn(f"An `int{bits}_t` fits, too. The model says whether", text)
        text = matrix.summary(report(author(box, "(b : roStruct Box @ x0) returns U32 @ x0")))
        self.assertNotIn("A number argument", text)

    def test_refusals(self):
        full = "(t : roStruct Token @ x0 or null) returns U32 @ x0"
        bare = full.replace(" or null", "")
        load, end = ("ldrU", 0, 1, 0, 0), ("ret", 30)
        for header, ops, expected in (
                (bare, [("cbz", 1, 3, 0), load, end, end],
                 "0x1000 cbz: the code tests whether t is 0, but the certify line does not allow 0. Write (t : "
                 "roStruct Token @ x0 or null); the model then gets an Option Token."),
                (full, [load, end], "0x1000 ldr: t can be 0 here, and the code loads from it. Remove \"or null\" if the "
                                    "caller must not pass 0."),
                (bare, [("ldrU", 0, 6, 0, 0), end], "0x1000 ldr: the code loads bytes 24 to 27 of t, but Token has only "
                                                    "24 bytes (0 to 23).")):
            with self.subTest(expected):
                found, text = run(author(TOKEN, header), *ops)
                self.assertEqual((found["status"], found["stage"]), ("gap", "generate"))
                self.assertTrue(text.startswith("Refused: Demo.f\n" + expected), text)

    def test_refused_headers(self):
        flag = "  struct Flag size 1 [on : Bool @ 0]\n"
        found, text = run(author(flag, "(f : roStruct Flag @ x0) returns U32 @ x0"), ("ret", 30))
        self.assertTrue(text.startswith("Refused: Demo.f\nFlag.on: unknown field type Bool. Expected U8, "), text)

    def test_layout_as_in_c(self):
        """What a C programmer writes first. Each answer says what to write."""
        for field, told in (("p : ptr @ 8", "such as U32[8]. For a pointer write U64."),
                            ("p : const char * @ 8", "For a pointer write U64."),
                            ("p : Bool @ 8", "For a bool write U8; the model must then agree with the code for all 256 values."),
                            ("p : U32 @ 2", "C usually puts padding before such a field. Compare the offset with your "
                                            "compiler.")):
            with self.subTest(field):
                text = run(author(f"  struct S size 16 [{field}]\n", "(s : roStruct S @ x0) returns U32 @ x0"), ("ret", 30))[1]
                self.assertTrue(text.startswith("Refused: Demo.f\nS") and text.endswith(told), text)
        text = run(author(TOKEN, "(t : roStruct struct Token @ x0) returns U32 @ x0"), ("ret", 30))[1]
        self.assertTrue(text.endswith("Leave out the word struct, for example (t : roStruct Token @ x0)."), text)

    def test_other_shapes_keep_their_texts(self):
        gap = ValueError("unsupported or ambiguous walker form at f[0] 0x69400001")
        self.assertIn("(ldpsw) loads two signed 32-bit values", struct_text.refusal(gap, "generate", None, "Demo.f"))
        self.assertEqual(matrix.vector(str(gap)), "")
        self.assertEqual((struct_text.hints(dict(abi="scalar")), struct_text.assertions(dict(abi="scalar"))), ("", ""))

    def test_rust_keyword_as_field(self):
        abi = struct_spec.interfaces(author("  struct Item size 8 [type : I32 @ 0, kind : I32 @ 4]\n",
                                            "(t : roStruct Item @ x0) returns U32 @ x0"))[1]["f"]
        layouts = struct_text.record("f", abi)["layouts"]
        rust = struct_text.rust_lines(layouts)
        self.assertIn("offset_of!(Item, r#type) == 0", rust)
        self.assertIn("&t.r#type) == 4", rust)
        self.assertIn("offset_of!(Item, kind) == 4", rust)
        self.assertNotIn("r#", struct_text.c_lines(layouts))

    def test_open_goal(self):
        abi = struct_spec.interfaces(author(TOKEN, "(t : roStruct Token @ x0) returns U32 @ x0"))[1]["f"]
        found = dict(status="command_failed", stage="Author", attempt=1, abi="struct",
                     value_goals="⊢ BitVec.setWidth 32 (Token.kind t) = Token.len t")
        found["structs"] = dict(bytes=struct_text.shown_bytes(abi, found["value_goals"]))
        self.assertTrue(matrix.summary(found).endswith("Token.len t\nBytes: kind 0, len 4-7."))
        # The goal of a complete run, as Lean printed it. The name before the dot is the pointer, not the struct.
        rect = "  struct Rect size 16 [left : I32 @ 0, top : I32 @ 4, right : I32 @ 8, bottom : I32 @ 12]\n"
        abi = struct_spec.interfaces(author(
            rect + TOKEN, "(r : roStruct Rect @ x0) (t : roStruct Token @ x1) returns U32 @ x0"))[1]["f"]
        self.assertEqual(struct_text.shown_bytes(abi, "⊢ r.right - r.left = r.left - r.right"), "left 0-3, right 8-11")
        self.assertEqual(struct_text.shown_bytes(abi, "⊢ r.right = t.len"), "Rect.right 8-11, Token.len 4-7")

    def test_a_goal_about_null_says_so(self):
        """The goal of a complete run was only `False`. The mark above it says which call it is about."""
        one = struct_spec.interfaces(author(TOKEN, "(t : roStruct Token @ x0 or null) returns U32 @ x0"))[1]["f"]
        head = "error: CertiFFI/Programs/M/Author.lean:10:0: unsolved goals\n"
        said = "This goal is about a call with t = 0 (NULL). There the model gets `none` for t."
        self.assertEqual(struct_text.null_goals(one, head + "case none\n⊢ False\n", "⊢ False"), said)
        found = dict(status="command_failed", stage="Author", attempt=1, abi="struct", value_goals="⊢ False",
                     structs=dict(null_goals=said))
        self.assertIn("\n⊢ False\n" + said, matrix.summary(found))
        some = "case some\nt : Token\n⊢ t.kind = t.len\n"
        self.assertEqual(struct_text.null_goals(one, head + some, "⊢ t.kind = t.len"), "")
        self.assertEqual(struct_text.null_goals(one, head + "case none\n⊢ False\n\n" + some, "⊢ False\n⊢ t.kind = t.len"),
                         "Goal 1 is about a call with t = 0 (NULL). There the model gets `none` for t.")
        self.assertEqual(struct_text.null_goals(one, head + "case none\n⊢ False\n\ncase none\n⊢ 1 = 2\n", "⊢ False\n⊢ 1 = 2"),
                         "Goals 1 and 2 are about calls with t = 0 (NULL). There the model gets `none` for t.")
        # An Option of the model itself: Lean lists t, so the pointer is not NULL here.
        for listed in ("t : Token", "n t : Token", "t✝ : Token"):
            self.assertEqual(struct_text.null_goals(one, head + f"case none\n{listed}\n⊢ False\n", "⊢ False"), "")
        # The log has other goals than the message, two arguments may be NULL, or none may: nothing is said.
        self.assertEqual(struct_text.null_goals(one, head + "case none\n⊢ False\n", "⊢ False\n⊢ False"), "")
        two = "(t : roStruct Token @ x0 or null) (u : roStruct Token @ x1 or null) returns U32 @ x0"
        for header in (two, "(t : roStruct Token @ x0) returns U32 @ x0"):
            abi = struct_spec.interfaces(author(TOKEN, header))[1]["f"]
            self.assertEqual(struct_text.null_goals(abi, head + "case none\n⊢ False\n", "⊢ False"), "")

    def test_unknown_field(self):
        text = author(TOKEN, "(t : roStruct Token @ x0) returns U32 @ x0", defs="def tokenLen (t : Token) := t.size\n")
        hint = struct_spec.field_hint(text, "error: Invalid field `size`: The environment does not contain `Prod.size`")
        found = dict(status="command_failed", stage="Author", attempt=1, abi="struct", author_errors="Author-errors.txt",
                     structs=dict(hint=hint))
        self.assertEqual(matrix.summary(found), "Author check failed.\nNo struct of your layout has a field size. Token has "
                         "kind, len, pos, line.\nLean's own text is in Author-errors.txt.")

    def test_request(self):
        """The examples have full names. `nullCase1` is not `nullCase1Case`, and the claim is that of the library."""
        abi = struct_spec.interfaces(author(TOKEN, "(t : roStruct Token @ x0 or null) returns U32 @ x0"))[1]["f"]
        self.assertEqual(matrix.witnessed("struct", abi), ("structCase", "nullCase1"))
        self.assertEqual(matrix.claim_request("struct", {"f": abi}, ["f"]), (set(), {"f": ("struct", [], 32, [])}))

    def test_generated_modules(self):
        _, header, ops = test_premises.SHAPES["struct"]
        made = test_premises.generate(header, ops)
        self.assertIn("public import CertiFFI.Card.Entry.CallSafety.StructRead", made["Image"])
        abi = struct_spec.interfaces(test_premises.HEAD + header)[1]["f"]
        self.assertEqual(struct_text.unread(abi, made["Image"]), ["t.kind", "t.pos", "t.line"])
        fn = linked._function("f", 0x80001000, tuple(r.word for r in listing(*ops, encodings=ENCODINGS)), ())
        with patch.object(linked, "load_image", return_value={"f": fn}):
            made = certification.generate(None, test_premises.HEAD + header, "Check", author_module="Check.Author")
        self.assertEqual(sorted(made), ["Cases", "Image", "Paths", "Witnesses"])
        self.assertIn("import CertiFFI.Card.Entry.CallSafety.PlatformStruct", made["Cases"])
        self.assertIn("nullCase1.witnessed", made["Witnesses"])

    def test_guide(self):
        """The section of docs/MATRIX.md quotes the tool: its example, its messages, its limits."""
        guide = (Path(__file__).resolve().parents[3] / "docs/MATRIX.md").read_text()
        section = re.search(r"(?ms)^## Structs behind pointers, read only\n.*?(?=^## )", guide)[0]
        example, second = re.findall(r"```lean\n(.*?)```", section, re.S)
        both = struct_spec.interfaces(second)[1]["width_from"]
        self.assertEqual([(p.name, p.reg, p.null) for p in both.structs], [("r", 0, False), ("q", 1, True)])
        # What the guide says about names and results.
        for name in ("left", "right", "type", "size", "next", "data"):
            self.assertNotIn(name, struct_spec.WORDS)
        named = re.search(r"Lean uses these itself: (.*?)\.", section)[1]
        self.assertLessEqual(set(re.findall(r"`(\w+)`", named)), struct_spec.WORDS)
        with self.assertRaisesRegex(ValueError, "the result type I32 is not supported"):
            struct_spec.interfaces(example.replace("returns U32", "returns I32"))
        self.assertNotIn("header", section)
        made = report(example.replace("Demo.token_len", "Demo.f"), ["t.kind", "t.pos", "t.line"])
        made["accepted"].update(interface=["certifyDemo.f(t:roStructToken@x0ornull)"], limits=[dict(symbol="f", constant=3, each=0)])
        said = matrix.summary(made | dict(wraps=dict(ran=False, reason="test")))
        for sentence in ("If an assertion about a size, an offset or the alignment fails, the certificate is about another "
                         "layout.", "In C, if only `field types` fails, a field is not an integer in your source, such as a "
                         "`double`. The certificate then speaks about its raw bits."):
            self.assertIn(sentence, said)
            self.assertIn(sentence, section)
        self.assertIn(': field types");', said)
        layout, caller, limits = re.findall(r"```text\n(.*?)```", section, re.S)
        for line in (*caller.splitlines(), *limits.splitlines()):
            self.assertIn(line, said)
        # The layout that clang prints is the one that the example declares.
        token = struct_spec.interfaces(example)[1]["token_len"].structs[0].struct
        self.assertEqual([(int(at), name) for at, name in re.findall(r"(\d+) \|   \w+ (\w+)", layout)],
                         [(f.offset, f.name) for f in token.fields])
        self.assertIn(f"[sizeof={token.size}, align={token.align}]", layout)
        # Each refusal in the table is the one that such a program gets, in the same order.
        end, load = ("ret", 30), ("ldrU", 0, 1, 0, 0)
        one, both = "(t : roStruct {} @ x0{}) returns {}", "(a : roStruct Token @ x0) (b : roStruct Token @ x1) returns U32 @ x0"
        acc = "  struct Acc size 8 [id : I32 @ 0, bal : I16 @ 4]\n"
        rgba = "  struct Rgba size 4 [r : U8 @ 0, g : U8 @ 1, b : U8 @ 2, a : U8 @ 3]\n"
        token, null = one.format("Token", "", "U32 @ x0"), one.format("Token", " or null", "U32 @ x0")
        programs = (
            (TOKEN, token, ("cbz", 1, 2, 0), load, end), (TOKEN, null, load, end), (TOKEN, token, ("ldrU", 0, 0, 0, 0), end),
            (TOKEN, token, ("ldrU", 0, 6, 0, 0), end), (TOKEN, token, ("strU", 0, 1, 0, 31), end),
            (TOKEN, token, ("ldrU", 1, 1, 0, 0), ("ldrU", 0, 6, 0, 0), end),
            (acc, one.format("Acc", "", "x0"), ("ldrshU", 0, 2, 0, 0), end),
            (rgba, one.format("Rgba", "", "U32 @ x0"), ("ldrU", 0, 0, 0, 0), end),
            (HIST, "(t : roStruct Hist @ x0) (i : U @ x1) returns U32 @ x0", ("addShift", 1, 0, 1, 0, 0, 0), load, end),
            # What clang -O2 makes of (q ? q->right : r->right) - r->left.
            ("  struct Rect size 16 [left : I32 @ 0, top : I32 @ 4, right : I32 @ 8, bottom : I32 @ 12]\n",
             "(r : roStruct Rect @ x0) (q : roStruct Rect @ x1 or null) returns U32 @ x0",
             ("subsImm", 1, 31, 1, 0, 0), ("ldrU", 0, 0, 0, 9), ("csel", 1, 1, 0, 0, 8),
             ("ldrU", 0, 2, 8, 8), ("subShift", 0, 0, 9, 0, 8, 0), ("ret", 30)),
            (TOKEN, both, ("subsShift", 1, 0, 1, 0, 0, 31), ("condBranch", 2, 0), load, end))
        # Two more messages name a limit of the tool. The code is what gcc 13.3 -O2 makes of these C functions:
        # if (a->tv_sec != b->tv_sec) return a->tv_sec < b->tv_sec; return a->tv_nsec < b->tv_nsec;
        # return __atomic_load_n(&a->ready, __ATOMIC_ACQUIRE);
        limits = (
            ("  struct timespec size 16 [tv_sec : I64 @ 0, tv_nsec : I64 @ 8]\n",
             "(a : roStruct timespec @ x0) (b : roStruct timespec @ x1) returns U32 @ x0", 0xf9400003, 0xf9400022, 0xeb02007f,
             0x54000081, 0xf9400402, 0xf9400420, 0xeb00005f, 0x1a9fa7e0, 0xd65f03c0),
            ("  struct Flag size 8 [ready : U32 @ 0, value : U32 @ 4]\n",
             "(a : roStruct Flag @ x0) returns U32 @ x0", 0x88dffc00, 0xd65f03c0))
        refusals = re.findall(r"(?m)^\| `([^`]+)` \|", section)
        self.assertEqual(len(refusals), len(programs) + len(limits))
        for words, (structs, header, *code) in zip(refusals[len(programs):], limits):
            with self.subTest(words):
                message = run(author(structs, header), *code)[1]
                self.assertTrue(message.startswith("Tool limit or unsupported input at generate."), message)
                self.assertIn(words, message)
        self.assertIn("f[0] 0x88dffc00", message)  # LDAR.
        # return a->len;  (a packed struct with a 16-bit number at offset 1): gcc 13.3 -O2 gives one LDURH.
        packed = "  struct Packed size 4 align 1 [tag : U8 @ 0, low : U8 @ 1, high : U8 @ 2]\n"
        message = run(author(packed, "(a : roStruct Packed @ x0) returns U32 @ x0"), 0x78401000, 0xd65f03c0)[1]
        self.assertIn("one register receives bytes 1 to 2 of a", message)
        for words, (structs, header, *ops) in zip(refusals, programs):
            with self.subTest(words):
                message = run(author(structs, header), *ops)[1]
                self.assertTrue(message.startswith("Refused: Demo.f\n0x10"), message)
                self.assertIn(words, message)
        # A chain of conditions that is too long: the message speaks about the budget, not about the types.
        limit = matrix.summary(dict(stage="Gen.Image", status="command_failed", generated_error=True, generated_timeout=True))
        for words in ("Tool limit or tool fault in Gen.Image", "ran out of its budget"):
            self.assertIn(f"`{words}`", section)
            self.assertIn(words, limit)
        self.assertNotIn("types", limit)
        # The last places that one load instruction reaches. After that gcc moves the pointer first and clang uses an index.
        for size in (1, 2, 4, 8):
            self.assertIn(str(4095 * size), section)
        far = "  struct Far size 16392 align 4 [last : U32 @ 16384]\n"
        for ops, words in (([("addImm", 1, 0, 0, 4, 1), ("ldrU", 0, 0, 0, 0)], "the code first adds 16384 to the address t"),
                           ([("movz", 0, 0, 16384, 8), ("ldrReg", 0, 8, 3, 0, 0, 0)], "the code takes the place in t from x8, which holds a constant")):
            self.assertIn(words, run(author(far, one.format("Far", "", "U32 @ x0")), *ops, end)[1])

    def test_wraps_knows_the_structs(self):
        text = author(HIST, "(h : roStruct Hist @ x0 or null) returns x0", "f", "def f : Option Hist → BitVec 64 | _ => 0\n")
        source, _ = wraps.program(text, ["f"])
        self.assertIn("structure Hist where\n  n : BitVec 64\n  bin : Vector (BitVec 32) 8\n", source)
        self.assertNotIn("Sample (Option", wraps.program("def f (x : BitVec 64) := x\ncertify Demo.f (x : U @ x0)", ["f"])[0])


if __name__ == "__main__":
    unittest.main()
