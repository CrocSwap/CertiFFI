# SPDX-License-Identifier: Apache-2.0
"""Headers of functions that read structs. The author files are those of the design, first-step/accept.lean."""
import re
import unittest

from . import matrix, struct_spec, typed_spec
from .certification import form

LAYOUT = """layout Demo from image using AAPCS64
  struct Token size 24 [kind : U8 @ 0, len : U32 @ 4, pos : U64 @ 8, line : U16 @ 16]
  struct Json size 64 [next : U64 @ 0, prev : U64 @ 8, child : U64 @ 16, type : U32 @ 24, text : U64 @ 32, inum : I32 @ 40]
  struct File size 32 [flags : U32 @ 0, rpos : U64 @ 8, rend : U64 @ 16, wpos : U64 @ 24]
  struct Rect size 16 [left : I32 @ 0, top : I32 @ 4, right : I32 @ 8, bottom : I32 @ 12]
  struct Rgba size 4 [r : U8 @ 0, g : U8 @ 1, b : U8 @ 2, a : U8 @ 3]
  struct Hist size 40 [n : U64 @ 0, bin : U32[8] @ 8]
  struct Expr size 32 [k : I32 @ 0, val : U64 @ 8, t : I32 @ 16, f : I32 @ 20]
  struct Line size 20 [fromX "from.x" : I32 @ 0, fromY "from.y" : I32 @ 4, toX "to.x" : I32 @ 8, toY "to.y" : I32 @ 12, color : U32 @ 16]
  struct Acc size 8 [id : U32 @ 0, bal : I16 @ 4, lvl : I8 @ 6, fl : U8 @ 7]
"""
TOKEN = "[⟨0, 1, 1⟩, ⟨4, 4, 1⟩, ⟨8, 8, 1⟩, ⟨16, 2, 1⟩]"
JSON = "[⟨0, 8, 1⟩, ⟨8, 8, 1⟩, ⟨16, 8, 1⟩, ⟨24, 4, 1⟩, ⟨32, 8, 1⟩, ⟨40, 4, 1⟩]"
RECT = "[⟨0, 4, 1⟩, ⟨4, 4, 1⟩, ⟨8, 4, 1⟩, ⟨12, 4, 1⟩]"
RGBA = "[⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨2, 1, 1⟩, ⟨3, 1, 1⟩]"
# Symbol, arguments, result, blocks, numbers, bits of the result.
ACCEPT = (
    ("a1_token_len", "(t : roStruct Token @ x0 or null)", "U32 @ x0", f"[⟨0, 24, 8, {TOKEN}, true⟩]", [], 32),
    ("a2_is_number", "(j : roStruct Json @ x0 or null)", "U32 @ x0", f"[⟨0, 64, 8, {JSON}, true⟩]", [], 32),
    ("a3_string_value", "(j : roStruct Json @ x0 or null)", "x0", f"[⟨0, 64, 8, {JSON}, true⟩]", [], 64),
    ("a4_contains", "(r : roStruct Rect @ x0) (x : U32 @ x1) (y : U32 @ x2)", "U32 @ x0",
     f"[⟨0, 16, 4, {RECT}, false⟩]", [(1, 32), (2, 32)], 32),
    ("a5_freading", "(f : roStruct File @ x0)", "U32 @ x0",
     "[⟨0, 32, 8, [⟨0, 4, 1⟩, ⟨8, 8, 1⟩, ⟨16, 8, 1⟩, ⟨24, 8, 1⟩], false⟩]", [], 32),
    ("a6_inside", "(a : roStruct Rect @ x0) (b : roStruct Rect @ x1)", "U32 @ x0",
     f"[⟨0, 16, 4, {RECT}, false⟩, ⟨1, 16, 4, {RECT}, false⟩]", [], 32),
    ("a7_rgba_eq", "(a : roStruct Rgba @ x0) (b : roStruct Rgba @ x1)", "U32 @ x0",
     f"[⟨0, 4, 1, {RGBA}, false⟩, ⟨1, 4, 1, {RGBA}, false⟩]", [], 32),
    ("a8_ends", "(h : roStruct Hist @ x0)", "U32 @ x0", "[⟨0, 40, 8, [⟨0, 8, 1⟩, ⟨8, 4, 8⟩], false⟩]", [], 32),
    ("a9_is_kint", "(e : roStruct Expr @ x0)", "U32 @ x0",
     "[⟨0, 32, 8, [⟨0, 4, 1⟩, ⟨8, 8, 1⟩, ⟨16, 4, 1⟩, ⟨20, 4, 1⟩], false⟩]", [], 32),
    ("a10_line_dx", "(l : roStruct Line @ x0) (scale : U32 @ x1)", "U32 @ x0",
     "[⟨0, 20, 4, [⟨0, 4, 1⟩, ⟨4, 4, 1⟩, ⟨8, 4, 1⟩, ⟨12, 4, 1⟩, ⟨16, 4, 1⟩], false⟩]", [(1, 32)], 32),
    ("a11_both", "(a : roStruct Token @ x0 or null) (b : roStruct Token @ x1 or null)", "U32 @ x0",
     f"[⟨0, 24, 8, {TOKEN}, true⟩, ⟨1, 24, 8, {TOKEN}, true⟩]", [], 32),
    ("a14_len_if", "(t : roStruct Token @ x0 or null) (n : U32 @ x1)", "U32 @ x0",
     f"[⟨0, 24, 8, {TOKEN}, true⟩]", [(1, 32)], 32))
ONE = "  struct S size 16 [a : U32 @ 0, b : U16[2] @ 4, c : U64 @ 8]\n"


def certify(args, result="x0", symbol="f"):
    return f"certify Demo.{symbol} {args} returns {result} frame 0 keeps abi models m"


def layout_for(arguments):
    """LAYOUT with only the structs that the certify line uses."""
    return "".join(line for line in LAYOUT.splitlines(True) if not (m := re.match(r"  struct (\w+)", line))
                   or re.search(rf"roStruct {m[1]}\b", arguments))


def small(struct=ONE, args="(s : roStruct S @ x0) (n : U32 @ x1)", result="x0"):
    return "layout Demo from image using AAPCS64\n" + struct + certify(args, result)


def read(text):
    return struct_spec.interfaces(text)[1]


class StructHeader(unittest.TestCase):
    def refused(self, text, message):
        with self.assertRaises(ValueError) as found:
            struct_spec.interfaces(text)
        self.assertIn(message, str(found.exception))

    def test_accepted_programs(self):
        for symbol, args, result, blocks, numbers, bits in ACCEPT:
            with self.subTest(symbol=symbol):
                text = layout_for(args) + certify(args, result, symbol)
                self.assertEqual(form(text), "struct")
                layout, found = matrix.interfaces_for(text, "struct")
                self.assertEqual((layout, list(found)), ("Demo", [symbol]))
                a = found[symbol]
                self.assertEqual(a.blocks, blocks)
                self.assertEqual([(n.reg, n.bits) for n in a.numbers], numbers)
                self.assertEqual((a.result, a.result_bits, a.length, a.frame), (0, bits, None, 0))
                reading = {"layout": "".join(layout_for(args).split()), "models": ["m"],
                           "certify": ["".join(certify(args, result, symbol).split()).removesuffix("modelsm")]}
                matrix.check_reading(text, reading)
                words = ("Line", "from.x", "from.y") if "Line" in args else ("Token", "len:U32", "len:I32")
                own = [("layout", *words[1:])] if words[0] in args else []
                for key, old, new in (*own, ("layout", "@0", "@1"), ("certify", "@x0", "@x3")):
                    changed = reading[key].replace(old, new) if key == "layout" else [reading[key][0].replace(old, new)]
                    with self.assertRaisesRegex(ValueError, f"different {key} line"):
                        matrix.check_reading(text, {**reading, key: changed})

    def test_paths(self):
        line = struct_spec._structs(LAYOUT.split("AAPCS64")[1])["Line"]
        self.assertEqual([f.path for f in line.fields], ["from.x", "from.y", "to.x", "to.y", "color"])
        text = small('  struct S size 8 [a /- "no" -/ "x.y" /- , ] -/ : U32 @ 0, -- "no"\n    b /- "no" -/ : U32 @ 4]\n')
        self.assertEqual([f.path for f in read(text)["f"].structs[0].struct.fields], ["x.y", "b"])
        self.assertEqual(len(struct_spec.header_text(text)), len(text))
        self.assertEqual(struct_spec.header_text(text).index('"x.y"'), text.index('"x.y"'))
        for path in ("x y", "", "x)", "x.", "a,b", "a-b"):
            self.refused(small(f'  struct S size 8 [a "{path}" : U32 @ 0]\n'), "S")

    def test_lean_text(self):
        a = read(small(args="(s : roStruct S @ x2 or null) (k : U8 @ x0) (n : BitVec 16 @ x1)", result="U16 @ x9"))["f"]
        fields = '⟨"a", "U32", 0, 4, 1⟩, ⟨"b", "U16", 4, 2, 2⟩, ⟨"c", "U64", 8, 8, 1⟩'
        self.assertEqual(a.lean_abi, f'⟨[⟨"S", 16, 8, [{fields}], 2, true⟩], [(0, 8), (1, 16)], 16, 9, 0⟩')
        self.assertEqual(a.scalar_inputs, {2: "x0", 0: "x1", 1: "x2"})
        self.assertEqual(a.model_type, "Option (Claim.Contents [⟨0, 4, 1⟩, ⟨4, 2, 2⟩, ⟨8, 8, 1⟩]) → BitVec 8 → "
                                       "BitVec 16 → BitVec 16")
        self.assertEqual(matrix.declared_shape(a), [
            "StructShape.mk", ["list", "StructArg", ["StructArg.mk", "S", 16, 8, ["list", "StructField",
             ["StructField.mk", "a", "U32", 0, 4, 1], ["StructField.mk", "b", "U16", 4, 2, 2],
             ["StructField.mk", "c", "U64", 8, 8, 1]], 2, True]],
            ["list", "pair", ["pair", 0, 8], ["pair", 1, 16]], 16, 9, 0])

    def test_spelling(self):
        a = read(small())["f"]
        for text in (small().replace(") (n", ")\n    (n").replace(" returns", "\n  returns").replace("frame 0", "\n frame 0"),
                     small().replace("AAPCS64\n ", "AAPCS64"), small().replace("16 [a", "16 align 8 [a"),
                     small().replace("n : U32", "n : (BitVec 32)"), small().replace("0, b", "0,\n     -- text ]\n   b"),
                     small().replace("\n", "\r\n"), small() + " by\n  simp"):
            with self.subTest(text=text):
                self.assertEqual(read(text)["f"], a)
        self.assertEqual(read(small().replace("U32 @ x1", "U64 @ x1"))["f"].numbers[0].bits, 64)
        self.assertEqual(read(small().replace("16 [a", "16 align 1 [a"))["f"].structs[0].struct.align, 1)

    def test_design_refusals(self):
        self.refused(small("  struct Flag size 4 [on : Bool @ 0, n : U16 @ 2]\n", "(f : roStruct Flag @ x0)"),
                     "Flag.on: unknown field type Bool. Expected U8, U16, U32, U64, I8, I16, I32 or I64, or an array such as "
                     "U32[8]. For a bool write U8; the model must then agree with the code for all 256 values.")
        args = [f"({n} : roStruct S @ x{i} or null)" for i, n in enumerate("abcd")]
        self.assertEqual(len(read(small(args=" ".join(args[:3])))["f"].structs), 3)
        self.refused(small(args=" ".join(args[:2]) + "\n  " + " ".join(args[2:])), '4 arguments have "or null". At most 3 are '
                     "supported, since the tool proves every combination by itself.")

    def test_struct_rules(self):
        for old, new, message in (
                ("size 16", "size 0", "1 to 65536 bytes"), ("size 16", "size 65544", "1 to 65536 bytes"),
                ("size 16", "size 20", "not a multiple of the alignment 8"), ("size 16", "size 8", "has only 8 bytes (0 to 7)"),
                ("size 16", "size 16 align 3", "alignment must be"), ("size 16", "size 16 align 32", "alignment must be"),
                ("size 16", "size 16 align 0", "alignment must be"), ("size 16", "", "cannot read `struct S [`"),
                ("a : U32 @ 0", "a : U32 @ 2", "offset 2 is not a multiple of 4"),
                ("a : U32 @ 0", "a : U32[2] @ 0", "S.b begins at byte 4, but a ends at byte 7"),
                ("a : U32 @ 0, b : U16[2] @ 4", "b : U16[2] @ 4, a : U32 @ 0", "in the order of their offsets"),
                ("U16[2]", "U16[1]", "at least two elements"), ("U16[2]", "U16[0]", "at least two elements"),
                ("a :", "b :", "two fields have this name"), ("a :", "parts :", "the tool uses this name itself"),
                ("a :", "structABI :", "the tool uses this name itself"), ("a :", "_ :", "the tool uses this name itself"),
                ("U32 @ 0", "U @ 0", "unknown field type U."), ("a : U32 @ 0", "a : U32", "cannot read the field `a : U32`"),
                ("a : U32 @ 0, b : U16[2] @ 4, c : U64 @ 8", "", "at least one field"),
                ("@ 8]", "@ 8,]", "cannot read the field"), ("@ 8]", "@ 8],", "behind the last struct"),
                ("@ 8]", "@ 8]\n  struct T", "behind the last struct"), ("struct S", "struct _", "needs a name"),
                (ONE, ONE + ONE, "declared twice"), ("S", "Demo", "name of the layout")):
            with self.subTest(old=old, new=new):
                self.assertIn(old, ONE)
                self.refused(small(ONE.replace(old, new)), message)
        for old, digits in (("U16[2]", "U16[{}]"), ("@ 4", "@ {}"), ("size 16", "size {}"), ("size 16", "size 16 align {}")):
            for word in (str(2 ** 31), str(2 ** 64), str(2 ** 64 + 2), "9" * 5000):
                with self.subTest(old=old, digits=len(word)):
                    self.refused(small(ONE.replace(old, digits.format(word))), "is too large")
        self.refused(small(ONE.replace("U16[2]", "U16[99999]")), "S.b ends at byte 200001, but S has only 16 bytes")
        self.refused(small(ONE.replace("c : U64 @ 8", "c : U64[2] @ 8")), "S.c ends at byte 23, but S has only 16 bytes")
        self.refused(small(ONE.replace("c : U64 @ 8", "c : U64 @ 16")), "S.c ends at byte 23, but S has only 16 bytes")
        many = ", ".join(f"f{i} : U8 @ {i}" for i in range(65))
        self.refused(small(f"  struct S size 65 [{many}]\n"), "1 to 64 fields")
        fits = many.rsplit(",", 1)[0]
        self.assertEqual(len(read(small(f"  struct S size 65536 [{fits}]\n"))["f"].structs[0].struct.fields), 64)

    def test_words_of_lean(self):
        self.refused(small(ONE.replace("a :", "end :")), 'S.end: Lean uses this word itself. Choose another one and give the '
                     'name of your source in quotes, for example end_ "end" : U32 @ 0')
        self.assertEqual(read(small(ONE.replace("a :", 'end_ "end" :')))["f"].structs[0].struct.fields[0].path, "end")
        self.refused(small(ONE.replace("a :", 'at "at" :')), 'for example at_ "at" : U32 @ 0')
        self.refused(small(ONE.replace("struct S", "struct local"), "(s : roStruct local @ x0)"), "local: Lean uses this word")
        self.refused(small(args="(from : roStruct S @ x0)"), "the argument from: Lean uses this word itself")

    def test_field_hint(self):
        lean = "error: Invalid field `{}`: The environment does not contain `{}`, so it is not possible"
        text = small(args="(s : roStruct S @ x0 or null)")
        self.assertEqual(struct_spec.field_hint(text, lean.format("lenn", "Prod.lenn")),
                         "No struct of your layout has a field lenn. S has a, b, c.")
        self.assertIn("Write the model by cases", struct_spec.field_hint(text, lean.format("a", "Option.a")))
        self.assertEqual(struct_spec.field_hint(text, lean.format("a", "List.a")), "")
        self.assertEqual(struct_spec.field_hint(text, "error: unsolved goals"), "")

    def test_exchanged_types(self):
        """The model takes the structs in another order than the certify line. No message if that is not certain."""
        twins = ("layout Demo from image using AAPCS64\n  struct Point size 8 [x : I32 @ 0, y : I32 @ 4]\n"
                 "  struct Size size 8 [w : I32 @ 0, h : I32 @ 4]\n")
        end = "certify Demo.gap (p : roStruct Point @ x0{}) (s : roStruct Size @ x1) returns U32 @ x0 frame 0 keeps abi models {}\n"

        def why(model, null="", name="gapModel"):
            return struct_spec.exchanged(twins + model + "\n" + end.format(null, name))
        for model, null in (("def gapModel (size : Size) (pt : Point) : BitVec 32 := pt.x - size.w", ""),
                            ("def gapModel : Size → Point → BitVec 32\n  | s, p => p.x - s.w", ""),
                            ("def gapModel (s : Size) : Point -> BitVec 32 := fun p => p.x - s.w", ""),
                            ("def gapModel (s : (Size)) -- the size\n    (p : Option Point) : BitVec 32 := 0", " or null"),
                            ("def gapModel : Size → (Option Point) → BitVec 32\n  | _, _ => 0", " or null"),
                            # The names of the arguments agree, the types do not.
                            ("def gapModel (p : Size) (s : Point) : BitVec 32 := s.x - p.w", "")):
            with self.subTest(model):
                self.assertTrue(why(model, null).startswith(
                    "The certify line passes Point, Size in this order, but `gapModel` takes Size, Point. Give both"), why(model, null))
        for model in ("def gapModel (p : Point) (s : Size) : BitVec 32 := p.x - s.w",
                      "def gapModel : Point → Size → BitVec 32\n  | p, s => p.x - s.w",
                      "abbrev P := Point\nabbrev S := Size\ndef gapModel (p : P) (s : S) : BitVec 32 := p.x - s.w",
                      "abbrev P := Point\ndef gapModel (s : Size) (p : P) : BitVec 32 := p.x - s.w",
                      "def gapModel (a b : Point) : BitVec 32 := a.x - b.x",
                      "def gapModel := fun (s : Size) (p : Point) => p.x - s.w",
                      "def gapModel {n : Nat} (s : Size) (p : Point) : BitVec 32 := 0",
                      "namespace Old\nabbrev Size := Point\nend Old\ndef gapModel (s : Size) (p : Point) : BitVec 32 := 0",
                      "-- def gapModel (s : Size) (p : Point) : BitVec 32 := 0\ndef gapModel (p : Point) (s : Size) : BitVec 32 := 0",
                      "def help (s : Size) (p : Point) : BitVec 32 := 0\ndef gapModel (p : Point) (s : Size) : BitVec 32 := help s p"):
            with self.subTest(model):
                self.assertEqual(why(model), "")
        self.assertEqual(why("namespace My\ndef gapModel (s : Size) (p : Point) : BitVec 32 := 0\nend My", name="My.gapModel")
                         .split(". ")[0], "The certify line passes Point, Size in this order, but `My.gapModel` takes Size, Point")
        # The author files of the design are right.
        for symbol, arguments, result, *_ in ACCEPT:
            words = [w for w in ("Token", "Json", "Rect", "File", "Rgba", "Hist", "Expr", "Line") for _ in range(arguments.count(w))]
            model = f"def f : {' → '.join(words)} → BitVec 32 := default\n"
            self.assertEqual(struct_spec.exchanged(
                f"{layout_for(arguments)}{model}certify Demo.{symbol} {arguments} returns {result} frame 0 keeps abi models f\n"), "")

    def test_a_struct_without_an_argument(self):
        """Lean takes A and B for one type, and accept.lean keeps only the structs of the certify line apart. Without this rule the
        model `lenA (mkB s)` passes, and its result is the field `pos` of a B, where a reader expects `len`."""
        a = "  struct A size 16 [len : U32 @ 0, pos : U32 @ 4, end_ \"end\" : U64 @ 8]\n"
        b = "  struct B size 16 [pos : U32 @ 0, len : U32 @ 4, end_ \"end\" : U64 @ 8]\n"
        model = ("def mkB (s : S) : B := (#v[s.a], #v[s.a], #v[s.c], ())\ndef lenA (a : A) : BitVec 32 := a.len\n"
                 "def m (s : S) (_ : BitVec 32) : BitVec 64 := (lenA (mkB s)).setWidth 64\n")
        words = "The struct {} is declared, but no argument of the certify line uses it. Remove it from the layout"
        for structs, args, name in ((ONE + a + b, "(s : roStruct S @ x0) (n : U32 @ x1)", "A"), (a + ONE, "(s : roStruct S @ x0)", "A"),
                                    (ONE + a + b, "(s : roStruct S @ x0) (a : roStruct A @ x1 or null)", "B")):
            with self.subTest(args):
                with self.assertRaises(ValueError) as found:
                    struct_spec.interfaces(small(structs + model, args))
                self.assertEqual(str(found.exception), words.format(name))
        used = "(s : roStruct S @ x0) (a : roStruct A @ x1) (b : roStruct B @ x2 or null)"
        self.assertEqual(len(read(small(ONE + a + b, used))["f"].structs), 3)
        # Every other refusal comes first, also for a certify line with numbers only.
        self.refused(small(ONE + a, result="x18"), "It must be in x0 to x17")
        self.refused(small(ONE + a + b, "(n : U32 @ x0)"), "must be a struct")

    def test_two_limits_that_belong_together(self):
        """checkStructModel in accept.lean keeps only the structs of the certify line apart. With two lines in a file, the line of g could
        use A and B, and the model of f could still take one for the other. So BOTH refusals stay until checkStructModel keeps all structs
        of the layout apart: one certify line in a file with a struct, and no struct that the line does not use."""
        twins = "  struct A size 8 [len : U32 @ 0, pos : U32 @ 4]\n  struct B size 8 [pos : U32 @ 0, len : U32 @ 4]\n"
        f, g = "(s : roStruct S @ x0)", "(a : roStruct A @ x0) (b : roStruct B @ x1)"
        self.refused(small(ONE + twins, f) + "\n" + certify(g, symbol="g"), "a file with a struct can have only one certify line")
        self.refused(small(ONE + twins, f), "The struct A is declared, but no argument of the certify line uses it")
        for structs, args in ((ONE, f), (twins, g)):
            self.assertEqual(list(read(small(structs, args))), ["f"])

    def test_argument_rules(self):
        s = "(s : roStruct S @ x0)"
        eight = " ".join([s, *(f"(n{i} : U @ x{i})" for i in range(1, 8))])
        self.assertEqual(len(read(small(args=eight))["f"].arguments), 8)
        for args, message in (
                (s + " (t : roStruct S @ x0)", "s and t are both in x0"),
                (s + " (t : roStruct S @ x0 or null)", "Each argument needs a register of its own"),
                (s + " (s : roStruct S @ x1)", "two arguments have the name s"),
                (s + " (n : U32 @ x" + "9" * 5000 + ")", "is too large"),
                (eight + " (z : U @ x8)", "9 arguments"), ("(n : U32 @ x0)", "must be a struct"),
                ("(n : U32 @ x1) " + s, "Structs come first"), (s + " (s : U32 @ x1)", "two arguments have the name s"),
                (s + " (n : U32 @ x0)", "s and n are both in x0"), (s + " (n : U32 @ x8)", "must be in x0 to x7"),
                ("(s : roStruct S @ x8)", "must be in x0 to x7"), ("(s : roStruct T @ x0)", "the struct T is not declared"),
                (s + " (n : U32 @ x1 or null)", "n is a number"), (s + " (t : S @ x1)", "Write (t : roStruct S @ x1)"),
                (s + " (n : Bool @ x1)", "unknown scalar type"), (s + " (n : U32 @ w1)", "cannot read the argument `(n : U32 @ w1)`"),
                (s + " (xs : roArray U8 @ x1 length x2)", "cannot stand beside a struct"),
                ("(s : rwStruct S @ x0)", "written are not supported yet")):
            with self.subTest(args=args):
                self.refused(small(args=args), message)

    def test_clause_rules(self):
        self.assertEqual(read(small(result="x17"))["f"].result, 17)
        for result, bits in (("U8 @ x0", 8), ("U16 @ x0", 16), ("U32 @ x0", 32)):
            self.assertEqual(read(small(result=result))["f"].result_bits, bits)
        for old, new, message in (
                ("returns x0", "returns x18", "It must be in x0 to x17"), ("returns x0", "returns I32 @ x0", "result type I32"),
                ("returns x0", "returns void", "cannot read the certify line"), ("frame 0", "frame 16", "expected frame 0"),
                ("abi models", "abi loop p => q models", "no loop clause"), ("Demo.f", "Other.f", "of the declared layout"),
                ("Demo.f (", "Demo.f\n (", "Put the first one on the same line"),
                (ONE, "", "at least one struct"), (ONE, "  record S stride 4 [a : U32 @ 0]\n", "at least one struct")):
            with self.subTest(old=old, new=new):
                self.refused(small().replace(old, new), message)
        two = small() + "\n" + certify("(s : roStruct S @ x0)", symbol="g")
        self.refused(two, "only one certify line")
        with self.assertRaisesRegex(ValueError, "only one certify line"):
            matrix.author(two, "Test", 1)

    def test_other_forms_are_untouched(self):
        head = "layout Demo from image using AAPCS64\n"
        text = head + "-- struct roStruct\ndef m (struct : BitVec 64) := struct\n" + certify("(x : U @ x0)")
        self.assertIsNone(form(text))
        self.assertEqual(list(typed_spec.interfaces(text, strict=True)[1]), ["f"])
        self.assertEqual(form(head + certify("(s : roStruct S @ x0)")), "struct")


if __name__ == "__main__":
    unittest.main()
