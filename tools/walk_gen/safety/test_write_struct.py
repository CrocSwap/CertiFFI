# SPDX-License-Identifier: Apache-2.0
"""Which functions are written, the text of each refusal, the condition reader, the request, and the search for an example call. No Lean."""
import json
import re
import unittest
from types import SimpleNamespace

from . import leaf_run as run_arm
from . import write_example as example
from . import write_struct as w
from .compose import Gap
from ..encodings import decode
from ..kernel_encodings import ALL_ENCODINGS

RET = 0xD65F03C0
CLAMP = """layout Demo from image using AAPCS64
struct Range size 8 [lo : U32 @ 0, hi : U32 @ 4]
def f (r : Range) : Range := if r.hi < r.lo then r.with_hi r.lo else r
certify Demo.f (r : rwStruct Range @ x0) returns void frame 0 keeps abi
  models f
"""
CLAMP_CODE = [0x29400801, 0x6B02003F, 0x54000049, 0xB9000401, RET]     # ldp w1, w2, [x0]; cmp w1, w2; b.ls; str w1, [x0, #4]; ret
SET = """layout Demo from image using AAPCS64
struct T size 16 [a : U64 @ 0, b : U32 @ 8, c : U32 @ 12]
def f (t : T) (n : BitVec 32) : T := t.with_b n
certify Demo.f (t : rwStruct T @ x0) (n : U32 @ x1) returns void frame 0 keeps abi
  models f
"""
SET_CODE = [0xB9000801, RET]       # str w1, [x0, #8]; ret
NULL = """layout Demo from image using AAPCS64
struct T size 8 [a : U64 @ 0]
def f : Option T → BitVec 32 × Option T
  | none => (1, none)
  | some t => (1, some (t.with_a 0))
certify Demo.f (t : rwStruct T @ x0 or null) returns U32 @ x0 frame 0 keeps abi
  models f
"""
NULL_CODE = [0xB4000040, 0xF900001F, 0x52800020, RET]      # cbz x0; str xzr, [x0]; mov w0, #1; ret
PUT = """layout Demo from WriteDemo using AAPCS64
struct Buf size 24 [data : U64 @ 0, len : U32 @ 8, cap : U64 @ 16]

def put (b : Buf) (d : List U8) (c : U8) : U32 × Buf × List U8 :=
  if b.len.setWidth 64 = b.cap then (0, b, d) else (1, b.with_len (b.len + 1), d.set b.len.toNat c)

certify Demo.f (b : rwStruct Buf @ x0) (d : rwArray U8 @ b.data length b.cap) (c : U8 @ x1)
  returns U32 @ x0 disjoint b d requires (b.len.toNat ≤ b.cap.toNat) frame 0 keeps abi models put
"""
PUT_CODE = [0xB9400808, 0xF9400809, 0xEB08013F, 0x54000061, 0x2A1F03E0, 0xD65F03C0,
            0xF9400009, 0x1100050A, 0xB900080A, 0x52800020, 0x38286921, 0xD65F03C0]      # one byte behind the last, if there is room

PUT = """layout Demo from image using AAPCS64
struct Buf size 24 [data : U64 @ 0, len : U32 @ 8, cap : U64 @ 16]
def put (b : Buf) (d : List U8) (c : U8) : U32 × Buf × List U8 :=
  if b.len.setWidth 64 = b.cap then (0, b, d) else (1, b.with_len (b.len + 1), d.set b.len.toNat c)
certify Demo.f (b : rwStruct Buf @ x0) (d : rwArray U8 @ b.data length b.cap) (c : U8 @ x1)
  returns U32 @ x0 disjoint b d requires (b.len.toNat ≤ b.cap.toNat) frame 0 keeps abi models put
"""
PUT_CODE = [3107981320, 4181723145, 3943170367, 1409286241, 706675680, 3596551104, 4181721097, 285213962, 3103787018, 1384120352, 942172449, 3596551104]


def function(words):
    rows = tuple(decode("f", i, x, ALL_ENCODINGS) for i, x in enumerate(words))
    return SimpleNamespace(name="f", pc=0x10000000, words=tuple(words), rows=rows)


def write(text, words):
    return w.emit(function(words), text, "N")


class Written(unittest.TestCase):
    def test_three_modules_and_the_request(self):
        files = write(CLAMP, CLAMP_CODE)
        self.assertEqual(set(files), {"Gen/Types.lean", "Author.lean", "Gen/Proof.lean", "request.json"})
        self.assertIn("import N.Gen.Types", files["Author.lean"])
        self.assertIn("def f (r : Range)", files["Author.lean"])
        self.assertNotIn("def f (r : Range)", files["Gen/Proof.lean"])
        self.assertIn("namespace N.Demo.f\n", files["Gen/Proof.lean"])
        for word in ("sorry", "native_decide", "axiom "):
            self.assertNotIn(word, files["Gen/Proof.lean"])

    def test_request(self):
        r = w.request(w.header(SET), function(SET_CODE))
        fields = [dict(name="a", type="U64", offset=0, size=8, count=1), dict(name="b", type="U32", offset=8, size=4, count=1),
                  dict(name="c", type="U32", offset=12, size=4, count=1)]
        self.assertEqual(r["header"], dict(
            structs=[dict(name="t", type="T", use="update", at=["reg", 0], size=16, align=8, null=False, fields=fields)], arrays=[],
            numbers=[dict(name="n", reg=1, bits=32)], order=["t", "n"], overlap=[], requires=("true",), result=[], stack=0, ends="counted"))
        self.assertEqual(set(r), {"symbol", "model", "header", "code"})
        self.assertEqual(r["code"], [0x10000000, SET_CODE])

    def test_null_has_a_proof_of_its_own(self):
        proof = write(NULL, NULL_CODE)["Gen/Proof.lean"]
        self.assertIn("namespace Null", proof)
        self.assertIn(".update, true, false⟩", proof)
        self.assertIn("theorem null_t", proof)
        self.assertEqual(w.request(w.header(NULL), function(NULL_CODE))["header"]["structs"][0]["null"], True)

    def test_a_struct_named_like_an_opened_namespace(self):
        proof = write(SET.replace(" T ", " State ").replace("(t : T)", "(t : State)").replace(": T :=", ": State :="), SET_CODE)["Gen/Proof.lean"]
        self.assertIn("_root_.State.of", proof)
        self.assertNotRegex(proof, r"(?<!_root_\.)\bState\.of")

    def test_two_registers_at_once(self):
        both = SET.replace("t.with_b n", "(t.with_b n).with_c n")
        self.assertIn("two_w_hi", write(both, [0x29010401, RET])["Gen/Proof.lean"])       # stp w1, w1, [x0, #8]


    def test_the_last_instruction_need_not_be_a_return(self):
        code = [0x14000003, 0xB9000801, RET, 0x17FFFFFE]       # b 3; str w1, [x0, #8]; ret; b 1
        self.assertIn("  | 3 => .jump", write(SET, code)["Gen/Proof.lean"])

    def test_the_rule_of_each_instruction_is_imported(self):
        code = [0xF240003F, 0x54000040, 0xB9000801, RET]       # tst x1, #1; b.eq ret; str w1, [x0, #8]; ret
        self.assertIn("import CertiFFI.Card.Walk.OpStepLogic", write(SET, code)["Gen/Proof.lean"])


class Refused(unittest.TestCase):
    def refused(self, words, text, code):
        with self.assertRaises((w.Gap, ValueError)) as seen:
            write(text, code)
        self.assertIn(words, str(seen.exception))

    def test_headers(self):
        arg = "(t : rwStruct T @ x0)"
        for words, new in (("2 struct pointers", arg + " (q : roStruct T @ x2)"), ("2 struct pointers", arg + " (q : rwStruct T @ x2 or null)"),
                           ("only read", "(t : roStruct T @ x0)"), ("filled on every path", "(t : woStruct T @ x0)"),
                           ("each argument needs its own register", "(t : rwStruct T @ x1)"), ("x0 to x7", "(t : rwStruct T @ x9)")):
            with self.subTest(new):
                self.refused(words, SET.replace(arg, new), SET_CODE)
        self.refused("padding open", SET.replace("frame 0", "padding open frame 0"), SET_CODE)
        self.refused("stack frame is not supported", SET.replace("frame 0", "frame 16"), SET_CODE)
        self.refused("Together with `requires`", SET.replace("x0)", "x0 or null)").replace("frame 0", "requires (n.toNat < 3) frame 0"), SET_CODE)
        self.refused("the model g is not defined", SET.replace("models f", "models g"), SET_CODE)
        self.refused("two arguments have the same name", SET.replace("(n : U32", "(t : U32"), SET_CODE)

    def test_the_author_keeps_the_line_numbers(self):
        commented = "-- a remark\n/- struct T size 4 [x : U32 @ 0]\nmore -/\n\n" + SET.rstrip() + " /- one\ntwo -/ def last := 1\n\n-- end\n"
        for source in (SET, commented):
            lines = write(source, SET_CODE)["Author.lean"].split("\n")
            self.assertEqual(lines[0], "import N.Gen.Types")
            self.assertEqual(len(lines) - 1, len((source + "\n").split("\n")))
            for mine, theirs in zip(lines[1:], source.split("\n")):
                self.assertIn(mine.strip(), ("", theirs.strip(), "def last := 1"))
        self.assertIn("/- struct T size 4 [x : U32 @ 0]", lines)
        self.assertNotIn("certify", "".join(lines))
        self.assertEqual(1, sum("def f " in x for x in lines))

    def test_two_certify_lines(self):
        self.refused("two certify lines", SET + SET[SET.index("certify"):], SET_CODE)

    def test_the_request_names_the_arguments_in_order(self):
        number_first = re.sub(r"(\(\w+ : rwStruct [^)]*\)) (\([^)]*\))", r"\2 \1", SET)
        self.assertNotEqual(number_first, SET)
        orders = [json.loads(write(x, SET_CODE)["request.json"])["header"]["order"] for x in (SET, number_first)]
        self.assertEqual(orders[0], orders[1][::-1])

    def test_names_that_lean_uses(self):
        for name in ("Seq", "Acc", "List"):
            self.refused(f"the struct name {name}: Lean itself", SET.replace(" T ", f" {name} "), SET_CODE)
        for name in ("at", "end"):       # the shared reader of the struct line says this
            self.refused(f"T.{name}: Lean uses this word itself", SET.replace("c : U32", f"{name} : U32"), SET_CODE)
        write(SET.replace("c : U32", 'of_ "of" : U32'), SET_CODE)
        for name in ("requires", "given", "ensures"):
            self.refused(f"the field name {name} is a word of Lean's own language", SET.replace("c : U32", f"{name} : U32"), SET_CODE)
            self.refused(f"the argument name {name} is a word of Lean's own language", SET.replace("(n : U32", f"({name} : U32"), SET_CODE)
        self.refused("T.parts: the tool uses this name itself", SET.replace("c : U32", "parts : U32"), SET_CODE)
        for name in ("of", "BitVec", "with_b"):
            self.refused(f"the field name {name}: the tool itself uses this name", SET.replace("c : U32", f"{name} : U32"), SET_CODE)
        for name in ("with_z", "needs", "rec", "mk", "count"):
            write(SET.replace("c : U32", f"{name} : U32"), SET_CODE)
        self.refused("the name id: Lean itself", SET.replace("def f ", "def id ").replace("models f", "models id"), SET_CODE)

    def test_code(self):
        self.refused("header does not allow NULL", NULL.replace(" or null", ""), NULL_CODE)
        self.refused("also when t is NULL", NULL, NULL_CODE[1:])
        self.refused("in no field", SET.replace(", b : U32 @ 8", "").replace("with_b", "with_c"), SET_CODE)
        self.refused("only a part of the field", SET.replace("b : U32 @ 8, c : U32 @ 12", "b : U64 @ 8").replace("BitVec 32", "BitVec 64")
                     .replace("U32 @ x1", "U64 @ x1"), SET_CODE)
        self.refused("has only 8 bytes", SET.replace("size 16 [a : U64 @ 0, b : U32 @ 8, c : U32 @ 12]", "size 8 [b : U32 @ 0]"), SET_CODE)
        self.refused("does not declare an argument there", SET.replace("(n : U32 @ x1)", "(n : U32 @ x2)"), SET_CODE)
        self.refused("never writes t", SET, [RET])
        self.refused("stores the address t", SET.replace("with_b n", "with_a 0"), [0xF9000000, RET])      # str x0, [x0]

    def test_vector_register(self):
        with self.assertRaises(ValueError) as seen:
            function([0xFD400000, RET])
        self.assertIn("-mgeneral-regs-only", w.vector_advice(str(seen.exception)))
        other = "unsupported or ambiguous walker form at f[0] 0xd53bd040"
        self.assertIn("does not support this instruction yet", w.vector_advice(other))
        self.assertEqual(w.vector_advice("another reason"), "another reason")

    def test_a_call_gets_no_advice_that_fails_here(self):
        """The other forms say: add a certify line for the called function. This form takes no second one."""
        from . import flags
        for name in ("memset", "memcpy", "memcmp", "strlen"):
            text = w.vector_advice(str(Gap(3, "bl", "call", f"in f: {flags.callee([name])}")))
            self.assertTrue(text.startswith(f"instruction 3 of the function (bl) calls {name}. "), text)
            self.assertIn("neither calls nor loops are supported yet", text)
            self.assertNotIn("The tool can often read", text)
        for names in (["other"], ["other.constprop.0"]):
            text = w.vector_advice(str(Gap(3, "bl", "call", f"in f: {flags.callee(names)}")))
            with self.subTest(names):
                self.assertTrue(text.startswith(f"instruction 3 of the function (bl): calls {names[0]}"), text)
                self.assertIn("calls are not supported yet, also not with a second certify line", text)
                self.assertNotIn("before the caller", text)
                self.assertNotIn("no certify line in this file", text)

    def test_nothing_in_the_header_is_dropped(self):
        """What the tool does not use is refused, with words."""
        for end in (" by simp", "\n  by simp", " by\n  simp", "\n\nby decide", " where x", " models g", " -- a comment\n by simp"):
            with self.subTest(end), self.assertRaises(ValueError) as seen:
                write(SET.replace("  models f\n", f"  models f{end}\n"), SET_CODE)
            self.assertIn("behind `models f` is not supported", str(seen.exception))
        for old, new, want in (("  models f", "  models f'", "cannot read the model name `f'`"), ("AAPCS64", "AAPCS64 packed", "cannot read `layout Demo"),
                               ("using AAPCS64", "using AAPCS32", "cannot read `layout Demo"), ("layout Demo", "layout Other", "the layout line names Other")):
            self.assertIn(old, SET)
            with self.subTest(new), self.assertRaises(ValueError) as seen:
                write(SET.replace(old, new), SET_CODE)
            self.assertIn(want, str(seen.exception))
        for end in (" -- by simp", "  ", " /- by simp -/", "\n\ndef byte := 1"):
            write(SET.replace("  models f\n", f"  models f{end}\n"), SET_CODE)

    def test_one_store_of_a_constant_into_several_fields(self):
        """Lean reads 0#64.extractLsb' as a number with an exponent, so a constant needs parentheses (case reset of clang -O1)."""
        two = SET.replace("t.with_b n", "(t.with_b 0).with_c 1").replace(" (n : BitVec 32)", "").replace(" (n : U32 @ x1)", "")
        self.assertNotEqual(two, SET)
        for name, code in (("xzr", [0xF900041F, RET]), ("2^32", [0xD2C00028, 0xF9000408, RET])):       # str xzr, [x0, #8]; mov x8, #2^32; str x8, [x0, #8]
            with self.subTest(name):
                proof = "\n".join(map(str, write(two, code) if isinstance(write(two, code), (tuple, list)) else write(two, code).values()))
                self.assertIn("extractLsb' 32 32", proof)
                self.assertNotRegex(proof, r"#\d+\.[A-Za-z]")

    def test_signed_comparison_in_the_model(self):
        """The proof gets the rules from slt and sle to toInt, but only if the model uses one of them."""
        for model, there in (("if t.b.slt n then t.with_b n else t", True), ("if BitVec.sle n t.b then t else t.with_b n", True), ("t.with_b n", False)):
            files = write(SET.replace("t.with_b n", model), SET_CODE)
            text = "\n".join(map(str, files.values() if isinstance(files, dict) else files))
            with self.subTest(model):
                self.assertEqual("BitVec.slt_iff_toInt_lt, BitVec.sle_iff_toInt_le]" in text, there)

    def test_no_attempt_with_rfl_takes_the_whole_limit(self):
        """`first | rfl | ...` ends at the limit of the declaration for (hi <<< 32) ||| lo: the next attempt never came."""
        files = write(SET, SET_CODE)
        text = "\n".join(map(str, files.values() if isinstance(files, dict) else files))
        self.assertIn("first | within 20000 do rfl | ", text)
        self.assertNotIn("first | rfl | ", text)

    def test_refusals_of_the_shared_parts(self):
        """Loop, call, udiv, sdiv, stlr, ldadd: the words come from tools for other forms; here they must help the user of this one."""
        for want, code in (("has a loop", [0x71000421, 0x54FFFFE1, 0xB9000801, RET]), ("calls another function", [0x94000002, RET, RET]),
                           ("an unsigned division (udiv)", [0x1AC10821, 0xB9000801, RET]), ("a signed division (sdiv)", [0x1AC10C21, 0xB9000801, RET]),
                           ("atomic or exclusive", [0x889FFC01, RET]),
                           ("ldadd", [0xB8210002, RET]), ("(strPre) also moves the register", [0xB8004C01, RET]),
                           ("(stpPre) also moves the register", [0x29810401, RET]), ("(ldpPost) also moves", [0x28C10801, 0xB9000801, RET]),
                           ("(adrp) takes the address of data", [0x90000002, *SET_CODE]), ("uses the stack", [0xD10043FF, *SET_CODE]),
                           ("the function uses the stack (sp). ", [0xD10043FF, 0xF90007E0, 0x910043FF, RET]),      # -O0: sub sp; str x0, [sp, #8]
                           ("the function uses the stack (sp), or it reads a value that it does not use", [0xB94003E2, 0xB9000802, RET]),     # ldr w2, [sp]
                           ("the function uses the stack (sp), or it reads a value that it does not use", [0xB940081F, 0xB9000801, RET]),     # ldr wzr, [x0, #8]
                           ("the function uses the stack (sp). ", [0xA9BF7BFD, 0xB9000801, 0xA8C17BFD, RET]),      # stp x29, x30, [sp, #-16]!
                           ("or it stores zero, with an instruction (stur)", [0xF800001F, RET])):
            with self.subTest(want), self.assertRaises(ValueError) as seen:
                write(SET, code)
            self.assertIn(want, w.vector_advice(str(seen.exception)))

    def test_each_word_check_that_a_step_uses_is_written(self):
        for text, code in ((SET, SET_CODE), (NULL, NULL_CODE), (PUT, PUT_CODE)):
            proof = write(text, code)["Gen/Proof.lean"]
            used = sorted({int(i) for i in re.findall(r"word_(?:continues|noRaise) (\d+) ", proof)})
            self.assertEqual(proof.count("theorem word_continues "), int(bool(used)))
            self.assertEqual(proof.count("theorem word_noRaise "), int(bool(used)))
            if used:
                self.assertIn(f"abbrev checkedWords : List Nat := {used}\n", proof)
                self.assertLess(proof.index("theorem word_noRaise "), proof.index("(word_continues "))
        self.assertTrue(used)

    def test_field_names_that_the_proof_uses_itself(self):
        text = SET.replace("a : U64", "needs : U64").replace("c : U32 @", "back : U32 @").replace("b : U32", "count : U32").replace("with_b", "with_count")
        proof = write(text.replace("frame 0", "requires (t.count.toNat < 100) frame 0"), SET_CODE)["Gen/Proof.lean"]
        self.assertIn("theorem same_count (needs' : BitVec 64) (count : BitVec 32) (back' : BitVec 32)", proof)
        self.assertIn("(requires' : needs (_root_.T.of needs' count back')", proof)

    def test_requires_reaches_the_comparisons(self):
        text = SET.replace("frame 0", "requires (n.toNat < 100) frame 0")
        proof = write(text, SET_CODE)["Gen/Proof.lean"]
        self.assertEqual(proof.count("(requires' : needs "), 4)       # three fields, and all together
        self.assertNotIn("requires'", write(SET, SET_CODE)["Gen/Proof.lean"])

    def test_an_array_with_requires(self):
        proof = write(PUT, PUT_CODE)["Gen/Proof.lean"]
        self.assertRegex(proof, r"have index : \(.*\)\.toNat < .*\.length := index\w* .* allow")


class Arrays(unittest.TestCase):
    def test_requires_reaches_the_place_in_the_array(self):
        proof = write(PUT, PUT_CODE)["Gen/Proof.lean"]
        self.assertRegex(proof, r"have index : .* count\d+ allow")
        without = re.sub(r"requires \(.*?\)\s", "", PUT, count=1)
        self.assertNotEqual(without, PUT)
        proof = write(without, PUT_CODE)["Gen/Proof.lean"]
        self.assertRegex(proof, r"have index : ")
        self.assertNotRegex(proof, r"have index : .* count\d+ allow")

    NARROW = """layout Demo from image using AAPCS64
struct Buf size 16 [data : U64 @ 0, len : U32 @ 8, cap : U32 @ 12]
def f (b : Buf) (d : List (BitVec 8)) (c : BitVec 8) : BitVec 32 × Buf × List (BitVec 8) :=
  if b.cap ≤ b.len then (0, b, d) else (1, b.with_len (b.len + 1), d.set b.len.toNat c)
certify Demo.f (b : rwStruct Buf @ x0) (d : rwArray U8 @ b.data length b.cap) (c : U8 @ x1) returns U32 @ x0 disjoint b d frame 0 keeps abi
  models f
"""
    NARROW_CODE = [0xAA0003E2, 0x12001C21, 0x29410003, 0x6B00007F, 0x54000102, 0xF9400044, 0x52800020, 0x38234881, 0xB9400841, 0x0B000021, 0xB9000841, 0xD65F03C0, 0x52800000, 0xD65F03C0]     # gcc -O2: strb w1, [x4, w3, uxtw]

    def test_a_32_bit_index_that_the_store_widens(self):
        proof = write(self.NARROW, self.NARROW_CODE)["Gen/Proof.lean"]
        self.assertIn("array_address_narrow (show baseOf", proof)
        self.assertRegex(proof, r"regOffsetG 3 2 0 \(")
        self.assertNotIn("array_address (show", proof)
        self.assertNotIn("array_address_narrow", write(PUT, PUT_CODE)["Gen/Proof.lean"])

    def test_an_index_with_a_sign_is_refused(self):
        code = [0x3823C881 if x == 0x38234881 else x for x in self.NARROW_CODE]     # sxtw
        self.assertNotEqual(code, self.NARROW_CODE)
        with self.assertRaisesRegex(Gap, "32-bit number with a sign"):
            write(self.NARROW, code)

    def test_other_reasons_have_their_own_sentence(self):
        for word, reason in ((0x3823E881, "SXTX, or LSL #0 written out"), (0x38237881, "SXTX, or LSL #0 written out"),      # sxtx; lsl #0
                             (0x38254881, "the header does not declare an argument there")):       # x5: no argument
            code = [word if x == 0x38234881 else x for x in self.NARROW_CODE]
            with self.subTest(hex(word)), self.assertRaisesRegex(ValueError, reason):
                write(self.NARROW, code)


class Condition(unittest.TestCase):
    def read(self, text):
        return w.header(SET.replace("frame 0", f"requires {text} frame 0")).requires

    def test_tree(self):
        b, n = ("field", "t", "b"), ("number", "n")
        self.assertEqual(self.read("(t.b.toNat ≤ n.toNat)"), ("le", b, n))
        self.assertEqual(self.read("(t.b.toNat < 10 ∧ n.toNat ≤ t.b.toNat ∧ 0 < n.toNat)"),
                         ("and", ("lt", b, ("const", 10)), ("and", ("le", n, b), ("lt", ("const", 0), n))))

    def test_everything_else_is_refused(self):
        for text in ("(t.b < n)", "(t.b.toNat = 3)", "(¬ t.b.toNat < 3)", "(t.b.toNat + 1 < 3)", "(q.b.toNat < 3)", "(t.z.toNat < 3)", "(True)", "()",
                     "(t.b.toNat < 0x10)", "(t.b.toNat < 010)", "(1 < 2 < 3)", "(t.b.toNat < 3 ∨ 1 < 2)", "(t.b.toNat < sorry)", "(t.b.toNat < 3"):
            with self.subTest(text), self.assertRaises(ValueError):
                self.read(text)

    def test_the_lean_text_comes_from_the_tree(self):
        h = w.header(SET.replace("frame 0", "requires (t.b.toNat < 10 /\\ n.toNat <= 5) frame 0"))
        self.assertEqual(w.condition_text(h), "(((_root_.T.b t).toNat < 10) ∧ (n.toNat ≤ 5))")


class Example(unittest.TestCase):
    def test_the_call_meets_requires(self):
        h = w.header(SET.replace("frame 0", "requires (n.toNat < t.b.toNat ∧ t.b.toNat ≤ 12) frame 0"))
        fields, numbers, changed = example.choose(function(SET_CODE).rows, h)
        self.assertTrue(numbers[1] < fields[1] <= 12)
        self.assertTrue(changed[0])

    def test_a_condition_that_no_call_meets(self):
        h = w.header(SET.replace("frame 0", "requires (n.toNat < 0) frame 0"))
        with self.assertRaisesRegex(ValueError, "Perhaps no call meets `requires`"):
            example.choose(function(SET_CODE).rows, h)

    def test_a_constant_of_the_code_is_tried(self):
        code = [0x7101903F, 0x54000041, 0xB9000801, RET]        # cmp w1, #100; b.ne ret; str w1, [x0, #8]; ret
        _, numbers, changed = example.choose(function(code).rows, w.header(SET))
        self.assertEqual((numbers[1], changed[0]), (100, True))

    def test_a_large_struct_has_all_its_pages(self):
        first = example.START // 4096
        self.assertEqual([example.pages(n) for n in (0, 8, 4096, 4097, 5280)], [[first], [first], [first], [first, first + 1], [first, first + 1]])

    def test_the_largest_struct(self):
        self.assertIn("mappingFor", write(SET.replace("size 16", "size 1024"), SET_CODE)["Gen/Proof.lean"])
        with self.assertRaisesRegex(ValueError, "at most 1024 bytes"):
            write(SET.replace("size 16", "size 1032"), SET_CODE)

    def test_no_change_is_reported(self):
        same = SET.replace("t.with_b n", "t.with_b t.b")
        code = [0xB9400802, 0xB9000802, RET]        # ldr w2, [x0, #8]; str w2, [x0, #8]; ret
        self.assertIn("No call was found", write(same, code)["Gen/Proof.lean"])


class Interpreter(unittest.TestCase):
    """The full test compares 12488 calls of 209 real functions with the processor."""
    def test_some(self):
        x0 = 1 << 32
        for want, words, regs in ((5, [0x8B020020], {1: 2, 2: 3}), ((1 << 32) - 1, [0x4B020020], {1: 2, 2: 3}), (7, [0x1AC20820], {1: 21, 2: 3}),
                                  (0x04030201, [0x5AC00820], {1: 0x01020304}), (0xFFFFFFFFFFFFFFFF, [0x92800000], {}),
                                  ((1 << 32) + 1, [0x8B214040], {1: (5 << 32) + 1, 2: 1 << 32}), (6, [0xEB02005F, 0xBA020020], {1: 2, 2: 3}),
                                  (1, [0x9BC27C20], {1: 1 << 63, 2: 2})):
            with self.subTest(hex(words[0])):
                self.assertEqual(run_arm.run([*words, RET], regs, x0, b"")[2], want)

    def test_outside(self):
        with self.assertRaisesRegex(run_arm.Unknown, "outside"):
            run_arm.run(SET_CODE, {0: 1 << 32}, 1 << 32, bytes(8))


if __name__ == "__main__":
    unittest.main()
