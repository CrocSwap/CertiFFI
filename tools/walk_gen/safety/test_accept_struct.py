# SPDX-License-Identifier: Apache-2.0
"""The acceptance of functions that read structs (accept.lean, form "struct").

StructTests, STUB: the generated image is written here by hand, in the form that struct_flow.py gives, and its two proofs are axioms, as in
test_claim.py. A RIGHT certificate therefore passes every comparison and is refused only at the very end, for the axiom.
Each other message shows that its own check objected. RealStructTests has the modules of the generator, and there a certificate is accepted.
"""
import json
import unittest

from . import test_accept
from .matrix import ACCEPT, decision
from .test_accept import BUILT, HEAD, IMAGE, ONE, PACKAGES, PATHS, READY, cert, rendered

STRUCTS = [BUILT / f"CertiFFI/Card/Entry/CallSafety/{m}.olean" for m in ("StructClaim", "StructCertify")]


@unittest.skipUnless(READY and PACKAGES and all(m.is_file() for m in STRUCTS),
                     "build CertiFFI.Card.Entry.CallSafety.StructCertify first")
class StructTests(unittest.TestCase):
    """The model ignores the structs, so nothing but the comparisons can find a wrong layout."""
    NS = "Stand"
    lean, compile, setUp = test_accept.AcceptTests.lean, test_accept.AcceptTests.compile, test_accept.AcceptTests.setUp
    AT, WORDS = 0x80000200, (0xD2800000, 0xD65F03C0)  # mov x0, #0; ret
    # Name, type, offset, size, count.
    FIELDS = (("kind", "U8", 0, 1, 1), ("tag", "U32", 4, 4, 1), ("weight", "U32", 8, 4, 1), ("bin", "U16", 12, 2, 2))
    PARTS = "[⟨0, 1, 1⟩, ⟨4, 4, 1⟩, ⟨8, 4, 1⟩, ⟨12, 2, 2⟩]"
    NAMED = '[⟨"kind", "U8", 0, 1, 1⟩, ⟨"tag", "U32", 4, 4, 1⟩, ⟨"weight", "U32", 8, 4, 1⟩, ⟨"bin", "U16", 12, 2, 2⟩]'
    ABI = f'⟨[⟨"Token", 16, 4, {NAMED}, 0, true⟩, ⟨"Token", 16, 4, {NAMED}, 1, false⟩], [(2, 32)], 32, 0, 0⟩'
    BLOCKS = f"[⟨0, 16, 4, {PARTS}, true⟩, ⟨1, 16, 4, {PARTS}, false⟩]"
    MODEL = f"Option (Claim.Contents {PARTS}) → Claim.Contents {PARTS} → BitVec 32 → BitVec 32"
    RIGHT = r"depend on axiom .*(prove|satisfiable)"

    def shape(self):
        token = ["Token", 16, 4, ["list", "StructField", *(["StructField.mk", *f] for f in self.FIELDS)]]
        return ["StructShape.mk", ["list", "StructArg", ["StructArg.mk", *token, 0, True], ["StructArg.mk", *token, 1, False]],
                ["list", "pair", ["pair", 2, 32]], 32, 0, 0]

    def image(self):
        return f"""def abi : Certify.StructShape := {self.ABI}
abbrev blocks : List Claim.Block := {self.BLOCKS}
def steps (_ : State) (_ : Claim.Ins blocks) : Nat := 2
def Same (s : State) (g : Vector (BitVec 64) 31) : Prop := ∀ j (hj : j < 31), 1 ≤ j → g[j] = s.regs.gpr[j]
def Done (s : State) (acc : BitVec 32) (u : State) : Prop :=
  ∃ g : Vector (BitVec 64) 31, atState s g s.regs.SP_EL0 none (initial s).V u ∧ Same s g ∧ (g[0]).extractLsb' 0 32 = acc
def Spec (img : Image) (shape : Certify.StructShape) (f : {self.MODEL}) : Prop :=
  shape = abi ∧ ∀ (plan : AccessPlan) (E : Env) (s : State) (xs : Claim.Ins blocks),
    Loaded img plan E → E.Safe → CodeDet E.code → At E (site img 0) s → Claim.All s blocks xs →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ dst, Run E (steps s xs) s dst ∧ Recorded plan E (Claim.InAreas (Claim.areas s blocks xs)) (steps s xs) s dst ∧
      dst.regs._PC = E.ret ∧ Done s (f xs.1 xs.2.1 ((s.regs.gpr[2]).extractLsb' 0 32)) dst
axiom prove (img : Image) (shape : Certify.StructShape) (f : {self.MODEL}) (fit : shape = abi)
    (value : ∀ t0 t1 (x2 : BitVec 64), 0#32 = f t0 t1 (x2.extractLsb' 0 32)) : Spec img shape f
"""

    def author(self):
        """What the layout and certify lines of part A give."""
        return f"""import {self.NS}.Gen.Image
open CertiFFI.Card.Entry.CallSafety
abbrev Token.parts : List Claim.Part := {self.PARTS}
abbrev Token := Claim.Contents Token.parts
abbrev Token.kind (x : Token) : BitVec 8 := x.1[0]
abbrev Token.tag (x : Token) : BitVec 32 := x.2.1[0]
abbrev Token.weight (x : Token) : BitVec 32 := x.2.2.1[0]
abbrev Token.bin (x : Token) : Vector (BitVec 16) 2 := x.2.2.2.1
abbrev Token.structABI : String × Nat × Nat × List Certify.StructField := ("Token", 16, 4, {self.NAMED})
def zero (_ : Option Token) (_ : Token) (_ : BitVec 32) : BitVec 32 := 0
theorem Demo.bump.certified : {self.NS}.Demo.bump.Spec {self.NS}.image {self.ABI} zero :=
  {self.NS}.Demo.bump.prove _ _ _ rfl (fun _ _ _ => rfl)
"""

    def witnesses(self):
        case, null = (f"{self.NS}.Concrete.bump.{c}" for c in ("structCase", "nullCase1"))
        fn = f"{self.NS}.Demo.bump"
        return f"""import {self.NS}.Author
import {self.NS}.Gen.Cases
open CertiFFI.Card.Entry.CallSafety
axiom {case}.satisfiable : Claim.ReadsBlocks.Satisfiable
  ⟨{self.AT:#x}#64, {fn}.listing, {fn}.width⟩ {self.BLOCKS}
theorem {case}.witnessed : {case}.Result _root_.Demo.bump.certified := trivial
theorem {null}.witnessed : {null}.Result _root_.Demo.bump.certified := trivial
"""

    def answer(self, image=None, author=None, witnesses=None, shape=None, **more):
        from . import linked, typed_spec
        from .test_claim import OPENS

        fn = linked._function("bump", self.AT, self.WORDS, ())
        library = "import CertiFFI.Card.Entry.CallSafety."
        self.compile("Gen.Paths", "".join(library + m + "\n" for m in ("LayoutPlan", "Return", "StructCertify")) +
                     "\nnoncomputable section\n" + linked.emit_image({"bump": fn}, self.NS, "Demo") + "\nend\n")
        space = f"{self.NS}.Demo.bump"
        self.compile("Gen.Image", f"import {self.NS}.Gen.Paths\nnoncomputable section\nnamespace {space}\n{OPENS}"
                     f"{typed_spec.emit_common()}\n{image or self.image()}end {space}\nend\n")
        self.compile("Author", author or self.author())
        self.compile("Gen.Cases", f"import {self.NS}.Gen.Image\nopen CertiFFI.Card.Entry.CallSafety\n"
                     + "".join(f"def {self.NS}.Concrete.bump.{case}.Result {{model : {self.MODEL}}}\n"
                               f"    (_ : {space}.Spec {self.NS}.image {space}.abi model) : Prop := True\n"
                               for case in ("structCase", "nullCase1")))
        self.compile("Gen.Witnesses", witnesses or self.witnesses())
        request = dict(symbol="bump", model="zero", shape=shape or self.shape(), cases=["structCase", "nullCase1"], code=[self.AT, self.WORDS], widths=["struct", [], 32, []])
        request.update(more)
        request = {k: v for k, v in request.items() if v is not None}
        return self.judge(request)

    def judge(self, request):
        return decision(self.lean("--run", str(ACCEPT), "accept", self.NS, "Demo", json.dumps([request])).stdout)

    def changed(self, text, *pairs):
        for old, new in pairs:
            self.assertIn(old, text)
            text = text.replace(old, new)
        return text

    def refused(self, reason, **parts):
        with self.assertRaisesRegex(ValueError, reason):
            self.answer(**parts)

    def test_right_struct(self):
        self.refused(self.RIGHT)

    def model(self, text, more=""):
        """The author module with another model. All of them are 0, so that the proof stays."""
        old = "def zero (_ : Option Token) (_ : Token) (_ : BitVec 32) : BitVec 32 := 0\n"
        return self.changed(self.author(), (old, more + text + "\n"))

    # The same sizes as Token, with two names exchanged. For Lean both are one type.
    PAIR = """abbrev Pair := Claim.Contents Token.parts
abbrev Pair.weight (x : Pair) : BitVec 32 := x.2.1[0]
abbrev Pair.tag (x : Pair) : BitVec 32 := x.2.2.1[0]
"""

    def test_struct_model(self):
        """Right models that use the fields, so that the second reading of the model refuses no right one."""
        for name, text in (
                ("fields", "def zero (t : Option Token) (u : Token) (n : BitVec 32) : BitVec 32 :=\n"
                 "  (fun _ => 0) (match t with | some x => x.tag + u.weight + n | none => u.tag)"),
                ("array and helper", "def Token.first (t : Token) : BitVec 16 := t.bin[0]\n"
                 "def zero (t : Option Token) (u : Token) (_ : BitVec 32) : BitVec 32 :=\n"
                 "  (fun _ => 0) (if t.isSome then u.first else u.bin[1])"),
                ("equations", "def zero : Option Token → Token → BitVec 32 → BitVec 32\n"
                 "  | some x, u, n => (fun _ => 0) (x.tag + u.tag + n)\n  | none, _, _ => 0")):
            with self.subTest(name):
                # `rfl` needs the cases of the pointer here.
                author = self.changed(self.model(text), ("fun _ _ _ => rfl", "fun t _ _ => by cases t <;> rfl"))
                self.refused(self.RIGHT, author=author)

    def test_struct_mixed_up(self):
        """Attacks 23 to 25: a struct for another one with the same sizes, and places without a declared name."""
        for name, text, more in (
                ("type of an argument", "def zero (_ : Option Token) (_ : Pair) (_ : BitVec 32) : BitVec 32 := 0", self.PAIR),
                ("type below Option", "def zero (_ : Option Pair) (_ : Token) (_ : BitVec 32) : BitVec 32 := 0", self.PAIR),
                ("field of the other struct", "def zero (_ : Option Token) (u : Token) (_ : BitVec 32) : BitVec 32 :=\n"
                 "  (fun _ => 0) (Pair.tag u)", self.PAIR),
                ("one of two", "def zero (_ : Option Token) (u : Token) (_ : BitVec 32) : BitVec 32 :=\n"
                 "  let v : Pair := u\n  (fun _ => 0) v.tag", self.PAIR),
                ("a name that the layout does not have", "def zero (_ : Option Token) (u : Token) (_ : BitVec 32) : BitVec 32 :=\n"
                 "  (fun _ => 0) u.mass", "abbrev Token.mass (x : Token) : BitVec 32 := x.2.1[0]\n"),
                ("a place", "def zero (_ : Option Token) (u : Token) (_ : BitVec 32) : BitVec 32 :=\n"
                 "  (fun _ => 0) u.2.1[0]", "")):
            with self.subTest(name):
                self.refused("does not use the structs as the certify line declares them", author=self.model(text, more))

    def test_struct_projections(self):
        for name, reason, *pairs in (
                ("exchanged names", r"Token\.tag is not the field of struct Token at offset 4",
                 ("BitVec 32 := x.2.1[0]", "BitVec 32 := x.2.2.1[0] "), ("BitVec 32 := x.2.2.1[0]\n", "BitVec 32 := x.2.1[0]\n")),
                ("exchanged elements", r"Token\.bin is not the field", (":= x.2.2.2.1\n", ":= #v[x.2.2.2.1[1], x.2.2.2.1[0]]\n")),
                # The type `Token` stays the same, so only the comparison of `parts` can see this.
                ("wrong offset", r"Token\.parts is not the list of places",
                 (f"Token.parts : List Claim.Part := {self.PARTS}",
                  "Token.parts : List Claim.Part := " + self.PARTS.replace("⟨4, 4, 1⟩", "⟨0, 4, 1⟩"))),
                ("exchanged names in structABI", r"Token\.structABI is not the declared layout",
                 (f'("Token", 16, 4, {self.NAMED})', '("Token", 16, 4, ' + self.NAMED.replace('"tag"', '"t"').replace(
                     '"weight"', '"tag"').replace('"t"', '"weight"') + ")")),
                ("alignment in structABI", r"Token\.structABI is not", ('("Token", 16, 4,', '("Token", 16, 8,'))):
            with self.subTest(name):
                self.refused(reason, author=self.changed(self.author(), *pairs))
        with self.subTest("a field is missing"):
            text = self.author()
            self.refused(r"Token\.weight is not", author=text.replace(
                "abbrev Token.weight (x : Token) : BitVec 32 := x.2.2.1[0]\n", ""))

    def test_struct_request(self):
        """The certify line says something else than the generated text, or something senseless."""
        def every(place, value):
            shape = self.shape()
            for arg in shape[1][2:]:
                arg[place] = value
            return shape
        fields = lambda *changes: ["list", "StructField", *(["StructField.mk", *f] for f in changes)]
        kind, tag, weight, bin_ = self.FIELDS
        self.refused(r"Token\.structABI is not", shape=every(3, 8))
        swapped = fields(kind, ("weight", *tag[1:]), ("tag", *weight[1:]), bin_)
        self.refused(r"Token\.structABI is not", shape=every(4, swapped))
        # The author's module agrees with the request. Only the generated claim has the old alignment.
        eight = self.changed(self.author(), ('"Token", 16, 4,', '"Token", 16, 8,'))
        cert = eight.index("theorem Demo.bump.certified")
        eight = eight[:cert] + self.author()[self.author().index("theorem Demo.bump.certified"):]
        self.refused("the generated claim is about another shape", shape=every(3, 8), author=eight)
        flipped = self.shape()
        flipped[1][2][6] = False
        # The reading of the model comes first. Behind it the comparison of the shapes refuses both as well.
        types = "does not use the structs as the certify line declares them"
        with self.subTest("null dropped"):
            self.refused(types, shape=flipped)
        dropped = self.shape()
        del dropped[1][3]
        with self.subTest("an argument dropped"):
            self.refused(types, shape=dropped)
        for name, shape, reason in (
                ("type and size", every(4, fields(kind, ("tag", "U16", 4, 4, 1), weight, bin_)), "U16 does not have 4 bytes"),
                ("no field", every(4, fields()), "has no field"),
                ("frame", [*self.shape()[:5], 16], "not a struct shape with frame 0")):
            with self.subTest(name):
                self.refused(reason, shape=shape)
        one = self.shape()
        one[1][3][3] = 8
        self.refused("two layouts for struct Token", shape=one)
        same = self.shape()
        same[1][3][5] = 0
        self.refused("two arguments in one register", shape=same)
        self.refused("the request does not fit the shape", widths=["struct", [], 64, []])
        self.refused("the request does not fit the shape", widths=["record", [], 32, []])
        self.refused("the request names no form", widths=None)
        for name, cases in (("no example", []), ("no example with 0", ["structCase"]), ("only 0", ["nullCase1"]),
                            ("one too many", ["structCase", "nullCase1", "nullCase2"])):
            with self.subTest(name):
                self.refused("the examples should be structCase, nullCase1, but the request|witnessed uses", cases=cases)

    def test_struct_header(self):
        """Request, author and image agree on a struct whose size is no multiple of its alignment."""
        for name in ("ABI", "BLOCKS"):
            old = getattr(self, name)
            self.addCleanup(setattr, self, name, old)
            setattr(self, name, old.replace("16, 4, [", "18, 4, ["))
        shape = self.shape()
        for arg in shape[1][2:]:
            arg[2] = 18
        self.refused("the library does not allow this certify line with this `struct` line", shape=shape,
                     author=self.changed(self.author(), ('("Token", 16,', '("Token", 18,')))

    def test_struct_claim(self):
        first = f"⟨0, 16, 4, {self.PARTS}, true⟩"
        for name, *pairs in (
                ("x18 not kept", ("1 ≤ j →", "19 ≤ j →")),
                ("other alignment", (f"abbrev blocks : List Claim.Block := [{first}",
                                     f"abbrev blocks : List Claim.Block := [{first.replace('16, 4', '16, 8')}")),
                ("other offset", (f"abbrev blocks : List Claim.Block := [{first}",
                                  f"abbrev blocks : List Claim.Block := [{first.replace('⟨8, 4', '⟨4, 4')}")),
                ("other register", (f"abbrev blocks : List Claim.Block := [{first}",
                                    f"abbrev blocks : List Claim.Block := [{first.replace('⟨0, 16', '⟨3, 16')}")),
                ("a block twice", ("Claim.All s blocks xs", "Claim.All s blocks xs → Claim.All s blocks xs")),
                ("a block dropped from the scope", ("Claim.InAreas (Claim.areas s blocks xs)",
                                                    "Claim.InAreas ((Claim.areas s blocks xs).take 1)")),
                ("any access", ("(Claim.InAreas (Claim.areas s blocks xs))", "(fun _ => True)")),
                ("the first pointer is never 0", ("Claim.All s blocks xs →",
                                                  "Claim.All s blocks xs → s.regs.gpr[0] ≠ 0 →")),
                ("the first pointer is always 0", ("f xs.1 xs.2.1", "f none xs.2.1")),
                ("other number", ("s.regs.gpr[2]).extractLsb'", "s.regs.gpr[3]).extractLsb'")),
                ("value not stated", ("0 32 = acc", "0 32 = (g[0]).extractLsb' 0 32")),
                ("return not stated", ("dst.regs._PC = E.ret ∧", "E.ret = E.ret ∧")),
                ("empty claim", ("Loaded img plan E →", "False → Loaded img plan E →")),
                ("claim is True", ("  shape = abi ∧ ∀ (plan", "  True ∨ shape = abi ∧ ∀ (plan"))):
            with self.subTest(name):
                self.refused("does not give the claim of the library", image=self.changed(self.image(), *pairs))

    def test_struct_satisfiable(self):
        text = self.witnesses()
        first, second = (f"⟨{r}, 16, 4, {self.PARTS}, {null}⟩" for r, null in ((0, "true"), (1, "false")))
        for name, new in (("one struct left out", f"[{first}]"), ("no struct", "[]"),
                          ("not or null", f"[{first.replace('true', 'false')}, {second}]"),
                          ("alignment", f"[{first.replace('16, 4', '16, 8')}, {second}]")):
            with self.subTest(name):
                self.refused("does not show that a call can meet all conditions",
                             witnesses=self.changed(text, (self.BLOCKS, new)))
        with self.subTest("other code"):
            self.refused("does not show that a call can meet all conditions",
                         witnesses=self.changed(text, (f"{self.AT:#x}#64", f"{self.AT + 4:#x}#64")))
        with self.subTest("missing"):
            self.refused("satisfiable is missing", witnesses=text.replace("satisfiable", "possible"))
        with self.subTest("missing in the example with 0"):
            # `satisfiable` stands only in structCase, for all structs. The example with 0 has to state its result.
            line = next(line for line in text.splitlines(True) if "nullCase1.witnessed" in line)
            self.refused("nullCase1.witnessed does not state the result", witnesses=self.changed(text, (line, "")))
        with self.subTest("another name in the example with 0"):
            # Only the last theorem of a case may use the author's certificate, and this one is not it.
            self.refused("nullCase1.possible uses Demo.bump.certified from the author file",
                         witnesses=self.changed(text, ("nullCase1.witnessed", "nullCase1.possible")))

    def test_struct_words_belong_to_the_library(self):
        """The image does not import StructClaim and declares one of its names."""
        self.compile("Gen.Paths", PATHS.format(ns=self.NS))
        self.compile("Gen.Image", IMAGE.format(ns=self.NS) +
                     "def CertiFFI.Card.Entry.CallSafety.Claim.ReadsBlocks : Prop := True\n")
        self.compile("Author", rendered(HEAD + ONE + cert("plusOne"), self.NS))
        self.compile("Gen.Cases", f"import {self.NS}.Gen.Image\n")
        self.compile("Gen.Witnesses", f"import {self.NS}.Author\n")
        request = dict(symbol="bump", model="plusOne", shape=self.shape(), cases=["structCase"],
                       code=[self.AT, self.WORDS], widths=["struct", [], 32, []])
        with self.assertRaisesRegex(ValueError, r"replaying declaration '.*Claim\.ReadsBlocks'"):
            self.judge(request)

    def test_struct_macro(self):
        """The real layout and certify lines give what the check expects, and the pass shows the layout."""
        text = """layout Demo from image using AAPCS64
  struct Token size 16 [kind : U8 @ 0, tag : U32 @ 4, weight : U32 @ 8, bin : U16[2] @ 12]
def zero (_ : Option Token) (_ : Token) (_ : BitVec 32) : BitVec 32 := 0
certify Demo.bump (a : roStruct Token @ x0 or null) (b : roStruct Token @ x1) (n : U32 @ x2)
  returns U32 @ x0 frame 0 keeps abi models zero by
    rfl
"""
        from .matrix import declared_shape
        from .struct_spec import interfaces

        shape = declared_shape(interfaces(text)[1]["bump"])
        self.assertEqual(shape, self.shape())
        self.refused(self.RIGHT, author=rendered(text, self.NS), shape=shape)
        self.assertIn("struct Token size 16", test_accept.AcceptTests.answer(self, text)["shown"][0]["layout"])


    def test_struct_own_claim(self):
        """A name of the library that the image declares again in its own namespace, where it would win."""
        for name, line in (("All is False", "def Claim.All (_ : State) (bs : List Claim.Block) (_ : Claim.Ins bs) : Prop := False\n"),
                           ("InAreas is True", "def Claim.InAreas (_ : List Claim.Area) (_ : BitVec 64) : Prop := True\n")):
            with self.subTest(name):
                self.refused("does not give the claim of the library",
                             image=self.changed(self.image(), ("def Spec ", line + "def Spec ")))


@unittest.skipUnless(READY and PACKAGES and all(m.is_file() for m in STRUCTS),
                     "build CertiFFI.Card.Entry.CallSafety.StructCertify first")
class RealStructTests(unittest.TestCase):
    """The modules that the generator writes for `return t ? t->len : 0;`. No axioms: the certificate is accepted."""
    NS = "Stand"
    lean, compile, setUp, judge = test_accept.AcceptTests.lean, test_accept.AcceptTests.compile, test_accept.AcceptTests.setUp, StructTests.judge
    changed = StructTests.changed
    AT, WORDS = 0x1000, (0xB4000040, 0xB9400400, 0xD65F03C0)  # cbz x0, L; ldr w0, [x0, #4]; L: ret
    MODEL = "def tokenLen : Option Token → U32 | some t => t.len | none => 0\n"
    LAYOUT = """layout Demo from image using AAPCS64
  struct Token size 24 [kind : U8 @ 0, len : U32 @ 4, pos : U64 @ 8, line : U16 @ 16]
"""
    # The same places as Token, with two names exchanged.
    HEAD = "  struct Head size 24 [kind : U8 @ 0, pos : U32 @ 4, len : U64 @ 8, line : U16 @ 16]\n"
    OWN = "def len (_ : Token) : U32 := 7\n"

    def text(self, body, model="tokenLen"):
        return (f"abbrev U32 := BitVec 32\n{self.LAYOUT}{body}"
                f"certify Demo.f (t : roStruct Token @ x0 or null) returns U32 @ x0 frame 0 keeps abi models {model}\n")

    def with_unused_structs(self):
        """struct_spec refuses a struct that no argument has. This switches the rule off, to test what accept.lean does without it."""
        from unittest.mock import patch
        from . import struct_spec

        off = patch.object(struct_spec, "_all_used", lambda structs, pointers: None)
        off.start()
        self.addCleanup(off.stop)

    def made(self, text, change=lambda made: made):
        """Compile the five modules, and ask about the model as a run does."""
        from unittest.mock import patch
        from . import certification, linked, user_text

        fn = linked._function("f", self.AT, self.WORDS, ())
        with patch.object(linked, "load_image", return_value={"f": fn}):
            made = certification.generate(None, text, self.NS, author_module=f"{self.NS}.Author")
        made = change(dict(made))
        source = rendered(text, self.NS)
        for module in ("Gen.Paths", "Gen.Image", "Author", "Gen.Cases", "Gen.Witnesses"):
            file = self.compile(module, source if module == "Author" else made[module[4:]])
            if module == "Author":
                start = user_text.begin(text.encode(), source.encode(), self.NS, 1)
                decision(self.lean("--run", str(ACCEPT), "model", str(file), str(start), self.NS).stdout)

    def answer(self, text, change=lambda made: made, model="tokenLen", **request):
        from . import matrix, struct_spec

        self.made(text, change)
        abi = struct_spec.interfaces(text)[1]["f"]
        asked = dict(symbol="f", model=model, shape=matrix.declared_shape(abi), cases=list(matrix.witnessed("struct", abi)), code=[self.AT, self.WORDS], widths=matrix.claim_request("struct", {"f": abi}, ["f"])[1]["f"])
        return self.judge({**asked, **request})

    def test_real_struct(self):
        self.assertEqual(self.answer(self.text(self.MODEL))["claims"], ["f: ReadsBlocks, keeps x1 to x30"])

    def test_two_meanings(self):
        """`len` below Token is the field, and the message shows the author's `len` beside it."""
        for name, body, model in (
                ("in a helper", self.OWN + "def Token.value (t : Token) : U32 := len t\n"
                 "def tokenLen : Option Token → U32 | some t => t.value | none => 0\n", "tokenLen"),
                ("in the model", self.OWN + "def Token.tokenLen : Option Token → U32 | some t => len t | none => 0\n",
                 "Token.tokenLen")):
            with self.subTest(name), self.assertRaisesRegex(
                    ValueError, r"^`len` in line 5 of the author file can mean two things: the field `len` of `Token` or your definition "
                    r"`len` \(line 4\)\. Lean takes the field here, and a reader can take the other\. Give one of the two "
                    r"another name and run the tool again\."):
                self.answer(self.text(body, model), model=model)

    def test_two_names_of_a_struct(self):
        """N1 behind a dot. `Row` is a second name of Token, so `(asRow t).pos` is `Row.pos` and not the field."""
        text = """abbrev Row := Token
def Row.pos (r : Row) : U32 := r.len
def asRow (t : Token) : Row := t
def helper : Option Token → U32 | some t => (asRow t).pos | none => 0
def header : Option Row → U32 | some t => t.pos | none => 0
def letted : Option Token → U32 | some t => (let u : Row := t; u.pos) | none => 0
def field : Option Token → U32 | some t => t.pos.setWidth 32 | none => 0
def Line := Row
def Line.line (r : Line) : U32 := Token.len r
def asLine (t : Token) : Line := t
def chain : Option Token → U32 | some t => (asLine t).line | none => 0
def Row.only (r : Row) : U32 := r.len
def single : Option Token → U32 | some t => (asRow t).only + t.len | none => 0
def len (t : Token) : U32 := t.len
def viaLen : Option Token → U32 | some t => len t | none => 0
def Token.inside : Option Token → U32 | some t => len t | none => 0
def other : Option Token → Head → U32 | some t, h => t.len + h.len.setWidth 32 | none, h => h.pos
"""
        self.with_unused_structs()
        self.LAYOUT = self.LAYOUT + self.HEAD
        self.made(self.text(text + self.MODEL))
        ask = lambda model: test_accept.AcceptTests.answer(self, self.text(text + self.MODEL, model))
        for model, name, taken in (("helper", "pos", "your definition"), ("header", "pos", "your definition"),
                                   ("letted", "pos", "your definition"), ("field", "pos", "the field"), ("chain", "line", "your definition")):
            with self.subTest(model), self.assertRaisesRegex(
                    ValueError, rf"^`{name}` in line [0-9]+ of the author file can mean two things: the field `{name}` of `Token` or your "
                    rf"definition `\w+\.{name}` \(line [0-9]+\)\. Lean takes {taken} here, and a reader can take the other\."):
                ask(model)
        with self.subTest("inside Token"), self.assertRaisesRegex(
                ValueError, r"^`len` in line [0-9]+ of the author file can mean two things: the field `len` of `Token` or your definition "
                r"`len` \(line [0-9]+\)\. Lean takes the field here"):
            ask("Token.inside")
        # `Head` has fields of the same names, but it is another struct, also for a reader.
        # Outside of Token, `len` alone is the definition only, and `t.len` is the field only.
        for model in ("single", "other", "tokenLen", "len", "viaLen"):
            with self.subTest(model):
                self.assertEqual(ask(model)["models"], [model])

    def test_a_struct_written_as_another_one(self):
        """`Token` and `Head` have the same places, so Lean drops the `Head` of `(t : Head).len` and takes `Token.len`."""
        text = """abbrev U64 := BitVec 64
abbrev Top := Head
def direct : Option Token → U32 | some t => (t : Head).len | none => 0
def oneType : Option Size → U32 | some s => (s : Point).x | none => 0
def second : Option Token → U32 | some t => (t : Top).len | none => 0
def option : Option Token → U32 | t => match (t : Option Head) with | some u => u.len | none => 0
def pair : Option Token → U32 | some t => let p := (t, t); (p : Head × Token).1.len | none => 0
def later : Option Token → U32 | some t => let u := (t : Head); u.len | none => 0
def piped : Option Token → U32 | some t => (t : Head) |>.len | none => 0
def plain (t : Token) : U32 := (t : Head).len
def honest : Option Token → U32 | some t => (t : Token).len + ((t, 0) : Token × U32).1.len + (t.pos : U64).setWidth 32 | none => (0 : U32)
def nothing : Option Token → U32 | some t => (match (none : Option Token) with | some u => u.len | none => t.len) | none => 0
def both : Option Token → Head → U32 | some t, h => (t : Token).len + (h : Head).pos | none, h => (h : Top).pos
"""
        self.with_unused_structs()
        self.LAYOUT += self.HEAD + "  struct Point size 8 [x : U32 @ 0, y : U32 @ 4]\n  struct Size size 8 [y : U32 @ 0, x : U32 @ 4]\n"
        self.made(self.text(text + self.MODEL))
        ask = lambda model: test_accept.AcceptTests.answer(self, self.text(text + self.MODEL, model))
        head, point = ("Token", "Head"), ("Size", "Point")
        for model, value, written, (taken, other), field in (
                ("direct", "t", "Head", head, "len"), ("oneType", "s", "Point", point, "x"), ("second", "t", "Top", head, "len"),
                ("option", "t", "Option Head", head, ""), ("pair", "p", "Head × Token", head, ""), ("later", "t", "Head", head, ""),
                ("piped", "t", "Head", head, "len"), ("plain", "t", "Head", head, "len")):
            said = f"Lean takes `{taken}.{field}` here, and a reader can take `{other}.{field}`. " if field else ""
            but = "" if written == other else f", not `{other}`"
            with self.subTest(model):
                with self.assertRaises(ValueError) as caught:
                    ask(model)
                line = self.text(text).split("\n").index(next(x for x in text.split("\n") if x.startswith(f"def {model} "))) + 1
                self.assertEqual(str(caught.exception).split("\n")[0], f"`{value}` in line {line} of the author file is written as "
                                 f"`{written}`, but its struct is `{taken}`{but}. {said}Use `{taken}` there.")
        for model in ("honest", "nothing", "both", "tokenLen"):
            with self.subTest(model):
                self.assertEqual(ask(model)["models"], [model])

    def test_a_struct_that_stays_in_the_term(self):
        """Here `Head` is left in the term, and the check that keeps the structs apart refuses it."""
        self.with_unused_structs()
        self.LAYOUT += self.HEAD
        for value in ("(let u : Head := t; u.pos)", "((t, 0) : Head × U32).1.pos"):
            text = self.text(f"def tokenLen : Option Token → U32 | some t => {value} | none => 0\n")
            with self.subTest(value), self.assertRaisesRegex(ValueError, "does not use the structs as the certify line declares them"):
                self.answer(text)

    def test_names_of_struct_arguments(self):
        """N2 and N3 with two structs of one type."""
        from . import matrix
        defs = """def beyond (b a : Token) : U32 := a.len - b.len
def swapped (a b : Token) : U32 := beyond a b
def cases : Option Token → Option Token → U32
  | some a, some b => a.len - b.len
  | _, _ => 0
def flipped : Token → Token → U32 := flip beyond
"""
        self.made(self.text(defs + self.MODEL))
        for model, null, note, warning in (
                ("swapped", "", False, "WARNING: in swapped, line 5 of the author file, you call `beyond a b`, but `beyond` names its "
                 "arguments b, a, in this order. So inside `beyond`, `b` is your `a` and `a` is your `b`."),
                ("cases", " or null", True, ""), ("flipped", "", True, "")):
            with self.subTest(model):
                text = self.text(defs + self.MODEL).replace("(t : roStruct Token @ x0 or null)", f"(a : roStruct Token @ x0{null}) "
                                                            f"(b : roStruct Token @ x1{null})").replace("models tokenLen", f"models {model}")
                answer = test_accept.AcceptTests.answer(self, text)
                said = "".join(map(matrix.exchanged, answer["calls"]))
                self.assertTrue(said.startswith(warning) if warning else not said, said)
                line = matrix.unnamed(model, answer["certify"][0], answer["parameters"][0])
                self.assertEqual("Its first argument gets `a` (X0) of the certify line, its second gets `b` (X1)." in line, note, line)

    def test_import_of_the_examples(self):
        """No imported module is replayed, so Gen.Cases may import nothing but the modules of the generator."""
        file = self.dir / "Evil.lean"
        for name, text in (("axiom", "axiom Evil.bad : False\n"),
                           ("no kernel", "import Lean\nopen Lean Elab Command\nset_option debug.skipKernelTC true\n"
                            "run_cmd (liftCoreM (addDecl (Declaration.thmDecl { name := `Evil.bad, levelParams := [], "
                            "type := mkConst ``False, value := mkConst ``True.intro })))\n")):
            file.write_text(text)
            run = self.lean(f"--root={self.dir}", "-o", str(file.with_suffix(".olean")), str(file))
            self.assertEqual(run.returncode, 0, run.stdout)
            for module in ("Cases", "Witnesses"):
                def change(made):
                    return {**made, module: made[module].replace("import ", "import Evil\nimport ", 1)}
                with self.subTest(name + " in " + module), self.assertRaisesRegex(
                        ValueError, rf"generated module {module} imports a module .* \(Evil\)"):
                    self.answer(self.text(self.MODEL), change)

    def test_own_satisfiable(self):
        """A weaker `Satisfiable` in a namespace below."""
        def change(made):
            old = made["Cases"]
            start = old.index("theorem satisfiable :")
            end = old.index("present⟩", start) + len("present⟩")
            statement = old[start:old.index(":=", start)]
            return {**made, "Cases": old[:start] + "def Claim.ReadsBlocks.Satisfiable (_ : Claim.Code) (_ : List Claim.Block) : "
                    "Prop := True\n" + statement + ":= trivial" + old[end:]}
        with self.assertRaisesRegex(ValueError, "does not show that a call can meet all conditions"):
            self.answer(self.text(self.MODEL), change)

    def test_no_example_with_null(self):
        """Neither the request nor the modules have the example in which the argument is 0."""
        def change(made):
            cases, proofs = made["Cases"], made["Witnesses"]
            start = cases.index("namespace nullCase1")
            end = cases.index("end nullCase1", start) + len("end nullCase1")
            return {**made, "Cases": cases[:start] + cases[end:],
                    "Witnesses": proofs[:proofs.index(f"theorem _root_.{self.NS}.Concrete.f.nullCase1")]}
        with self.assertRaisesRegex(ValueError, "the examples should be structCase, nullCase1, but the request names structCase"):
            self.answer(self.text(self.MODEL), change, cases=["structCase"])

    def runs_as(self, made, case, other):
        """The example `case` runs with the state of `other`. Its own state keeps other names, for `satisfiable`."""
        import re

        text = made["Cases"]
        part = lambda name: text[text.index(f"namespace {name}\n"):text.index(f"\nend {name}\n")]
        old, state = part(case), part(other)
        state = state[state.index("abbrev args"):state.index("def Result ")]
        if "theorem present " in state:
            state = state[:state.index("theorem present ")]
        at = old.index("def Result ")
        words = r"(?<![\w.])(args|start|entered|given\d*|pointer\d+|xs)(?!\w)"
        return {**made, "Cases": self.changed(text, (old, re.sub(words, r"\1Own", old[:at]) + state + old[at:]))}

    def test_an_example_runs_with_its_own_structs(self):
        for case, other, reason in (("structCase", "nullCase1", "every struct has to be present"),
                                    ("nullCase1", "structCase", "exactly the arguments that it stands for have to be 0")):
            with self.subTest(case), self.assertRaisesRegex(
                    ValueError, rf"the example \S+\.{case}\.witnessed does not run with the structs that it stands for: {reason}\."):
                self.answer(self.text(self.MODEL), lambda made: self.runs_as(made, case, other))

    TWO = "def tokenLen : Option Token → Option Token → U32 | some t, _ => t.len | none, _ => 0\n"

    def two(self):
        return self.changed(self.text(self.TWO), ("(t : roStruct Token @ x0 or null)",
                                                  "(t : roStruct Token @ x0 or null) (u : roStruct Token @ x1 or null)"))

    def test_examples_with_two_structs(self):
        """Each of the four examples has other structs. No example but the first has both."""
        self.assertEqual(self.answer(self.two())["claims"], ["f: ReadsBlocks, keeps x1 to x30"])
        for case, other in (("nullCase1", "nullCase2"), ("nullCase2", "nullCase3"), ("structCase", "nullCase2")):
            with self.subTest(case), self.assertRaisesRegex(
                    ValueError, rf"the example \S+\.{case}\.witnessed does not run with the structs that it stands for"):
                self.answer(self.two(), lambda made: self.runs_as(made, case, other))

    def test_struct_words_without_struct(self):
        """`Row.structABI` of the author is no layout, and no message may speak of a layout."""
        text = HEAD + "def Row.structABI : U := 1\ndef plusOne (x : U) := x + Row.structABI\n" + cert("plusOne")
        test_accept.AcceptTests.build(self, text)
        self.assertIn("shown", test_accept.AcceptTests.answer(self, text))


if __name__ == "__main__":
    unittest.main()
