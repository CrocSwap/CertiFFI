# SPDX-License-Identifier: Apache-2.0
"""The generated claim of a scalar function against the definition of the library."""
import json
import re
from types import SimpleNamespace
import unittest
from unittest import mock

from . import call_graph, known_call, linked, matrix, test_accept, test_elfwords, test_premises, typed_spec
from .matrix import ACCEPT, claim_request, decision, declared_shape, form, interfaces_for
from .test_accept import BUILT, HEAD, ONE, READY, cert, rendered

CLAIM = BUILT / "CertiFFI/Card/Entry/CallSafety/Claim.olean"
AT, RET = 0x80000200, 0xD65F03C0
EXACT = (0x91000400, RET)                 # add x0, x0, #1
SCALAR = (0x91000401, 0x91000020, RET)    # add x1, x0, #1; add x0, x1, #0
# stp x29, x30, [sp, #-16]!; bl bump; ldp x29, x30, [sp], #16; ret
CALLER = (0xA9BF7BFD, 0x97FFFFFD, 0xA8C17BFD, RET)
OPENS = """open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
"""


class AlignTests(unittest.TestCase):
    def test_no_access_counts_as_none(self):
        """`align` names every instruction. An access to more than one byte must not stand among those with 1."""
        root = ACCEPT.parents[3] / "CertiFFI/Card"
        accesses = re.findall(r"^  \| (\w+) : LoadStore\.", (root / "Walk/Listing.lean").read_text(), re.M)
        self.assertGreater(len(accesses), 30)
        text = (root / "Entry/CallSafety/Claim.lean").read_text()
        single, none = text[text.index("  -- One byte.\n"):text.index("where\n  /-- The size bit")].split("  -- No access to data.\n")
        self.assertFalse([x for x in re.findall(r"\.(\w+)", single) if not re.match(r"(ld|st)u?rs?b", x)])
        self.assertFalse(set(accesses) & set(re.findall(r"\.(\w+)", none)))


@unittest.skipUnless(READY and CLAIM.is_file() and test_elfwords.PACKAGES,
                     "build CertiFFI.Card.Entry.CallSafety.Claim first")
class ClaimTests(unittest.TestCase):
    """The claim is the generator's text. Its proof is an axiom, so a right claim is refused for that alone."""
    NS, _base = "Stand", test_accept.AcceptTests
    lean, compile = _base.lean, _base.compile
    setUp = test_elfwords.CodeTests.setUp

    def image(self, words, change=lambda text: text, claimed=64):
        fn = linked._function("bump", AT, words, ())
        abi = typed_spec.Interface(0, 0, result_bits=claimed)
        low = "scalarValue x" if claimed == 64 else f"BitVec.extractLsb' 0 {claimed} (scalarValue x)"
        self.compile("Gen.Paths", "import CertiFFI.Card.Entry.CallSafety.LayoutPlan\n"
                     "import CertiFFI.Card.Entry.CallSafety.Return\nimport CertiFFI.Card.Entry.CallSafety.Certify\n"
                     "\nnoncomputable section\n" + linked.emit_image({"bump": fn}, self.NS, "Demo") + "\nend\n")
        spec = change(typed_spec.emit_common() + "\n" + typed_spec.emit(fn.rows, abi))
        self.compile("Gen.Image", f"import {self.NS}.Gen.Paths\nnoncomputable section\n"
                     f"namespace {self.NS}.Demo.bump\n{OPENS}{spec}\n"
                     "def scalarValue (x : BitVec 64) : BitVec 64 := x + 1#64\n"
                     f"axiom prove (img : Image) (shape : Certify.Shape) (f : BitVec 64 → BitVec {claimed})\n"
                     f"    (fit : shape = abi) (value : ∀ x, {low} = f x) : Spec img shape f\n"
                     f"end {self.NS}.Demo.bump\nend\n")

    def answer(self, words, change=lambda text: text, bits=(64,), result=64, claimed=64):
        """`claimed` is the width in the certify line and in the claim, `result` the width that is asked for."""
        author = HEAD + ONE + cert("plusOne")
        if claimed < 64:
            author = (f"abbrev U{claimed} := BitVec {claimed}\n" + HEAD + f"def plusOne (x : U) : U{claimed} := (x + 1).setWidth {claimed}\n"
                      + cert("plusOne").replace("returns x0", f"returns U{claimed} @ x0"))
        self.image(words, change, claimed)
        self.compile("Author", rendered(author, self.NS))
        self.compile("Gen.Cases", f"import {self.NS}.Gen.Image\n")
        self.compile("Gen.Witnesses", f"import {self.NS}.Author\n")
        request = dict(symbol="bump", model="plusOne", shape=["BoundShape.mk", False, 0, ["none"], 0, 0], cases=[], interrupted=False,
                       code=[AT, words], scalar=dict(bits=bits, result=result, reaches=[]))
        return decision(self.lean("--run", str(ACCEPT), "accept", self.NS, "Demo", json.dumps([request])).stdout)

    def refused(self, reason, *args, **kw):
        with self.assertRaisesRegex(ValueError, reason):
            self.answer(*args, **kw)

    def test_right_claims(self):
        for words in (EXACT, SCALAR):
            with self.subTest(len(words)):
                self.refused("depend on axiom .*prove", words)

    def test_other_claims(self):
        def replaced(old, new):
            def change(text):
                self.assertEqual(text.count(old), 1, old)
                return text.replace(old, new)
            return change
        for name, old, new in (
                ("value not stated", " ∧ g[0] = acc\n", " ∧ acc = acc\n"),
                ("registers not kept", "2 ≤ j →", "19 ≤ j →"),
                ("other argument", "f s.regs.gpr[0]", "f s.regs.gpr[1]"),
                ("premise added", "    E.ret.toNat < 2^55 →", "    s.regs.gpr[1] = 0 → E.ret.toNat < 2^55 →"),
                ("return not stated", "dst.regs._PC = E.ret ∧", "E.ret = E.ret ∧"),
                ("any data access", "(fun _ => False)", "(fun _ => True)"),
                ("empty claim", "Loaded img plan E →", "False → Loaded img plan E →")):
            with self.subTest(name):
                self.refused("is not the scalar claim", SCALAR, replaced(old, new))
        self.refused("is not the scalar claim", SCALAR, bits=(32,))

    def test_width_of_the_result(self):
        """A claim about 8 or 16 bits passes for no other width, and no other claim passes for it."""
        for claimed in (8, 16, 32, 64):
            for asked in (8, 16, 32, 64):
                with self.subTest(claimed=claimed, asked=asked):
                    self.refused("depend on axiom .*prove" if claimed == asked else "is not the scalar claim",
                                 SCALAR, result=asked, claimed=claimed)

    def test_model_wider_than_the_result(self):
        """For 200 + 100 the caller of a uint8_t function gets 44. A model that says 300 does not fit `returns U8`."""
        self.image(SCALAR, claimed=8)
        file = self.dir / "Author.lean"
        file.write_text(rendered("abbrev U8 := BitVec 8\n" + HEAD + ONE + cert("plusOne").replace("returns x0", "returns U8 @ x0"),
                                 self.NS))
        run = self.lean(str(file))
        self.assertNotEqual(run.returncode, 0)
        name, has, needs = matrix.wrong_type(run.stdout, ["plusOne"])
        self.assertEqual((name, needs), ("plusOne", "U → U8"), run.stdout)
        self.assertRegex(has, r"→ (U|BitVec 64)$")

    def caller(self, change=lambda text: text, reaches=("bump",), frame=16):
        """`top` saves x30, calls `bump` and goes on. Only the proofs are missing."""
        top = AT + 4 * len(EXACT)
        bodies = {"bump": (AT, EXACT), "top": (top, CALLER)}
        calls = {"bump": (), "top": (call_graph.Call("top", 1, "bl", AT, "bump"),)}
        fns = {n: linked._function(n, pc, words, calls[n]) for n, (pc, words) in bodies.items()}
        self.compile("Gen.Paths", "import CertiFFI.Card.Entry.CallSafety.LayoutPlan\n"
                     "import CertiFFI.Card.Entry.CallSafety.Return\nimport CertiFFI.Card.Entry.CallSafety.Certify\n"
                     "import CertiFFI.Card.Entry.CallSafety.VersionSnapshots\n"
                     "\nnoncomputable section\n" + linked.emit_image(fns, self.NS, "Demo") + "\nend\n")
        names = SimpleNamespace(root=self.NS, layout="Demo", reaches=("bump",))
        texts = {"bump": typed_spec.emit(fns["bump"].rows, typed_spec.Interface(0, 0)),
                 "top": change(known_call.linked_definition(names) + "\n" + typed_spec.emit(
                     fns["top"].rows, typed_spec.Interface(0, 0, frame=16), steps="4 + (2)", keep=1))}
        self.compile("Gen.Image", f"import {self.NS}.Gen.Paths\nnoncomputable section\n" + "".join(
            f"namespace {self.NS}.Demo.{n}\n{OPENS}{typed_spec.emit_common()}\n{text}\n"
            "axiom prove (img : Image) (shape : Certify.Shape) (f : BitVec 64 → BitVec 64) : Spec img shape f\n"
            f"end {self.NS}.Demo.{n}\n" for n, text in texts.items()) + "end\n")
        self.compile("Author", f"import {self.NS}.Gen.Image\ndef plusOne (x : BitVec 64) : BitVec 64 := x + 1\n" + "".join(
            f"theorem Demo.{n}.certified : {self.NS}.Demo.{n}.Spec {self.NS}.image ⟨0, none, 0, {size}⟩ plusOne :=\n"
            f"  {self.NS}.Demo.{n}.prove _ _ _\n" for n, size in (("bump", 0), ("top", frame))))
        self.compile("Gen.Cases", f"import {self.NS}.Gen.Image\n")
        self.compile("Gen.Witnesses", f"import {self.NS}.Author\n")
        requests = [dict(symbol=n, model="plusOne", shape=["BoundShape.mk", False, 0, ["none"], 0, size], cases=[],
                         interrupted=False, code=[pc, words], scalar=dict(bits=(64,), result=64, reaches=below))
                    for (n, (pc, words)), size, below in zip(bodies.items(), (0, frame), ((), reaches), strict=True)]
        return decision(self.lean("--run", str(ACCEPT), "accept", self.NS, "Demo", json.dumps(requests)).stdout)

    def test_right_caller(self):
        with self.assertRaisesRegex(ValueError, "depend on axiom .*prove"):
            self.caller()

    def test_other_callers(self):
        callee = f"_root_.{self.NS}.Demo.bump.Loaded img plan E"
        for name, old, new in (
                ("the callee's code is not asked for", callee, "True"),
                ("the caller's own code twice", callee, "Loaded img plan E"),
                ("no code of the caller", "    Loaded img plan E ∧", "    True ∧"),
                ("premise about the callee", callee, callee + " ∧ E.ret = 0"),
                ("writes below the stated stack are not mentioned", "(initial s).V V (bottom s) abi.frame", "(initial s).V V (bottom s) 32"),
                ("no word about the memory", "Versions.Effect (initial s).V V (bottom s) abi.frame", "True"),
                ("accesses anywhere", "KitMem.InFootX (bottom s) abi.frame", "fun _ => True"),
                ("less stack asked for", "ByteBudget E s (bottom s) abi.frame", "ByteBudget E s (bottom s) 8"),
                ("no room asked for", "(abi.frame ≤ s.regs.SP_EL0.toNat ∧", "(0 ≤ s.regs.SP_EL0.toNat ∧"),
                ("stack pointer moved", "atState s g s.regs.SP_EL0 none V u", "atState s g (bottom s) none V u"),
                ("x30 not kept", "1 ≤ j →", "1 ≤ j → j ≠ 30 →"),
                ("result not stated", "    g[0] = acc", "    acc = acc"),
                ("argument of the callee instead", "f s.regs.gpr[0]", "f s.regs.gpr[1]"),
                ("return not stated", "dst.regs._PC = E.ret ∧", "E.ret = E.ret ∧")):
            def change(text):
                self.assertEqual(text.count(old), 1, old)
                return text.replace(old, new)
            with self.subTest(name), self.assertRaisesRegex(ValueError, "of top is not the scalar claim"):
                self.caller(change)
        with self.assertRaisesRegex(ValueError, "of top is not the scalar claim"):
            self.caller(reaches=())

    def array(self, change=lambda text: text, size=8, end=False):
        """A function that returns 0 for every array. Its listing does not read, and the claim may still name the array."""
        words = (0xD2800000, RET)  # mov x0, #0
        fn = linked._function("bump", AT, words, ())
        abi = typed_spec.Interface(0, 0, length=1, end=end)
        self.compile("Gen.Paths", "import CertiFFI.Card.Entry.CallSafety.LayoutPlan\n"
                     "import CertiFFI.Card.Entry.CallSafety.Return\nimport CertiFFI.Card.Entry.CallSafety.Certify\n"
                     "\nnoncomputable section\n" + linked.emit_image({"bump": fn}, self.NS, "Demo") + "\nend\n")
        text = typed_spec.emit_common() + "\n" + typed_spec.emit(fn.rows, abi, steps="2")
        start, stop = text.index("theorem Input.span"), text.index("abbrev dataScope")
        spec = change(text[:start] + text[stop:])  # a proof about Input, which some changes below would break
        kind = "EndShape" if end else "Shape"
        self.compile("Gen.Image", f"import {self.NS}.Gen.Paths\nnoncomputable section\n"
                     f"namespace {self.NS}.Demo.bump\n{OPENS}{spec}\n"
                     f"axiom prove (img : Image) (shape : Certify.{kind}) (f : List (BitVec 64) → BitVec 64) :\n"
                     f"    Spec img shape f\nend {self.NS}.Demo.bump\nend\n")
        shape = ["BoundShape.mk", end, 0, ["some", 1], 0, 0]
        self.compile("Author", f"import {self.NS}.Gen.Image\ndef zero (_ : List (BitVec 64)) : BitVec 64 := 0\n"
                     f"namespace Demo.bump\ntheorem certified : {self.NS}.Demo.bump.Spec {self.NS}.image "
                     f"⟨0, some 1, 0, 0⟩ zero := {self.NS}.Demo.bump.prove _ _ _\nend Demo.bump\n")
        self.compile("Gen.Cases", f"import {self.NS}.Gen.Image\n")
        self.compile("Gen.Witnesses", f"import {self.NS}.Author\n")
        request = dict(symbol="bump", model="zero", shape=shape, cases=[], interrupted=False, code=[AT, words], widths=["array", [size], 64, []])
        return decision(self.lean("--run", str(ACCEPT), "accept", self.NS, "Demo", json.dumps([request])).stdout)

    def test_right_arrays(self):
        for end in (False, True):
            with self.subTest(end=end), self.assertRaisesRegex(ValueError, "depend on axiom .*prove"):
                self.array(end=end)

    def test_other_arrays(self):
        read = "ReadOK s (initial s).V (addr s.regs.gpr[0] i) 8 xs[i]"
        for name, old, new in (
                ("value not stated", " ∧ g[0] = acc\n", " ∧ acc = acc\n"),
                ("registers not kept", "1 ≤ j →", "19 ≤ j →"),
                ("model of another list", "Done s (f xs)", "Done s (f xs.tail)"),
                ("condition in a field", "low : ", "low : s.regs.gpr[5] = 0 ∧ "),
                ("field added", "structure Input (s : State) (xs : List (BitVec 64)) : Prop where\n",
                 "structure Input (s : State) (xs : List (BitVec 64)) : Prop where\n  more : s.regs.gpr[5] = 0\n"),
                ("only the empty array", f"    {read}", f"    {read} ∧ xs.length = 0"),
                ("stricter alignment", "% 8 = 0\n  read", "% 16 = 0\n  read"),
                ("premise added", "    Input s xs →", "    s.regs.gpr[5] = 0 → Input s xs →"),
                ("premise on the return", "E.ret.toNat < 2^55 →", "E.ret.toNat < 2^54 →"),
                ("return not stated", "dst.regs._PC = E.ret ∧", "E.ret = E.ret ∧"),
                ("access behind the array", "∃ i < 8 * n,", "∃ i < 8 * n + 8,"),
                ("another shape", "⟨0, some 1, 0, 0⟩", "⟨0, some 1, 0, 1⟩"),
                ("claim is True", "  shape = abi ∧ ∀ (plan", "  True ∨ shape = abi ∧ ∀ (plan")):
            def change(text):
                self.assertEqual(text.count(old), 1, old)
                return text.replace(old, new)
            with self.subTest(name), self.assertRaisesRegex(ValueError, "does not give the claim|unexpected fields|asks more of|another shape"):
                self.array(change)
        with self.assertRaisesRegex(ValueError, "asks more of the caller|does not give the claim"):
            self.array(size=4)

    def test_library_asks_no_more(self):
        """A condition of the library that no caller can meet would end here too: the examples meet the generated one."""
        for name, old, new in (("size", "low : ", "low : True ∨ "), ("reads", "ReadOK s (init", "True ∨ ReadOK s (init")):
            with self.subTest(name), self.assertRaisesRegex(ValueError, "asks more of the caller"):
                self.array(lambda text: text.replace(old, new))


# Every definition of the library, with functions of `test_premises.SHAPES` that must be compared with it.
FORMS = {
    "Array": ("array", "array to end", "array and scalar", "search with key"),
    "TwoArrays": ("search",),
    "Search": ("search to end", "search to end or null", "search for place", "search for place or null"),
    "SearchTwo": ("search in two", "search in two of one length", "search in second or null"),
    "ArrayLoop": ("values over array",),
    "NumberLoop": ("values",),
    "Tables": ("table", "table at any address"),
    "InPlace": ("fixed",),
    "Overlap": ("overlap",),
    "Records": ("record",),
    "ReadsBlocks": ("struct",),
    "Writes": ("fill", "fill to end", "copy", "mixed widths"),
    "Updates": ("update", "combine", "combine in place"),
}
COMPARE = """import accepting
open Lean PageOne in
unsafe def main (args : List String) : IO Unit := do
  let [asked, root] := args | return
  initSearchPath (← findSysroot)
  searchPathRef.modify (System.FilePath.mk root :: ·)
  let env := (← importModules #[{ module := `Check.Gen.Image }, { module := `CertiFFI.Card.Entry.CallSafety.Claim },
    { module := `CertiFFI.Card.Entry.CallSafety.StructClaim }, { module := `CertiFFI.Card.Entry.CallSafety.StructCertify }]
    {} 0).toKernelEnv
  for j in ← IO.ofExcept (Json.parse asked >>= (·.getArr?)) do
    let [r] ← IO.ofExcept (requests (Json.arr #[j]).compress) | return
    let some w := r.widths | return
    match ← (impliedClaim env `Check `Demo r w).toBaseIO with
    | .ok s => IO.println s!"compared: {s}"
    | .error e => IO.println s!"{if toString e == noClaim r then "not compared" else "refused"}: {e}"
"""


def without_theorems(text):
    """The comparison reads definitions only."""
    return "".join(part for part in re.split(r"(?m)^(?=\S)", text)
                   if not re.match(r"(@\[[^\]]*\] *)?(private |protected )*theorem\b", part))


class FormTests(unittest.TestCase):
    def test_every_form_has_an_example(self):
        """A form that is new in the generator needs a line in FORMS."""
        named = {name for names in FORMS.values() for name in names}
        self.assertEqual(named, {name for name, (kind, _, _) in test_premises.SHAPES.items() if kind != "scalar"})


@unittest.skipUnless(READY and CLAIM.is_file() and test_elfwords.PACKAGES,
                     "build CertiFFI.Card.Entry.CallSafety.Claim first")
class ComparedTests(unittest.TestCase):
    """Every form is compared with its definition. None may end as "not compared" unnoticed."""
    NS, _base = "Check", test_accept.AcceptTests
    lean, compile = _base.lean, _base.compile
    setUp = test_elfwords.CodeTests.setUp

    def compare(self, name, *changes):
        """The answers for one function: for the runner's request, then for each changed request."""
        _, header, ops = test_premises.SHAPES[name]
        modules = test_premises.generate(header, ops)
        for module in ("Paths", "Image"):
            self.compile(f"Gen.{module}", without_theorems(modules[module]))
        text = test_premises.HEAD + header
        kind = form(text)
        _, interfaces = interfaces_for(text, kind)
        _, widths = claim_request(kind, interfaces, list(interfaces))
        rows = test_premises.listing(*ops, encodings=test_premises.ENCODINGS) if isinstance(ops[0], tuple) else ops
        asked = dict(symbol="f", model="f", shape=declared_shape(interfaces["f"]), cases=[], interrupted=False,
                     code=[0x80001000, [row.word for row in rows]], widths=widths["f"])
        if not (self.dir / "accepting.olean").is_file():
            text = ACCEPT.read_text()
            (self.dir / "accepting.lean").write_text(text[:text.rindex("unsafe def main := ")])
            run = self.lean(f"--root={self.dir}", "-o", str(self.dir / "accepting.olean"), str(self.dir / "accepting.lean"))
            self.assertEqual(run.returncode, 0, run.stdout)
            (self.dir / "compare.lean").write_text(COMPARE)
        run = self.lean("--run", str(self.dir / "compare.lean"),
                        json.dumps([asked, *(change(asked) for change in changes)]), str(self.dir))
        self.assertEqual(run.returncode, 0, run.stdout)
        return run.stdout.splitlines()

    def test_forms(self):
        def other(**new):
            return lambda asked: {**asked, "widths": [new.get(k, v) for k, v in zip(
                ("form", "sizes", "bits", "keys"), asked["widths"], strict=True)]}
        for claim, names in FORMS.items():
            for name in names:
                with self.subTest(name):
                    kind = "map" if claim != "Updates" and claim != "Writes" else "record"
                    right, *wrong = self.compare(name, other(form=kind), other(form="new"), other(sizes=[8, 8, 8]),
                                                 other(keys=[64, 64, 64]))
                    self.assertRegex(right, f"^compared: {claim}, keeps x")
                    self.assertEqual(right.endswith("may have any address"), name == "table at any address")
                    self.assertEqual(len(wrong), 4)
                    for answer in wrong:
                        self.assertRegex(answer, "^refused: f: the request does not fit the shape")

    def test_position_in_the_array(self):
        """Without the bound a model may name a position 2^62 too high: the address is the same."""
        made = test_premises.generate
        end = r" ∧\s+f [^\n]* ≤ xs\.length\n", "\n"
        null = r" ∧\s+\(∀ i, f [^\n]* = some i → i < xs\.length\)\n", "\n"
        cases = [(name, *(null if name.endswith("null") else end)) for form in ("Search", "SearchTwo") for name in FORMS[form]]
        for name, bound, weaker in (*cases, ("search for place or null", r"= some i → i < xs\.length\)", "= some i → i ≤ xs.length)")):
            def changed(header, ops):
                modules = made(header, ops)
                text, count = re.subn(bound, weaker, without_theorems(modules["Image"]))
                self.assertEqual(count, 1)
                return {**modules, "Image": text}
            with self.subTest(name, weaker=weaker), mock.patch.object(test_premises, "generate", changed):
                answer, = self.compare(name)
                self.assertRegex(answer, "^refused: .* does not give the claim of the library")

    def test_aligned_tables(self):
        """The code may leave out the alignment of an access only where the table may start at any byte."""
        made = test_premises.generate

        def aligned(header, ops):
            modules = made(header, ops)
            changed, count = re.subn(r"(InputAt \S+ .*? 8 4) 1 ", r"\1 8 ", without_theorems(modules["Image"]))
            self.assertGreater(count, 0)
            return {**modules, "Image": changed}
        with mock.patch.object(test_premises, "generate", aligned):
            answer, = self.compare("table at any address")
        self.assertRegex(answer, "^refused: f: the generated code states another alignment")


if __name__ == "__main__":
    unittest.main()
