# SPDX-License-Identifier: Apache-2.0
"""The generated claim of a scalar function against the definition of the library."""
import json
import re
from types import SimpleNamespace
import unittest
from unittest import mock

from . import (call_graph, certification, known_call, linked, matrix, test_accept, test_elfwords, test_premises, typed_spec,
               witnesses)
from .matrix import ACCEPT, claim_request, decision, declared_shape, form, interfaces_for
from .test_accept import BUILT, HEAD, ONE, READY, cert, rendered

CLAIM = BUILT / "CertiFFI/Card/Entry/CallSafety/StepLimit.olean"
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
                     "build CertiFFI.Card.Entry.CallSafety.StepLimit first")
class ClaimTests(unittest.TestCase):
    """The claim is the generator's text. Its proof is an axiom, so a right claim is refused for that alone."""
    NS, _base = "Stand", test_accept.AcceptTests
    lean, compile = _base.lean, _base.compile
    setUp = test_elfwords.CodeTests.setUp
    listing = staticmethod(lambda text: text)  # A change of the generated listing.

    def image(self, words, change=lambda text: text, claimed=64):
        fn = linked._function("bump", AT, words, ())
        abi = typed_spec.Interface(0, 0, result_bits=claimed)
        low = "scalarValue x" if claimed == 64 else f"BitVec.extractLsb' 0 {claimed} (scalarValue x)"
        self.compile("Gen.Paths", "import CertiFFI.Card.Entry.CallSafety.LayoutPlan\n"
                     "import CertiFFI.Card.Entry.CallSafety.Return\nimport CertiFFI.Card.Entry.CallSafety.Certify\n"
                     "\nnoncomputable section\n" + self.listing(linked.emit_image({"bump": fn}, self.NS, "Demo")) + "\nend\n")
        spec = change(typed_spec.emit_common() + "\n" + typed_spec.emit(fn.rows, abi))
        self.compile("Gen.Image", f"import {self.NS}.Gen.Paths\nnoncomputable section\n"
                     f"namespace {self.NS}.Demo.bump\n{OPENS}{spec}\n"
                     "def scalarValue (x : BitVec 64) : BitVec 64 := x + 1#64\n"
                     f"axiom prove (img : Image) (shape : Certify.Shape) (f : BitVec 64 → BitVec {claimed})\n"
                     f"    (fit : shape = abi) (value : ∀ x, {low} = f x) : Spec img shape f\n"
                     f"end {self.NS}.Demo.bump\nend\n")

    def answer(self, words, change=lambda text: text, bits=(64,), result=64, claimed=64, asked=None):
        """`claimed` is the width in the certify line and in the claim, `result` the width that is asked for."""
        author = HEAD + ONE + cert("plusOne")
        if claimed < 64:
            author = (f"abbrev U{claimed} := BitVec {claimed}\n" + HEAD + f"def plusOne (x : U) : U{claimed} := (x + 1).setWidth {claimed}\n"
                      + cert("plusOne").replace("returns x0", f"returns U{claimed} @ x0"))
        self.image(words, change, claimed)
        self.compile("Author", rendered(author, self.NS))
        self.compile("Gen.Cases", f"import {self.NS}.Gen.Image\n")
        self.compile("Gen.Witnesses", f"import {self.NS}.Author\n")
        request = dict(symbol="bump", model="plusOne", shape=["BoundShape.mk", False, 0, ["none"], 0, 0], cases=[],
                       code=[AT, asked or words], scalar=dict(bits=bits, result=result, reaches=[]))
        self.asked = [request]
        return decision(self.lean("--run", str(ACCEPT), "accept", self.NS, "Demo", json.dumps([request])).stdout)

    def limits(self):
        """What acceptance finds for the functions of the last request: the form, then the limit. What it says about
        interrupted calls is in `self.interrupted`: with the proof that the code is loaded, then with a proof of something else."""
        accepting(self)
        (self.dir / "scalars.lean").write_text(SCALARS)
        run = self.lean("--run", str(self.dir / "scalars.lean"), json.dumps(self.asked), str(self.dir), self.NS)
        self.assertEqual(run.returncode, 0, run.stdout)
        lines = run.stdout.splitlines()
        self.interrupted = [line for line in lines if line.startswith("interrupted: ")]
        return [line for line in lines if line not in self.interrupted]

    def refused(self, reason, *args, **kw):
        with self.assertRaisesRegex(ValueError, reason):
            self.answer(*args, **kw)

    def test_right_claims(self):
        for words in (EXACT, SCALAR):
            with self.subTest(len(words)):
                self.refused("depend on axiom .*prove", words)
                form = "Exact" if words == EXACT else "Scalar"
                said, limit = self.limits()
                self.assertRegex(said, f"^bump: {form}\\b")
                self.assertEqual(limit, f"limit: {len(words)} + 0 n, lower refused ")
                self.assertEqual(self.interrupted, INTERRUPTED)

    def test_an_instruction_outside_the_table(self):
        """`retryOk` has no entry for `sb`. The claim is still compared and has its limit, but there is no second theorem.
        The generator refuses `sb`, so it takes the place of `nop` in the listing. The proof is an axiom here."""
        nop, sb = 0xD503201F, 0xD50330FF
        words = (EXACT[0], nop, RET)

        def listing(text):
            for old, new in (("| 1 => .nop\n", "| 1 => .sb\n"), (f"{nop:#x}", f"{sb:#x}")):
                self.assertEqual(text.count(old), 1, old)
                text = text.replace(old, new)
            return text
        for change, found in ((ClaimTests.listing, INTERRUPTED), (listing, ["interrupted: the kernel does not accept it"] * 2)):
            with self.subTest(found[0]):
                self.listing = change
                self.refused("depend on axiom .*prove", words,
                             asked=words if change is ClaimTests.listing else (EXACT[0], sb, RET))
                self.assertEqual(self.limits()[1], "limit: 3 + 0 n, lower refused ")
                self.assertEqual(self.interrupted, found)

    def test_limit_of_branches(self):
        """The step count depends on the argument. The limit is the longest way, and it holds for each."""
        def branches(text):
            old = f"abbrev steps : Nat := {len(SCALAR)}"
            self.assertEqual(text.count(old), 1)
            return text.replace(old, "abbrev steps (s : State) : Nat := if s.regs.gpr[0] = 0 then 2 else 1 + (if s.regs.gpr[0] = 1 then 4 else 1)"
                                ).replace(" steps s dst", " (steps s) s dst")
        self.refused("depend on axiom .*prove", SCALAR, branches)
        self.assertEqual(self.limits()[1], "limit: 5 + 0 n, lower refused ")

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

    def caller(self, change=lambda text: text, reaches=("bump",), frame=16, steps="4 + (2)", examples=False, satisfiable=None):
        """`top` saves x30, calls `bump` and goes on. Only the proofs are missing, and the examples unless asked for.
        `satisfiable` is another statement for the theorem of this name, as an axiom. If it is empty, there is none."""
        top = AT + 4 * len(EXACT)
        bodies = {"bump": (AT, EXACT), "top": (top, CALLER)}
        calls = {"bump": (), "top": (call_graph.Call("top", 1, "bl", AT, "bump"),)}
        fns = {n: linked._function(n, pc, words, calls[n]) for n, (pc, words) in bodies.items()}
        self.compile("Gen.Paths", "import CertiFFI.Card.Entry.CallSafety.LayoutPlan\n"
                     "import CertiFFI.Card.Entry.CallSafety.Return\nimport CertiFFI.Card.Entry.CallSafety.Certify\n"
                     "import CertiFFI.Card.Entry.CallSafety.VersionSnapshots\nimport CertiFFI.Card.Entry.CallSafety.KnownCall\n"
                     "\nnoncomputable section\n" + linked.emit_image(fns, self.NS, "Demo") + "\nend\n")
        names = SimpleNamespace(root=self.NS, layout="Demo", reaches=("bump",))
        texts = {"bump": typed_spec.emit(fns["bump"].rows, typed_spec.Interface(0, 0)),
                 "top": change(known_call.linked_definition(names) + "\n" + typed_spec.emit(
                     fns["top"].rows, typed_spec.Interface(0, 0, frame=16), steps=steps, keep=1)) + (known_call._plan(names) if examples else "")}
        self.compile("Gen.Image", f"import {self.NS}.Gen.Paths\nnoncomputable section\n" + "".join(
            f"namespace {self.NS}.Demo.{n}\n{OPENS}{typed_spec.emit_common()}\n{text}\n"
            "axiom prove (img : Image) (shape : Certify.Shape) (f : BitVec 64 → BitVec 64) : Spec img shape f\n"
            f"end {self.NS}.Demo.{n}\n" for n, text in texts.items()) + "end\n")
        self.compile("Author", f"import {self.NS}.Gen.Image\ndef plusOne (x : BitVec 64) : BitVec 64 := x + 1\n" + "".join(
            f"theorem Demo.{n}.certified : {self.NS}.Demo.{n}.Spec {self.NS}.image ⟨0, none, 0, {size}⟩ plusOne :=\n"
            f"  {self.NS}.Demo.{n}.prove _ _ _\n" for n, size in (("bump", 0), ("top", frame))))
        made = {"Cases": f"import {self.NS}.Gen.Image\n", "Witnesses": f"import {self.NS}.Author\n"}
        if examples:
            abis = {"bump": typed_spec.Interface(0, 0), "top": typed_spec.Interface(0, 0, frame=16)}
            body = witnesses.emit_witnesses(fns, abis, self.NS, "Demo")
            if not isinstance(steps, str):  # `steps` of `top` is a function of the state, as for a callee with a branch.
                at = body.index("theorem satisfiable : ")
                body = body[:at] + body[at:].replace(" steps start dst", " (steps start) start dst")
            if satisfiable is not None:
                body, count = re.subn(r"(?s)theorem satisfiable : .*?\n\n", f"axiom satisfiable : {satisfiable}\n\n" if satisfiable else "", body)
                self.assertEqual(count, 1)
            made = certification._witness_modules(self.NS, self.NS + ".Author", body, platform="PlatformStack")
        for module, text in made.items():
            self.compile(f"Gen.{module}", text)
        requests = [dict(symbol=n, model="plusOne", shape=["BoundShape.mk", False, 0, ["none"], 0, size],
                         cases=["scalarCase"] if examples else [], code=[pc, words], scalar=dict(bits=(64,), result=64, reaches=below))
                    for (n, (pc, words)), size, below in zip(bodies.items(), (0, frame), ((), reaches), strict=True)]
        self.asked = requests
        return decision(self.lean("--run", str(ACCEPT), "accept", self.NS, "Demo", json.dumps(requests)).stdout)

    def test_right_caller(self):
        with self.assertRaisesRegex(ValueError, "depend on axiom .*prove"):
            self.caller(examples=True)
        # The limit of the caller counts the two instructions of `bump`, too.
        said = self.limits()
        self.assertRegex(said[2], r"^top: Calls\b")
        self.assertEqual([said[1], said[3]], ["limit: 2 + 0 n, lower refused ", "limit: 6 + 0 n, lower refused "])
        self.assertEqual(self.interrupted, INTERRUPTED * 2)
        with self.assertRaisesRegex(ValueError, "top: no example shows that a caller can provide the 16 bytes"):
            self.caller()

    def test_caller_that_can_be_called(self):
        """accept.lean states what `satisfiable` must prove. A theorem of that name that proves less is refused."""
        for name, statement, reason in (
                ("missing", "", "Stand.Concrete.top.scalarCase.satisfiable is missing"),
                ("only True", "True", "does not show that one call of top can meet all conditions"),
                ("less stack", "CertiFFI.Card.Entry.CallSafety.Claim.Calls.Satisfiable "
                               f"⟨BitVec.ofNat 64 {AT + 4 * len(EXACT)}, {self.NS}.Demo.top.listing, "
                               f"{self.NS}.Demo.top.width⟩ [⟨BitVec.ofNat 64 {AT}, {self.NS}.Demo.bump.listing, "
                               f"{self.NS}.Demo.bump.width⟩] 0", "does not show that one call of top can meet"),
                ("callee not loaded", "CertiFFI.Card.Entry.CallSafety.Claim.Calls.Satisfiable "
                                      f"⟨BitVec.ofNat 64 {AT + 4 * len(EXACT)}, {self.NS}.Demo.top.listing, "
                                      f"{self.NS}.Demo.top.width⟩ [] 16", "does not show that one call of top can meet")):
            with self.subTest(name), self.assertRaisesRegex(ValueError, reason):
                self.caller(examples=True, satisfiable=statement)

    def test_caller_whose_length_depends_on_the_arguments(self):
        """This is how the claim looks if the callee has a branch."""
        cost = typed_spec.BranchCost("def count (x : BitVec 64) : Nat := 4 + (if x = 0 then 2 else 2)", "count s.regs.gpr[0]")
        with self.assertRaisesRegex(ValueError, "depend on axiom .*prove"):
            self.caller(steps=cost, examples=True)

        def change(text):
            old = "Recorded plan E (stackScope s) (steps s) s dst"
            self.assertEqual(text.count(old), 1)
            return text.replace(old, "Recorded plan E (stackScope s) (steps s - 1) s dst")
        with self.assertRaisesRegex(ValueError, "of top is not the scalar claim"):
            self.caller(change, steps=cost)

    def test_other_callers(self):
        callee = f"_root_.{self.NS}.Demo.bump.Loaded img plan E"
        for name, old, new in (
                ("the callee's code is not asked for", callee, "True"),
                ("the caller's own code twice", callee, "Loaded img plan E"),
                ("no code of the caller", "    Loaded img plan E ∧", "    True ∧"),
                ("premise about the callee", callee, callee + " ∧ E.ret = 0"),
                ("writes below the stated stack are not mentioned", "(initial s).V V (bottom s) abi.frame", "(initial s).V V (bottom s) 32"),
                ("no word about the memory", "Versions.Effect (initial s).V V (bottom s) abi.frame", "True"),
                ("accesses anywhere", "IsaWitness.Release.Export.KitMem.InFootX (bottom s) abi.frame", "fun _ => True"),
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
        request = dict(symbol="bump", model="zero", shape=shape, cases=[], code=[AT, words], widths=["array", [size], 64, []])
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
    "NumberLoop": ("values", "by hand"),
    "Tables": ("table", "table at any address"),
    "InPlace": ("fixed",),
    "Overlap": ("overlap",),
    "Records": ("record",),
    "ReadsBlocks": ("struct",),
    "Writes": ("fill", "fill to end", "copy", "mixed widths"),
    "Updates": ("update", "combine", "combine in place"),
    "ArrayCalls": ("branching caller",),
}
# The limit on instructions, a + b * n. The kernel refuses it with one less, and with one less for each element.
LIMITS = {
    "array": (4, 5), "array to end": (5, 4), "array and scalar": (3, 5), "search with key": (6, 6), "search": (4, 6),
    "search to end": (3, 6), "search to end or null": (4, 6), "search for place": (3, 6), "search for place or null": (3, 6),
    "search in two": (3, 8), "search in two of one length": (3, 8), "search in second or null": (3, 8),
    "values over array": (0, 0), "values": (0, 0), "by hand": (0, 0), "table": (3, 0), "table at any address": (2, 0), "fixed": (5, 0),
    "overlap": (2, 6), "record": (4, 9), "struct": (3, 0), "fill": (3, 4), "fill to end": (3, 3), "copy": (3, 4),
    "mixed widths": (2, 4), "update": (2, 5), "combine": (3, 7), "combine in place": (3, 7),
}
INTERRUPTED = ["interrupted: proved, InterruptibleFrom", "interrupted: the access plan is not shown to be the one of the code"]
LIMIT = """import accepting
open Lean PageOne in
unsafe def limit (env : Kernel.Environment) (c : Compared) : IO Unit := do
  match ← (always env `Always c).toBaseIO with
  | .error e => IO.println s!"limit: no theorem, {e}"
  | .ok (.error why, _) => IO.println s!"limit: none, {why}"
  | .ok (.ok l, _) =>
    let lower (a b : Nat) : IO String := do
      let m ← Limits.compute env (Limits.make c.claim c.proof (some (a, b)))
      return if (env.addDeclCore 0 0 (.thmDecl { name := `Lower, levelParams := [], type := m.type, value := m.proof }) none).toBool
        then "accepted" else "refused"
    let less ← lower (l.a - 1) l.b
    let flatter ← if l.b == 0 then pure "" else lower l.a (l.b - 1)
    IO.println s!"limit: {l.a} + {l.b} n, lower {less} {flatter}"

open Lean PageOne in
/-- The theorem on interrupted calls. `loaded` is the generated proof that the code is loaded. A proof of something else
must not do, and neither must the claim of another function. -/
unsafe def interruption (env : Kernel.Environment) (c : Compared) (loaded : Option (Name × (Expr → Expr))) : IO Unit := do
  let ask (c : Compared) (loaded) : IO String := do
    let found := match ← always env `Always c with | (.ok _, _) => true | _ => false
    match ← interruptible env `Interrupted c found loaded with
    | .ok env =>
      -- The statement of the theorem that acceptance added, not only that there is one.
      let names (n : Name) := (env.find? `Interrupted).any fun d => (d.type.find? (·.isConstOf n)).isSome
      return if names `CertiFFI.Card.Entry.CallSafety.Claim.InterruptibleFrom then "proved, InterruptibleFrom"
        else "proved, but the statement does not name InterruptibleFrom"
    | .error why => return why
  IO.println s!"interrupted: {← ask c loaded}"
  if let some (_, statement) := loaded then
    IO.println s!"interrupted: {← ask c (some (``trivial, statement))}"
"""
SCALARS = LIMIT + """
open Lean PageOne in
unsafe def main (args : List String) : IO Unit := do
  let [asked, root, ns] := args | return
  initSearchPath (← findSysroot)
  searchPathRef.modify (System.FilePath.mk root :: ·)
  let env := (← importModules #[{ module := ns.toName ++ `Gen.Witnesses }, { module := `CertiFFI.Card.Entry.CallSafety.StepLimit },
    { module := `CertiFFI.Card.Entry.CallSafety.InterruptedClaim },
    { module := `CertiFFI.Card.Entry.InterruptedTwin }] {} 0).toKernelEnv
  let all ← IO.ofExcept (requests asked)
  for r in all do
    let some (bits, result, reaches) := r.scalar | IO.println "not scalar"
    let c ← scalarClaim env ns.toName `Demo all r bits result reaches
    IO.println s!"{r.symbol}: {c.text}"
    limit env c
    let fn := ns.toName ++ `Demo ++ r.symbol
    let plan := if (env.find? (fn ++ `jointPlan)).isSome then fn ++ `linked else fn ++ `loaded
    interruption env c ((env.find? plan).map fun u => (plan, planStatement ns.toName `Demo all u.type))
"""
COMPARE = LIMIT + """
open Lean PageOne in
unsafe def main (args : List String) : IO Unit := do
  let [asked, root] := args | return
  initSearchPath (← findSysroot)
  searchPathRef.modify (System.FilePath.mk root :: ·)
  let env := (← importModules #[{ module := `Check.Gen.Image }, { module := `CertiFFI.Card.Entry.CallSafety.Claim },
    { module := `CertiFFI.Card.Entry.CallSafety.StepLimit },
    { module := `CertiFFI.Card.Entry.CallSafety.InterruptedClaim },
    { module := `CertiFFI.Card.Entry.InterruptedTwin },
    { module := `CertiFFI.Card.Entry.CallSafety.StructClaim }, { module := `CertiFFI.Card.Entry.CallSafety.StructCertify }]
    {} 0).toKernelEnv
  for j in ← IO.ofExcept (Json.parse asked >>= (·.getArr?)) do
    let [r] ← IO.ofExcept (requests (Json.arr #[j]).compress) | return
    let some w := r.widths | return
    match ← (impliedClaim env `Check `Demo [r] r w).toBaseIO with
    | .ok c =>
      IO.println s!"compared: {c.text}"
      -- The claim needs no certificate here: the limit follows from any proof of it.
      let given := `Given
      let some spec := env.find? `Check.Demo.f.Spec | IO.println "no Spec"
      let domain := spec.type.bindingBody!.bindingBody!.bindingDomain!
      let assume (env : Kernel.Environment) (name : Name) (type : Expr) :=
        env.addDeclCore 0 0 (.axiomDecl { name, levelParams := [], type, isUnsafe := false }) none
      let .ok env := (assume env `f domain).bind (assume · given c.claim) | IO.println "no axiom"
      limit env { c with proof := mkConst given }
      interruption env { c with proof := mkConst given } none
    | .error e => IO.println s!"{if toString e == noClaim r then "not compared" else "refused"}: {e}"
"""


def accepting(test):
    """accept.lean without its `main`, as a module for the programs above."""
    if not (test.dir / "accepting.olean").is_file():
        text = ACCEPT.read_text()
        (test.dir / "accepting.lean").write_text(text[:text.rindex("unsafe def main := ")])
        run = test.lean(f"--root={test.dir}", "-o", str(test.dir / "accepting.olean"), str(test.dir / "accepting.lean"))
        test.assertEqual(run.returncode, 0, run.stdout)


def without_theorems(text):
    """The comparison reads definitions only. A theorem goes with its comment."""
    text = re.sub(r"(?ms)^/--(?:(?!-/).)*-/\s*\n(?=(@\[[^\]]*\] *)?(private |protected )*theorem\b)", "", text)
    return "".join(part for part in re.split(r"(?m)^(?=\S)", text)
                   if not re.match(r"(@\[[^\]]*\] *)?(private |protected )*theorem\b", part))


class FormTests(unittest.TestCase):
    def test_a_theorem_goes_with_its_comment(self):
        kept = "/-- One. -/\ndef a := 1\n"
        self.assertEqual(without_theorems(kept + "/-- Two\nlines. -/\ntheorem b : a = 1 :=\n  rfl\n" + kept), kept + kept)

    def test_every_form_has_an_example(self):
        """A form that is new in the generator needs a line in FORMS."""
        named = {name for names in FORMS.values() for name in names}
        self.assertEqual(named, {name for name, (kind, _, _) in test_premises.SHAPES.items() if kind != "scalar"})


@unittest.skipUnless(READY and CLAIM.is_file() and test_elfwords.PACKAGES,
                     "build CertiFFI.Card.Entry.CallSafety.StepLimit first")
class ComparedTests(unittest.TestCase):
    """Every form is compared with its definition. None may end as "not compared" unnoticed."""
    NS, _base = "Check", test_accept.AcceptTests
    lean, compile = _base.lean, _base.compile
    setUp = test_elfwords.CodeTests.setUp

    def compare(self, name, *changes):
        """The answers for one function: for the runner's request, then for each changed request."""
        kind, header, ops = test_premises.SHAPES[name]
        by_hand = kind == "hand"
        modules = test_premises.modules(name)
        for module in ("Paths", "Image"):
            self.compile(f"Gen.{module}", without_theorems(modules[module]))
        text = test_premises.HEAD + header
        kind = form(text)
        _, interfaces = interfaces_for(text, kind)
        _, widths = claim_request("hand" if by_hand else kind, interfaces, list(interfaces), by_hand)
        rows = test_premises.listing(*ops, encodings=test_premises.ENCODINGS) if isinstance(ops[0], tuple) else ops
        asked = dict(symbol="f", model="f", shape=declared_shape(interfaces["f"]), cases=[],
                     code=[0x80001000, [row.word for row in rows]], widths=widths["f"])
        accepting(self)
        (self.dir / "compare.lean").write_text(COMPARE)
        run = self.lean("--run", str(self.dir / "compare.lean"),
                        json.dumps([asked, *(change(asked) for change in changes)]), str(self.dir))
        self.assertEqual(run.returncode, 0, run.stdout)
        lines = run.stdout.splitlines()
        self.limits = [line for line in lines if line.startswith("limit: ")]
        self.interrupted = [line for line in lines if line.startswith("interrupted: ")]
        return [line for line in lines if line not in self.limits + self.interrupted]

    def test_forms(self):
        def other(**new):
            return lambda asked: {**asked, "widths": [new.get(k, v) for k, v in zip(
                ("form", "sizes", "bits", "keys"), asked["widths"], strict=True)]}
        for claim, names in FORMS.items():
            for name in names:
                if name == "branching caller":
                    # It needs two functions, the functions it reaches and an example state, which this harness
                    # does not give. The end-to-end run of example/w2-O2.elf compares it.
                    continue
                with self.subTest(name):
                    kind = "map" if claim != "Updates" and claim != "Writes" else "record"
                    right, *wrong = self.compare(name, other(form=kind), other(form="new"), other(sizes=[8, 8, 8]),
                                                 other(keys=[64, 64, 64]))
                    self.assertRegex(right, f"^compared: {claim}, keeps x")
                    self.assertEqual(right.endswith("may have any address"), name == "table at any address")
                    a, b = LIMITS[name]
                    lower = "refused refused" if b else "refused "
                    self.assertEqual(self.limits, [f"limit: {a} + {b} n, lower {lower}" if a else "limit: none, decreases"])
                    # The theorem itself is accepted. This harness has no generated proofs, so the next step stops.
                    self.assertEqual(self.interrupted, ["interrupted: no proof that the code is loaded with its access plan"])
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


FRAMED = test_premises.SHAPES["saved pair"]
# Two arrays of X1 as end pointer: 1 if they are equal, else 0.
SAME = ("search", "certify Demo.f (a : roArray U32 @ x0 endAt x1) (b : roArray U32 @ x2 sameLength a) returns U32 @ x0"
        + test_premises.KEEP + "models f\n",
        [test_premises.compare(0, 1), ("condBranch", 9, 0), ("ldrU", 0, 0, 0, 8), ("ldrU", 0, 0, 2, 9),
         ("subsShift", 0, 0, 9, 0, 8, 31), ("condBranch", 7, 1), ("addImm", 1, 0, 0, 4, 0), ("addImm", 1, 2, 2, 4, 0),
         test_premises.compare(0, 1), ("condBranch", -7, 1), ("movz", 0, 0, 1, 0), ("ret", 30), ("movz", 0, 0, 0, 0),
         ("ret", 30)])
EQUAL = ("abbrev U := BitVec 64\nabbrev U32 := BitVec 32\n{}"
         "def equal (xs ys : List U32) : U32 := if xs = ys then 1 else 0\n")


@unittest.skipUnless(READY and CLAIM.is_file() and test_elfwords.PACKAGES,
                     "build CertiFFI.Card.Entry.CallSafety.StepLimit first")
class FalseHeaderTests(unittest.TestCase):
    """Whole certificates, without an axiom. The generator does not write the wrong ones. Acceptance must see them by itself."""
    NS, _base = "Check", test_accept.AcceptTests
    lean, compile = _base.lean, _base.compile
    setUp = test_elfwords.CodeTests.setUp

    def answer(self, function, model, name, change=lambda modules, asked: None):
        kind, header, ops = function
        text = model.format(test_premises.HEAD) + header.replace("models f", "models " + name)
        rows = test_premises.listing(*ops, encodings=test_premises.ENCODINGS) if isinstance(ops[0], tuple) else ops
        fn = linked._function("f", 0x80001000, tuple(row.word for row in rows), ())
        with mock.patch.object(linked, "load_image", return_value={"f": fn}):
            modules = certification.generate(None, text, self.NS, author_module=self.NS + ".Author")
        modules["Author"] = rendered(text, self.NS)
        _, interfaces = interfaces_for(text, form(text))
        scalars, widths = claim_request(form(text), interfaces, ["f"])
        abi = interfaces["f"]
        asked = dict(symbol="f", model=name, shape=declared_shape(abi), code=[0x80001000, [r.word for r in rows]],
                     cases=re.findall(r"^theorem \S+\.f\.(\w+)\.witnessed", modules["Witnesses"], re.M))
        asked |= dict(scalar=dict(bits=abi.input_bits, result=abi.result_bits, reaches=[])) if scalars else dict(widths=widths["f"])
        self.assertTrue(asked["cases"])
        change(modules, asked)
        for module in ("Paths", "Image", "Author", "Cases", "Witnesses"):
            self.compile(module if module == "Author" else "Gen." + module, modules[module])
        return decision(self.lean("--run", str(ACCEPT), "accept", self.NS, "Demo", json.dumps([asked])).stdout)

    def replaced(self, modules, module, old, new):
        self.assertEqual(modules[module].count(old), 1, old)
        modules[module] = modules[module].replace(old, new)

    def says_nothing(self, modules, asked):
        """An example that proves `True` and lends no stack."""
        modules["Cases"] = f"""import {self.NS}.Gen.Image
def {self.NS}.Concrete.f.scalarCase.Result {{model : BitVec 64 → BitVec 64}}
    (_ : {self.NS}.Demo.f.Spec {self.NS}.image {self.NS}.Demo.f.abi model) : Prop := True
"""
        modules["Witnesses"] = f"""import {self.NS}.Gen.Cases
import {self.NS}.Author
theorem {self.NS}.Concrete.f.scalarCase.witnessed :
    {self.NS}.Concrete.f.scalarCase.Result _root_.Demo.f.certified := trivial
"""
        asked["cases"] = ["scalarCase"]

    def empty(self, modules, asked):
        """`frame 2^56`: SP is at most 2^55, so no call is covered. The model says x + 1, and the function returns x."""
        self.says_nothing(modules, asked)
        self.replaced(modules, "Image", "⟨0, none, 0, 16⟩", f"⟨0, none, 0, {2**56}⟩")
        image = modules["Image"]
        start, stop = image.index("def scalarValue"), image.rindex(f"end {self.NS}.Demo.f")
        modules["Image"] = image[:start] + """def scalarValue (x : BitVec 64) : BitVec 64 := x + 1#64

theorem prove (img : Image) (shape : Certify.Shape) (f : BitVec 64 → BitVec 64)
    (fit : shape = abi) (value : ∀ x, scalarValue x = f x) : Spec img shape f :=
  ⟨fit, fun _ _ _ _ _ _ _ _ room => absurd (Nat.le_trans room.1 room.2.1) (by decide +kernel)⟩

""" + image[stop:]
        self.replaced(modules, "Author", "frame 16", f"frame {2**56}")
        asked["shape"][-1] = 2**56

    def test_frame(self):
        same = "abbrev U := BitVec 64\n{}def same (x : U) : U := x\n"
        self.assertEqual(self.answer(FRAMED, same, "same")["claims"], ["f: Frame, keeps x0 to x30"])
        with self.assertRaisesRegex(ValueError, r"f: no example shows that a caller can provide the 16 bytes of stack that `frame 16` asks for\."):
            self.answer(FRAMED, same, "same", self.says_nothing)
        with self.assertRaisesRegex(ValueError, f"no example shows that a caller can provide the {2**56} bytes"):
            self.answer(FRAMED, "abbrev U := BitVec 64\n{}def more (x : U) : U := x + 1\n", "more", self.empty)

    def test_end_of_the_second_array(self):
        """The shape names x3 as end of `b`. The claim is still that `b` has as many elements as `a`. The certify line
        refuses this, so the theorem stands here without it."""
        def end(modules, asked):
            self.replaced(modules, "Image", ".sameLength 0", ".endAt 3")
            asked["shape"][1][3][2] = ["ExitBound.endAt", 3]
            fn = f"{self.NS}.Demo.f"
            text, count = re.subn(r"(?s)certify Demo\.f .*? models equal\s+by\n", f"theorem Demo.f.certified : {fn}.Spec {self.NS}.image "
                                  f"{fn}.abi equal := by\n      refine {fn}.prove _ _ _ rfl ?_\n      intro a b same\n", modules["Author"])
            self.assertEqual(count, 1)
            modules["Author"] = text
        with self.assertRaisesRegex(ValueError, "f: the second array has an end or a length of its own"):
            self.answer(SAME, EQUAL, "equal", end)

    def test_bound_of_the_second_array(self):
        """The same in the comparison alone, with honest bounds as control."""
        made = test_premises.generate
        def bound(*new):
            def change(asked):
                asked = json.loads(json.dumps(asked))
                asked["shape"][1][3][2] = list(new)
                return asked
            return change
        for name, function, old, new in (("same end", SAME, ".sameLength 0", ("endAt", 1)), ("other end", SAME, ".sameLength 0", ("endAt", 3)),
                                         ("other length", test_premises.SHAPES["search in two of one length"], ".sameLength 0", ("length", 3))):
            def changed(header, ops):
                modules = made(header, ops)
                self.assertEqual(modules["Image"].count(old), 1)
                return {**modules, "Image": modules["Image"].replace(old, f".{new[0]} {new[1]}")}
            with self.subTest(name), mock.patch.dict(test_premises.SHAPES, {name: function}), mock.patch.object(
                    test_premises, "generate", changed):
                _, wrong = ComparedTests.compare(self, name, bound("ExitBound." + new[0], new[1]))
                self.assertRegex(wrong, "^refused: f: the second array has an end or a length of its own")
        with mock.patch.dict(test_premises.SHAPES, {"right": SAME}):
            right, = ComparedTests.compare(self, "right")
            self.assertRegex(right, "^compared: TwoArrays, keeps x")


if __name__ == "__main__":
    unittest.main()
