import ast
import json
import re
import unittest
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from . import certification, matrix, user_text

ONE = """-- A comment.
layout Demo from image using AAPCS64
def f (x : BitVec 64) : BitVec 64 := x + 4
certify Demo.a (x : U @ x0) returns x0 frame 0 keeps abi
  models f"""
TWO = ONE + """
-- Between both.
def g (x : BitVec 64) : BitVec 64 := x + 9
certify Demo.b (x : U @ x0) returns x0 frame 0 keeps abi
  models g
-- The end.
"""


def proofs(copy, count):
    """Stands for Lean's parser. In these texts each proof is one line or ends the file."""
    found = [m.span(1) for m in re.finditer(rb"models \w+(?:\n--[^\n]*)*\s+(by\b[^\n]*(?:\n(?:    +)[^\n]*)*)", copy)]
    assert len(found) == count, found
    return found


def bare_words(tree):
    """The constants that are one word with a capital letter, such as "Table": the generators keep names of modules so.

    Not the rest of an f-string after a {..}: in f"import A.{child}Joint" the name is longer than the word "Joint".
    """
    rests = {id(after) for node in ast.walk(tree) if isinstance(node, ast.JoinedStr)
             for before, after in zip(node.values, node.values[1:]) if isinstance(before, ast.FormattedValue)}
    return [node.value for node in ast.walk(tree) if isinstance(node, ast.Constant) and isinstance(node.value, str)
            and id(node) not in rests and re.fullmatch(r"[A-Z]\w+", node.value)]


class ImportTests(unittest.TestCase):
    def test_bare_words(self):
        for text, words in (('x = "Joint"', ["Joint"]), ('x = ("Table", "Joint")', ["Table", "Joint"]),
                            ('x = f"import A.{child}Joint"', []), ('x = f"Joint{n}"', ["Joint"]),
                            ('x = f"import A.{\'Joint\'}"', ["Joint"]), ('x = f"A.{child}Joint" + "Joint"', ["Joint"])):
            with self.subTest(text):
                self.assertEqual(sorted(bare_words(ast.parse(text))), sorted(words))

    def test_list_has_what_the_generator_writes(self):
        """A new import in the generator needs a line in accept.lean, and a look at the notations it brings."""
        here = Path(__file__).parent
        library = here.parents[2] / "CertiFFI/Card/Entry/CallSafety"
        accept = (here / "accept.lean").read_text()
        body = re.search(r"def libraryImports : List Name :=\n(.*?)\n\n", accept, re.S)[1]
        entry, walk, rest = body.split("].map")
        allowed = {f"CertiFFI.Card.Entry.CallSafety.{n}" for n in re.findall(r'"(\w+)"', entry)}
        allowed |= {f"CertiFFI.Card.Walk.{n}" for n in re.findall(r'"(\w+)"', walk)}
        allowed |= set(re.findall(r"`(CertiFFI[\w.]+KitStpW)", rest))
        # Functions that write a struct have a list of their own. No other generator may write its modules.
        apart = (here / "accept_write.lean").read_text()
        self.assertEqual(body, re.search(r"def libraryImports : List Name :=\n(.*?)\n\n", apart, re.S)[1])
        body = re.search(r"def writeImports : List Name :=\n(.*?)\n\n", apart, re.S)[1]
        own = set(re.findall(r"`(CertiFFI(?:\.\w+)+)[,\]]", body)) | {f"CertiFFI.Card.Entry.CallSafety.{n}" for n in re.findall(r'"(\w+)"', body)}
        self.assertEqual(len(own), 5)
        for name in allowed | own:
            self.assertTrue((here.parents[2] / (name.replace(".", "/") + ".lean")).is_file(), name)
        written, writes = set(), set()
        for file in sorted(here.glob("*.py")):
            if file.name.startswith("test_"):
                continue
            tree = ast.parse(file.read_text())
            found = [f"CertiFFI.Card.Entry.CallSafety.{word}" for word in bare_words(tree)]
            for node in ast.walk(tree):
                if isinstance(node, ast.Constant) and isinstance(node.value, str):
                    names = re.findall(r"^(?:import )?(CertiFFI(?:\.\w+)+)$", node.value, re.M)
                    found += names + re.findall(r"import (CertiFFI(?:\.\w+)+)", node.value)
            found = {n for n in found if (here.parents[2] / (n.replace(".", "/") + ".lean")).is_file()}
            (writes if file.name.startswith("write_") else written).update(found)
        # Modules that no generated Paths or Image imports: those of the examples and of interrupted runs, which come
        # after the author's file, those of the checker, and those of the generators for the signer and for examples
        # that stand alone.
        entry = ("PlatformEntry PlatformOutput PlatformStack PlatformStruct PlatformTable RetryCalls RetryPlan Claim ArrayCalls "
                 "Counted LayoutMachine LocalValues LoopCounted LoopProgress LoopReady LoopVisit Outcome Prepare Recover "
                 "Saved StepLimit Versions Visit InterruptedClaim")
        other = {f"CertiFFI.Card.Entry.CallSafety.{n}" for n in entry.split()} | {
            "CertiFFI.Card.Entry.InterruptedTwin", "CertiFFI.Card.Entry.RecordedLift", "CertiFFI.Card.Walk.Continuation",
            "CertiFFI.Card.Walk.Listing",
            "CertiFFI.Card.Walk.BranchFlags",  # only tools/open_door asks compose.py for it (keep_flags); no certificate does
            # Likewise only for proofs by hand: CLZ (compose._step), pairs that move an ordinary pointer (open_frame), and
            # loads with an index register and stores at any address. In a certificate only `ldr` with a fixed offset can
            # be byte aligned (table_lookup.plan).
            "CertiFFI.Card.Walk.OpStepClz", "CertiFFI.Card.Walk.OpStepPairMoved", "CertiFFI.Card.Walk.OpStepXzr",
            "CertiFFI.Card.Walk.IndexedAnyAddress", "CertiFFI.Card.Walk.StoreAnyAddress"}
        self.assertGreater(len(written - other), 40)
        self.assertEqual(written - other - allowed, set())
        self.assertEqual(other & allowed, set())
        self.assertGreater(len(writes), 10)
        self.assertEqual(writes - allowed - own, set())

    def test_list_has_what_the_examples_import(self):
        """accept.lean refuses every other import of `Gen.Cases`, so each form of examples needs its module in the list."""
        here = Path(__file__).parent
        names = re.search(r"def laterImports .*?`Gen\.Cases then \[(.*?)\]", (here / "accept.lean").read_text(), re.S)[1]
        allowed = {f"CertiFFI.Card.Entry.CallSafety.{n}" for n in re.findall(r'"(\w+)"', names)}
        platforms = set(re.findall(r'"(Platform\w+)"', (here / "certification.py").read_text()))
        self.assertGreater(len(platforms), 4)
        case = ("namespace Concrete.f.aCase\n{}def Result := True\n"
                "theorem witnessed : Result _root_.Demo.f.certified :=\n  concrete_run _root_.Demo.f.certified\nend Concrete.f.aCase\n")
        written = set()
        for platform in platforms:
            for claim in ("", *(f"theorem satisfiable : Claim.{c}.Satisfiable := x\n" for c in ("ArrayCalls", "Calls", "Scalar"))):
                made = certification._witness_modules("Test", "Test.Author", case.format(claim), platform=platform)
                written |= set(re.findall(r"^(?:public )?import (CertiFFI\S+)", made["Cases"], re.M))
        self.assertIn("CertiFFI.Card.Entry.CallSafety.ArrayCalls", written)
        self.assertEqual(written, allowed)


class UserTextTests(unittest.TestCase):
    def check(self, text, change=lambda s: s, attempt=1, cases=None, spans=None):
        copy = change(matrix.author(text, "Test", attempt, cases)[0]).encode()
        user = text.encode()
        lf = copy.replace(b"\r\n", b"\n")
        where = proofs(lf, text.count("certify ")) if spans is None and attempt == 1 else spans or []
        user_text.compiled(user, copy, "Test", attempt, where)

    def refused(self, why, *args, **kw):
        with self.assertRaisesRegex(ValueError, why + ".*fault of the tool"):
            self.check(*args, **kw)

    def test_same(self):
        for text in (ONE, ONE + "\n", ONE + "\n-- The end.\n", TWO, TWO.rstrip(), TWO.replace("\n", "\r\n")):
            for cases in (None, {"a": 1}):
                with self.subTest(text=text, cases=cases):
                    self.check(text, cases=cases)
                    copy = matrix.author(text, "Test", 1, cases)[0].encode()
                    self.assertTrue(copy.startswith(text[:20].encode(), user_text.begin(text.encode(), copy, "Test", 1)))

    def test_one_change(self):
        """A number, a name, a comment, a line more and a line less, in the first, the second and the only function."""
        for text, old, new, line in (
                (ONE, "x + 4", "x + 7", 3), (TWO, "x + 4", "x + 7", 3), (TWO, "x + 9", "x + 7", 7),
                (TWO, "def g (x", "def g (y", 7), (TWO, "Between", "between", 6), (TWO, "The end", "An end", 10),
                (ONE, "A comment", "No comment", 1), (TWO, "models g", "models f", 9), (TWO, "Demo.b", "Demo.c", 8),
                (TWO, "-- Between both.\n", "", 6), (TWO, "-- Between both.\n", "-- Between both.\ndef h := 1\n", 7),
                (TWO, "x + 9\n", "x + 9 \n", 7)):
            with self.subTest(old=old, new=new):
                self.assertEqual(text.count(old), 1)
                self.refused(f"line {line} differs", text, lambda s: s.replace(old, new, 1))

    def test_added_at_the_end(self):
        self.refused("line 5 differs|line 6 differs", ONE, lambda s: s + "def h := 1\n")

    def test_head(self):
        self.refused("the first lines, which the tool writes itself", ONE,
                     lambda s: s.replace("open CertiFFI", "open Other CertiFFI", 1))
        self.refused("line 1 differs", ONE, lambda s: s.replace("Certify\n", "Certify\nopen Nat\n", 1))

    def test_proof_places(self):
        copy = matrix.author(TWO, "Test", 1)[0].encode()
        (a, b), (c, d) = proofs(copy, 2)
        for spans in ([], [(a, b)], [(c, d), (a, b)], [(a, d)], [(a, b), (a, b)], [(a - 1, b), (c, d)],
                      [(a, b), (c, d - 1)]):
            with self.subTest(spans=spans):
                self.refused("not your file", TWO, spans=spans)
        # A proof that reaches over the next definition would hide a change there.
        self.refused("not your file", TWO, lambda s: s.replace("x + 9", "x + 7"), spans=[(a, c - 5), (c, d)])

    def test_other_file(self):
        """A fault while the user's file is kept, or a user who changes it during the run."""
        copy = matrix.author(ONE, "Test", 1)[0].encode()
        digest = sha256(ONE.encode()).hexdigest()
        with TemporaryDirectory() as tmp:
            out, user = Path(tmp), Path(tmp) / "user.lean"
            (out / "Author.lean").write_bytes(copy)
            other = ONE.replace("x + 4", "x + 7")
            for mine, run, first, same in ((ONE, ONE, digest, True), (ONE, other, digest, False),
                                           (other, ONE, digest, False), (ONE, ONE, "0" * 64, False),
                                           (ONE, other, sha256(other.encode()).hexdigest(), False)):
                user.write_text(mine)
                (out / "input.lean").write_text(run)
                (out / "before.json").write_text(json.dumps({"author": first}))
                with self.subTest(mine=mine == ONE, run=run == ONE, first=first == digest):
                    if same:
                        self.assertEqual(user_text.files(user, out, "Test", 1, proofs(copy, 1)), digest)
                    else:
                        with self.assertRaisesRegex(ValueError, "your file changed during the run"):
                            user_text.files(user, out, "Test", 1, proofs(copy, 1))

    def test_read_wrong_from_the_start(self):
        """Copy, generator and text search can agree with each other and still not with the user's file."""
        read = ONE.replace("U @ x0", "U @ x1")
        copy = matrix.author(read, "Test", 1)[0].encode()
        with self.assertRaisesRegex(ValueError, "line 4 differs.*fault of the tool"):
            user_text.compiled(ONE.encode(), copy, "Test", 1, proofs(copy, 1))

    def test_message_names_the_fault_only(self):
        why = "ValueError: the file that Lean compiles is not your file"
        report = dict(stage="copy of the author file", status="invalid", reason=why)
        self.assertEqual(matrix.summary(report), f"Check failed at copy of the author file. {why}")

    def test_line_of_a_message(self):
        """Lean names a line of the copy. R1's cases have a comment behind a models clause."""
        plain = TWO.replace("-- Between both.\n", "").replace("-- The end.\n", "")
        for one, two in (("", ""), (" -- first", ""), ("-- first", ""), (" /- first -/", ""), ("", " -- last"),
                         (" -- «é» first", " -- last")):
            text = plain.replace("models f\n", f"models f{one}\n").replace("models g\n", f"models g{two}\n") + "def h := 1\n"
            copy = matrix.author(text.replace("def h := 1\n", ""), "Test", 1)[0] + "def h := 1\n"
            raw, spans = copy.encode(), []
            for name, note in ((b"models f", one.encode()), (b"models g", two.encode())):
                start = raw.index(b"by", raw.index(name) + len(name))
                line = raw.index(b"\n", start)
                spans.append((start, raw.index(note, start) if note and note in raw[start:line] else line))
            with self.subTest(one=one, two=two):
                place = user_text.lines(text.encode(), raw, "Test", 1, spans)
                rows = copy.split("\n")
                for want in ("-- A comment", "def f", "  models f", "def g", "certify Demo.b", "  models g", "def h"):
                    row = next(i for i, x in enumerate(rows, 1) if x.startswith(want))
                    mine = next(i for i, x in enumerate(text.split("\n"), 1) if x.startswith(want))
                    self.assertEqual(place(row, 2), mine, want)
                self.assertIsNone(place(1, 0))
                row = next(i for i, x in enumerate(rows, 1) if x.startswith("  models f"))
                self.assertIsNone(place(row, len("  models f by ")))
        text = ONE + " by\n  rfl\n"
        place = user_text.lines(text.encode(), matrix.author(text, "Test", 2)[0].encode(), "Test", 2, [[1, 2]])
        self.assertEqual([place(4, 0), place(9, 2)], [1, 6])

    def test_file_begins_with_the_line_of_the_tool(self):
        """R1's case. The line belongs to the user if the tool did not add one of its own."""
        text = user_text.BUDGET.decode() + ONE
        head = len(user_text.HEAD.format("Test"))
        for added in (0, 1):
            copy = user_text.HEAD.format("Test") + user_text.BUDGET.decode() * added + text + "\n    by rfl\n"
            with self.subTest(added=added):
                self.assertEqual(user_text.begin(text.encode(), copy.encode(), "Test", 1),
                                 head + len(user_text.BUDGET) * added)
                user_text.compiled(text.encode(), copy.encode(), "Test", 1, proofs(copy.encode(), 1))
                bad = copy.replace("x + 4", "x + 7").encode()
                with self.assertRaisesRegex(ValueError, "line 4 differs"):
                    user_text.compiled(text.encode(), bad, "Test", 1, proofs(bad, 1))
        # A line that the tool added and the user does not have is the tool's, a second one is a fault.
        copy = (user_text.HEAD.format("Test") + user_text.BUDGET.decode() * 2 + ONE + "\n    by rfl\n").encode()
        with self.assertRaisesRegex(ValueError, "line 1 differs"):
            user_text.compiled(ONE.encode(), copy, "Test", 1, proofs(copy, 1))

    def test_pass_two(self):
        text = ONE + " by\n  rfl\n"
        self.check(text, attempt=2)
        self.refused("line 3 differs", text, lambda s: s.replace("x + 4", "x + 7"), attempt=2)
        self.refused("line 7 differs", text, lambda s: s.replace("rfl\n", "rfl\n  skip\n"), attempt=2)

    def test_file_for_pass_two(self):
        head = user_text.HEAD.format("Test")

        def spans(copy):
            """Lean ends the proof before the comment on the goal, or before the next command."""
            start = copy.index(b"models f by") + len(b"models f ")
            ends = [copy.find(s, start) for s in (b"\n  -- Prove", b"\ndef h", b"\nopen Nat")]
            return [(start, min(e for e in ends if e > 0))]
        for text in (ONE, ONE + "\n", ONE + "\n-- by hand\n", ONE.replace("\n", "\r\n") + "\r\n"):
            copy = head + matrix.pass_two(text, "Test", {}, "⊢ a = b")
            lf = copy.replace("\r\n", "\n")
            with self.subTest(text=text):
                user_text.offered(text.encode(), copy.encode(), "Test", spans(lf.encode()))
                for old, new, why in (
                        ("x + 4", "x + 7", "your text unchanged: line 3"), ("A comment", "No comment", "unchanged: line 1"),
                        ("def f", "open Nat\ndef f", "unchanged: line 3"),
                        ("\n  -- Prove", "\ndef h := 1\n  -- Prove", "contains more"),
                        ("⊢ a = b\n", "⊢ a = b\nopen Nat\n", "contains more"),
                        ("\n  -- These", "\ndef h := 1\n  -- These", "contains more|your text unchanged")):
                    self.assertIn(old, lf)
                    bad = lf.replace(old, new, 1).encode()
                    with self.assertRaisesRegex(ValueError, f"pass 2 .*({why}).*fault of the tool"):
                        user_text.offered(text.encode(), bad, "Test", spans(bad))
                for wrong in ([], spans(lf.encode()) * 2):
                    with self.assertRaisesRegex(ValueError, "exactly one proof.*fault of the tool"):
                        user_text.offered(text.encode(), copy.encode(), "Test", wrong)

    def test_file_for_pass_two_with_several_lines(self):
        """D4122: with several certify lines, each gets ` by`, the steps of pass 1 and, if open, its own goal."""
        head = user_text.HEAD.format("Test")

        def spans(copy):
            """Stands for Lean's parser: a proof runs from `by` over its comment lines to the end of its steps."""
            return [(m.start(1) + 1, m.end())
                    for m in re.finditer(rb"models \w+( by\n)(?:  --[^\n]*\n)*  [^\n]*", copy)]
        for text in (TWO, TWO.rstrip("\n"), TWO.replace("\n", "\r\n")):
            body = matrix.pass_two_many(text.replace("\r\n", "\n"), "Test", {}, {"b": "⊢ a = b\n    c"})
            copy = head + body
            with self.subTest(text=text):
                self.assertEqual(copy.count(" by\n"), 2)
                self.assertIn("-- This function passed in pass 1 with these steps", copy.split("certify Demo.b")[0])
                self.assertIn("  --   ⊢ a = b\n  --       c\n", copy.split("certify Demo.b")[1])
                self.assertNotIn("⊢", copy.split("certify Demo.b")[0])
                user_text.offered_many(text.encode(), copy.encode(), "Test", spans(copy.encode()))
                for old, new, why in (("x + 9", "x + 7", "your text unchanged: line 7"),
                                      ("-- Between both.", "open Nat", "your text unchanged: line 6"),
                                      ("\n-- The end.", "\ndef h := 1\n-- The end.", "your text unchanged")):
                    bad = copy.replace(old, new, 1).encode()
                    with self.assertRaisesRegex(ValueError, f"pass 2 .*({why}).*fault of the tool"):
                        user_text.offered_many(text.encode(), bad, "Test", spans(bad))
                with self.assertRaisesRegex(ValueError, "a proof for each certify line.*fault of the tool"):
                    user_text.offered_many(text.encode(), copy.encode(), "Test", spans(copy.encode())[:1])
                moved = [(a + 1, b) for a, b in spans(copy.encode())]
                with self.assertRaisesRegex(ValueError, "wrong place.*fault of the tool"):
                    user_text.offered_many(text.encode(), copy.encode(), "Test", moved)


if __name__ == "__main__":
    unittest.main()
