import json
import re
import unittest
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from . import matrix, user_text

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
                    self.assertTrue(copy.startswith(text[:20].encode(), user_text.begin(copy, "Test", 1)))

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

    def test_pass_two(self):
        text = ONE + " by\n  rfl\n"
        self.check(text, attempt=2)
        self.refused("line 3 differs", text, lambda s: s.replace("x + 4", "x + 7"), attempt=2)
        self.refused("line 7 differs", text, lambda s: s.replace("rfl\n", "rfl\n  skip\n"), attempt=2)

    def test_file_for_pass_two(self):
        for text in (ONE, ONE + "\n", ONE + "\n-- by hand\n", ONE.replace("\n", "\r\n") + "\r\n"):
            copy = matrix.pass_two(text, "Test", {}, "⊢ a = b")
            with self.subTest(text=text):
                user_text.offered(text.encode(), copy.encode())
                for old, new in (("x + 4", "x + 7"), ("A comment", "No comment"), ("models f", "models g")):
                    with self.assertRaisesRegex(ValueError, "does not contain your text unchanged.*fault of the tool"):
                        user_text.offered(text.encode(), copy.replace(old, new, 1).encode())


if __name__ == "__main__":
    unittest.main()
