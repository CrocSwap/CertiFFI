# SPDX-License-Identifier: Apache-2.0
"""C-below in tools/gates.py: the verdict on lists, without Lean. What Lean reads out of a statement is tested by the
scenario "below" of test-gates.py, which needs a built library."""
import hashlib
import importlib.util
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SPEC = importlib.util.spec_from_file_location("gates_below", Path(__file__).with_name("gates.py"))
g = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(g)

OLD = {("A.x", "arm", "1"), ("A.y", "os", "2")}


class LayerLeaks(unittest.TestCase):
    def test_the_old_cases_pass(self):
        self.assertEqual(g.below_verdict(OLD, OLD, OLD), [])
        self.assertEqual(g.below_verdict(OLD, OLD, None), [])
        two = {("A.inst", "arm", "1"), ("A.inst", "arm", "2")}      # two instances that Lean named alike
        self.assertEqual(g.below_verdict(two, two, two), [])
        self.assertEqual(len(g.below_verdict(two | {("A.inst", "arm", "3")}, two, two)), 1)

    def test_a_shorter_list_passes(self):
        one = {("A.x", "arm", "1")}
        self.assertEqual(g.below_verdict(one, one, OLD), [])

    def test_a_new_statement_is_red(self):
        for layer, home in (("arm", "IsaWitness"), ("os", "OSWitness")):
            bad = g.below_verdict(OLD | {("A.z", layer, "3")}, OLD, OLD)
            self.assertEqual(len(bad), 1)
            self.assertIn("A.z: a new statement", bad[0])
            self.assertIn(home, bad[0])

    def test_a_changed_statement_is_red(self):
        bad = g.below_verdict({("A.x", "arm", "9"), ("A.y", "os", "2")}, OLD, OLD)
        self.assertEqual(len(bad), 1)
        self.assertIn("its statement changed", bad[0])

    def test_a_row_that_no_longer_holds_is_red(self):
        bad = g.below_verdict({("A.x", "arm", "1")}, OLD, OLD)
        self.assertEqual(len(bad), 1)
        self.assertIn("drop its row", bad[0])

    def test_the_list_cannot_grow_or_take_a_new_digest(self):
        for more in (OLD | {("A.z", "arm", "3")}, {("A.x", "arm", "9"), ("A.y", "os", "2")}):
            bad = g.below_verdict(more, more, OLD)
            self.assertEqual(len(bad), 1)
            self.assertIn("may only get shorter", bad[0])

    def test_the_list_may_grow_when_what_stays_changes(self):
        more = OLD | {("A.z", "arm", "3")}
        answer = g.below_verdict(more, more, OLD, stays_changed=True)
        self.assertEqual(len(answer), 1)
        self.assertTrue(answer[0].startswith("TO REVIEW: 1 rows"))
        self.assertIn("a new statement", g.below_verdict(more, OLD, OLD, stays_changed=True)[0])     # not listed: still red

    def test_rows_that_came_in_are_red_until_somebody_signed_exactly_them(self):
        more = OLD | {("A.z", "arm", "3")}
        sign = hashlib.sha256(b"A.z\tarm\t3\n").hexdigest()
        look = lambda rows, read: g.below_verdict(rows, rows, OLD, stays_changed=True, read=read)
        self.assertEqual([x[:21] for x in look(more, {(sign, 1)})], ["INFO read and signed:"])
        self.assertIn(sign, look(more, set())[0])
        for read in ({(sign, 2)}, {("0" * 64, 1)}):
            self.assertTrue(look(more, read)[0].startswith("TO REVIEW"))
        self.assertTrue(look(more | {("A.zz", "arm", "3")}, {(sign, 1)})[0].startswith("TO REVIEW: 2 rows"))
        self.assertIn("may only get shorter", g.below_verdict(more, more, OLD, read={(sign, 1)})[0])     # a signature alone opens nothing

    def test_who_read(self):
        with tempfile.TemporaryDirectory() as root:
            table = Path(root) / g.BELOW_READ
            table.parent.mkdir()
            head = "digest\trows\treader\n"
            table.write_text(head)
            self.assertEqual(g.below_read(root), set())
            table.write_text(head + "a" * 64 + "\t3\tct2\n")
            self.assertEqual(g.below_read(root), {("a" * 64, 3)})
            for bad in ("a" * 63 + "\t3\tct2\n", "a" * 64 + "\t0\tct2\n", "a" * 64 + "\t3\t \n"):
                table.write_text(head + bad)
                with self.assertRaises(ValueError):
                    g.below_read(root)

    def test_a_new_pin_may_renew_a_digest_but_brings_no_name(self):
        renewed = {("A.x", "arm", "9"), ("A.y", "os", "2")}
        more = OLD | {("A.z", "arm", "3")}
        for pins in (("IsaWitness",), ("OSWitness",), ("IsaWitness", "OSWitness")):
            answer = g.below_verdict(renewed, renewed, OLD, pin_moved=pins)
            self.assertEqual(len(answer), 1)
            self.assertTrue(answer[0].startswith("TO REVIEW: 1 rows"))
            self.assertIn("this land changes the pin of " + " and ".join(pins) + ".", answer[0])
            answer = g.below_verdict(more, more, OLD, pin_moved=pins)
            self.assertEqual(len(answer), 1)
            self.assertIn("may only get shorter", answer[0])
            self.assertIn("A.z: a new statement", g.below_verdict(more, OLD, OLD, pin_moved=pins)[0])
            self.assertEqual(g.below_allowed(renewed | more, OLD, False, pins), renewed | OLD)

    def test_which_pin_moved(self):
        def manifest(isa, os_, other):
            return json.dumps({"packages": [{"name": n, "rev": r} for n, r in
                                            (("IsaWitness", isa), ("OSWitness", os_), ("Other", other))]})
        clean = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        with tempfile.TemporaryDirectory() as root, mock.patch.dict(os.environ, clean, clear=True), \
                mock.patch.object(g.ARGS, "base", None):
            (Path(root) / "tools").mkdir()
            for rel, text in ((g.BELOW, "constant\tlayer\tdigest\nA.x\tarm\t1\n"), (g.BELOW_STAY, "kind\tname\treason\n"),
                              (g.BELOW_DEFS, "constant\tlayer\n"), ("lake-manifest.json", manifest("1", "1", "1"))):
                (Path(root) / rel).write_text(text)
            for args in (("init", "-q", "-b", "master"), ("add", "."),
                         ("-c", "user.name=test", "-c", "user.email=test@invalid", "commit", "-q", "-m", "base")):
                subprocess.run(["git", "-C", root, *args], check=True)
            for revs, moved in ((("1", "1", "1"), ()), (("2", "1", "1"), ("IsaWitness",)), (("1", "2", "1"), ("OSWitness",)),
                                (("2", "2", "1"), ("IsaWitness", "OSWitness")), (("1", "1", "2"), ())):
                (Path(root) / "lake-manifest.json").write_text(manifest(*revs))
                self.assertEqual(g.below_at_base(root), ({("A.x", "arm", "1")}, False, moved, set()))

    def test_a_long_answer_is_cut_but_stays_red(self):
        bad = g.below_verdict({(f"A.{i}", "arm", "1") for i in range(500)}, set(), set())
        self.assertEqual(len(bad), g.BELOW_SHOW + 1)
        self.assertIn("460 more", bad[-1])

    def test_tables(self):
        head = "constant\tlayer\tdigest\n"
        self.assertEqual(g.below_rows(head + "A.x\tarm\t1\nA.y\tos\t2\n", "t"), OLD)
        for bad in ("", "A.x\tarm\t1\n", head + "A.x\tboth\t1\n", head + "A.x\tarm\n", head + "A.y\tos\t2\nA.x\tarm\t1\n",
                    head + "A.x\tarm\t1\nA.x\tarm\t1\n"):
            with self.assertRaises(ValueError):
                g.below_rows(bad, "t")

    def test_definitions_in_folders_that_stay(self):
        now = {("A.d", "arm"), ("A.e", "os")}
        self.assertEqual(g.below_defs("constant\tlayer\nA.d\tarm\nA.e\tos\n", "t"), now)
        self.assertEqual(g.below_defs_verdict(now, now, now), [])
        self.assertEqual(g.below_defs_verdict(now, now, None), [])
        self.assertIn("--write-below", g.below_defs_verdict(now, {("A.d", "arm")}, now)[0])
        told = g.below_defs_verdict(now, now, {("A.d", "arm")})
        self.assertTrue(all(x.startswith("INFO ") for x in told))
        self.assertIn("A.e (Linux alone)", told[-1])
        for bad in ("", "constant\tlayer\nA.d\tboth\n", "constant\tlayer\nA.d\n"):
            with self.assertRaises(ValueError):
                g.below_defs(bad, "t")

    def test_what_stays(self):
        with tempfile.TemporaryDirectory() as root:
            table = Path(root) / g.BELOW_STAY
            table.parent.mkdir()
            head = "kind\tname\treason\n"
            table.write_text(head + "module\tCertiFFI.Card.Walk\twhole runs\nconstant\tCertiFFI.Card.A.b\tplant\n"
                             "moves\tCertiFFI.Card.Walk.c\tplant\n")
            self.assertEqual(g.below_stay(root), [["CertiFFI.Card.Walk"], ["CertiFFI.Card.A.b"], ["CertiFFI.Card.Walk.c"]])
            for bad in ("module\tCertiFFI\tall\n", "module\tCertiFFI.Card.Walk\t \n", "file\tCertiFFI.Card.Walk\tx\n",
                        "module\tCertiFFI.Card.Walk\tx\n" * 2):
                table.write_text(head + bad)
                with self.assertRaises(ValueError):
                    g.below_stay(root)

    def test_the_tables_of_this_tree(self):
        root = Path(__file__).resolve().parents[1]
        self.assertTrue(g.below_stay(root)[0])
        g.below_rows((root / g.BELOW).read_text(), g.BELOW)


if __name__ == "__main__":
    unittest.main()
