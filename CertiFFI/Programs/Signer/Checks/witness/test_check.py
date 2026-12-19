# SPDX-License-Identifier: Apache-2.0
"""Run with python3 -I. Negative controls use in-memory edits only."""
import sys
import unittest
from collections import Counter
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check


class WitnessTests(unittest.TestCase):
    def test_split_label_needs_corresponding_proof(self):
        root = Path("/audit")
        data = root / "Owner/LabelDefs.lean"
        proof = root / "Owner/Label.lean"
        source = "namespace Owner.Label\nabbrev lab : Lab := value\nend Owner.Label\n"
        body = ("public import Owner.LabelDefs\nnamespace Owner.Label\n"
                "theorem lab_nonconst : _root_.Owner.Label.lab.pubMem 0 ∧ ¬ _root_.Owner.Label.lab.pubMem 1 := h\n")

        def valid(text, paths=(data, proof)):
            with patch.object(Path, "read_text", return_value=text):
                return check.lint.label_proofs(data, source, paths, root)

        self.assertTrue(valid(body))
        for head in ("def lab (_ : Nat) : Lab", "def lab {i : Nat} : Lab",
                     "abbrev lab\n(_ : Nat) : (Lab)", "def Owner.lab : Lab"):
            variant = source.replace("abbrev lab : Lab", head)
            with patch.object(Path, "read_text", return_value="public import Owner.LabelDefs\n"):
                self.assertFalse(check.lint.label_proofs(data, variant, (data, proof), root))
        self.assertFalse(valid(body, (data,)))
        self.assertFalse(valid(body.replace("theorem", "end Owner.Label\nnamespace Unrelated\ntheorem")))
        self.assertFalse(valid(body.replace("_root_.Owner.Label.", "_root_.Unrelated.")))
        self.assertFalse(valid("/-\n" + body + "-/"))
        self.assertFalse(valid(body.replace("theorem", "/-\ntheorem") + "-/"))
        self.assertFalse(valid(body.replace("lab.pubMem", "other.pubMem")))
        self.assertFalse(valid(body.replace("¬ _root_.Owner.Label.lab.pubMem", "¬ other.pubMem")))
        self.assertFalse(valid('"' + body + '"'))
        self.assertTrue(valid(body.replace("theorem", "@[simp] private theorem")))
        with patch.object(Path, "read_text", return_value=body.replace("¬", "")):
            for prefix in ("noncomputable ", "@[inline] ", "private noncomputable "):
                variant = source.replace("abbrev", prefix + "def")
                self.assertFalse(check.lint.label_proofs(data, variant, (data, proof), root))
        for target in ("Owner.LabelDefs", "namespace Owner.Label", "lab_nonconst", "¬", ".pubMem"):
            self.assertFalse(valid(body.replace(target, "other")))

    def test_inventory(self):
        expected, passes, _, owners = check.inventory()
        self.assertEqual(set(owners), {k for pair in expected for k in pair})
        self.assertEqual(sum(expected.values()), len(check.lines("witnesses.tsv")) +
                         sum(map(len, passes)))
        self.assertTrue(all(passes))

    def test_mutants(self):
        lines = check.lines
        for name in ("witnesses.tsv", "coverage.tsv"):
            data = lines(name)
            first = data[0].split("\t")
            edits = [[], data[1:], data + data[:1]]
            for i, val in enumerate(("Unknown.claim", "Unknown.witness", "open", "", "invalid")):
                row = first.copy()
                if i == len(row):
                    row.append(val)
                else:
                    row[i] = val
                edits.append(["\t".join(row)] + data[1:])
            for j, changed in enumerate(edits):
                with self.subTest(name=name, change=j), patch.object(
                        check, "lines", lambda n: changed if n == name else lines(n)):
                    with self.assertRaises(ValueError):
                        check.inventory()

    def test_literal_true(self):
        for expression in ("True", "(True)", "(( True ))", "\n True", "/- sep -/ True",
                           "-- line\n(True)", "/- outer /- inner -/ -/ (True)", "True /- frame -/"):
            self.assertEqual(check.lint.true_lines("def pred : Nat → Prop := fun _ => " + expression), {1})
        for head in ('def tag := "/-"', 'def «/-» := 1', 'def tag := "\\"/-"'):
            self.assertEqual(check.lint.true_lines(head + "\nfun _ => True"), {2})
        self.assertEqual(check.lint.true_lines("fun _ => «True»"), {1})
        self.assertFalse(check.lint.true_lines('def tag := "fun _ => True"'))
        self.assertFalse(check.lint.true_lines("    (fun _ => True) /- frame -/ houtL"))
        self.assertFalse(check.lint.true_lines("/- fun _ => True -/\n-- fun _ => True"))

    def test_log(self):
        pairs = Counter([("C", "W"), ("C", "X")])
        primary = "OK\tM\tC (via export alias A)\twitness=W std3\n"
        extra = "OK\tM\tC\twitness=X std3\n"
        summary = "SUMMARY\tchecked=2\tfailed=0\n"
        check.check_log(primary + extra + summary, pairs)
        for bad in (primary, extra, primary * 2, primary + extra * 2,
                    primary + extra.replace(" std3", ""), primary + extra + "FAIL\tC\n"):
            with self.assertRaises(ValueError):
                check.check_log(bad + summary, pairs)


if __name__ == "__main__":
    unittest.main()
