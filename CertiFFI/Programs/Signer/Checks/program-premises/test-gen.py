#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Regression tests for D2461 program generation. Mutations use private copies."""
from contextlib import redirect_stdout
import io
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / "tools/program-premises"))
import gen

TOOLS = gen.owner_records.view(ROOT) / "tools"
SET = Path("programs/signer-v2")
SOURCE = Path("program-premises")
PARITY = "--parity" in sys.argv
if PARITY:
    sys.argv.remove("--parity")


class Generation(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.tools = Path(temp.name) / "tools"
        for name in ("programs.tsv", "lock.tsv"):
            self.copy(name)
        for folder in (SOURCE, "programs", "facts"):
            shutil.copytree(TOOLS / folder, self.tools / folder)
        for name in ("required.txt", *[p.name for p in (TOOLS / "evidence/check").glob("D-*.py")]):
            self.copy(Path("evidence/check") / name)

    def copy(self, path):
        (self.tools / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(TOOLS / path, self.tools / path)

    def run_gen(self, check=True):
        with redirect_stdout(io.StringIO()):
            gen.run(self.tools, check)

    def test_regeneration(self):
        self.run_gen()
        (self.tools / SET / "premises.tsv").unlink()
        with self.assertRaises(ValueError):
            self.run_gen()
        self.run_gen(False)
        self.run_gen()
        for name in ("premises.tsv", "consumers.tsv", "coverage.tsv"):
            self.assertEqual((self.tools / SET / name).read_bytes(), (TOOLS / SET / name).read_bytes())

    @unittest.skipUnless(PARITY, "compare remaining overlapping entries")
    def test_original_rows(self):
        facts = gen.pinned_facts(str(TOOLS / "facts/signer.tsv"))
        original = {r[0]: gen.renderer.render("\t".join(r[:7]), facts)
                    for r in (s.split("\t") for s in (TOOLS / "premises.tsv").read_text().splitlines()[1:])}
        rows = list(gen.read(self.tools / SET / "premises.tsv", gen.BASE + " level tie relation"))
        split = {"D-IMAGEUNMOD", "D-SEALRES", "D-LAUNCHSTATE"}
        self.assertEqual(19, len(rows))
        self.assertTrue(split <= {row[0] for row in rows})
        path = self.tools / SET / "premises.tsv"
        rendered = gen.generate(self.tools, expand=True)[path].decode().splitlines()[1:]
        self.assertEqual(len(rows), len(rendered))
        for row, expanded in zip(rows, rendered):
            self.assertEqual(row[7], "program")
            self.assertEqual(len(row[8].split("|")), len(row[9].split("|")))
            if row[0] not in original:
                continue
            legacy = original[row[0]].split("\t")
            self.assertEqual(legacy[1:3], row[1:3], row[0])
            self.assertEqual(legacy[6], row[6], row[0])
            if row[0] not in split:
                self.assertEqual(original[row[0]], expanded.rsplit("\t", 3)[0])

    def test_separate_host_edges(self):
        host_ids = {"D-" + name for name in
                    "LINUXMAP NOPTRACE NORESIDUAL NORMALLEAF R1-THP TLBMAINT VDSO".split()}
        header = gen.BASE + " level"
        import runpy
        live = {r[0]: r for r in runpy.run_path(str(TOOLS / "deploy_library.py"))["projected_composite"](TOOLS.parent)[3] if r[7] != "program"}
        signer = {r[0]: r for r in gen.read(self.tools / SET / "premises.tsv", header + " tie relation")}
        self.assertEqual(live["D-LINUXMAP"][2], "LinuxMapLaw")
        self.assertTrue(host_ids.isdisjoint(signer))
        for host in host_ids:
            self.assertEqual(live[host][7], "os-deployment")
            row = signer[host + "-SIGNER"]
            self.assertEqual(row[2], "-")
            self.assertEqual(row[7], "program")
            ties = list(zip(row[8].split("|"), row[9].split("|"), strict=True))
            self.assertIn(("outside:osw:hosts/gb10/premises.tsv#" + host, "external"), ties)

    def test_host_tie_check(self):
        """reviewer-2 MED-1: a host-dependency tie cites the host row's check (or OPEN), not the program check."""
        rows = list(gen.read(self.tools / SET / "consumers.tsv",
                             "program elf_sha256 id level target relation check consumer note"))
        host = [r for r in rows if r[5] == "external" and r[7].startswith("osw:hosts/gb10/premises.tsv#")]
        self.assertTrue(host)
        required = (TOOLS / "evidence/check/required.txt").read_text().splitlines()
        for r in host:
            h = r[7].split("#")[1]
            self.assertEqual(r[6], h + ".py" if h in required else "OPEN", r[2])
            self.assertNotEqual(r[6], r[2] + ".py", r[2])
        self.assertIn(("D-TLBMAINT-SIGNER", "D-TLBMAINT.py"), {(r[2], r[6]) for r in host})
        self.assertIn(("D-R1-THP-SIGNER", "OPEN"), {(r[2], r[6]) for r in host})
        # splice: a host tie whose id is malformed fails closed instead of citing the program check
        with self.assertRaisesRegex(ValueError, "malformed host tie"):
            gen.tie_check("external", "osw:hosts/gb10/premises.tsv#d-lower", "D-X.py", [])
        self.assertEqual(gen.tie_check("external", "Some/File.lean:1", "D-X.py", []), "D-X.py")

    def test_field_coverage(self):
        rows = list(gen.read(self.tools / SET / "coverage.tsv",
                             "program elf_sha256 target status stems relations"))
        fields = {r[2]: r[3:] for r in rows}
        self.assertEqual(len(rows), len(fields))
        self.assertFalse(any(key.startswith("outside:") for key in fields))
        self.assertEqual(fields["CardEntryS.btypeNext"], ["GAP", "D-LTBTYPE", "GAP"])
        self.assertNotIn("RunConditions.guard", fields)
        self.assertEqual(fields["B1.RseqCsIsolated"][0], "direct-covered")
        self.assertEqual(fields["B2/B3.ResidentX"][0], "support-only")
        self.assertGreater(len(fields["B2/B3.ResidentX"][1].split("|")), 1)

    def test_pending_visibility(self):
        fields = {r[2]: r[3:] for r in gen.read(self.tools / SET / "coverage.tsv",
                                                "program elf_sha256 target status stems relations")}
        key = ("prog", "sha", "field")
        pending = [(key, "D-FUTURE", "direct"), (key, "D-OUTSIDE", "external")]
        self.assertEqual(list(gen.coverage([], pending))[0][3:],
                         ["pending-only", "D-FUTURE", "direct"])
        active = [("prog", "sha", "D-NOW", "program", "field", "support")]
        self.assertEqual(list(gen.coverage(active, pending))[0][3:],
                         ["support-only", "D-NOW", "support"])
        self.assertNotIn("pending-only", {v[0] for v in fields.values()})

    def test_split_attribution(self):
        from collections import Counter
        manifest = list(gen.read(self.tools / SET / "consumers.tsv",
                                 "program elf_sha256 id level target relation check consumer note"))
        self.assertEqual(Counter(r[5] for r in manifest),
                         {"direct": 1, "support": 31, "external": 12, "GAP": 1})
        self.assertEqual(len({r[2] for r in manifest}), 14)
        self.assertTrue({"D-SEALMARK", "D-CT0LAYOUT", "D-CT0LIMBALIGN"}.isdisjoint(r[2] for r in manifest))
        self.assertEqual({r[2] for r in manifest if r[5] == "GAP"}, {"D-LTBTYPE"})

    def test_mixed_relations(self):
        manifest = [("prog", "sha", "D-" + r.upper(), "program", "field", r)
                    for r in ("support", "direct", "GAP")]
        self.assertEqual(list(gen.coverage(manifest[:2]))[0][3], "direct-covered")
        self.assertEqual(list(gen.coverage(manifest))[0][3:], [
            "GAP", "D-SUPPORT|D-DIRECT|D-GAP", "support|direct|GAP"])

    def test_hand_edits(self):
        for name in ("premises.tsv", "consumers.tsv", "coverage.tsv"):
            path = self.tools / SET / name
            data = path.read_bytes()
            header, *lines = data.splitlines(keepends=True)
            for altered in (lines[1:], lines * 2, lines[::-1]):
                path.write_bytes(header + b"".join(altered))
                with self.assertRaises(ValueError):
                    self.run_gen()
            for index in range(len(header.split(b"\t"))):
                fields = lines[0].split(b"\t")
                fields[index] = b"forged"
                path.write_bytes(header + b"\t".join(fields) + b"".join(lines[1:]))
                with self.subTest(name=name, index=index), self.assertRaises(ValueError):
                    self.run_gen()
            path.write_bytes(data)

    def test_rewritten_manifest(self):
        path = self.tools / SOURCE / "edges.tsv"
        clean = path.read_text()
        for before in ("support", "GAP"):
            forged = clean.replace("\t" + before + "\t", "\tdirect\t", 1)
            self.assertNotEqual(clean, forged)
            path.write_text(forged)
            self.run_gen(False)
            with self.assertRaisesRegex(ValueError, "unreviewed"):
                self.run_gen()

    def test_bad_inputs(self):
        cases = [
            ("sets.tsv", "signer-v2", "signer-p2"),
            ("sets.tsv", "signer-v2", "../signer"),
            ("templates.tsv", "@facts:Signer.", "@facts:Other."),
            ("templates.tsv", "@facts:Signer.", "@facts:Signer.noSuchFact."),
            ("templates.tsv", "\tD-LTBTYPE.py\n", "\tOPEN\n"),
            ("edges.tsv", "\texternal\t", "\tdirect\t"),
            ("edges.tsv", "D-LAUNCHSTATE", "D-VHE"),
            ("edges.tsv", "\tsupport\t", "\tbogus\t"),
        ]
        for name, before, after in cases:
            path = self.tools / SOURCE / name
            clean = path.read_text()
            self.assertIn(before, clean)
            path.write_text(clean.replace(before, after, 1))
            with self.subTest(name=name, before=before), self.assertRaises((ValueError, SystemExit)):
                self.run_gen(False)
            path.write_text(clean)

    def test_stale_program(self):
        other = self.tools / "programs/unregistered"
        other.mkdir()
        (other / "premises.tsv").touch()
        with self.assertRaisesRegex(ValueError, "unregistered"):
            self.run_gen()

    def test_duplicate_template(self):
        path = self.tools / SOURCE / "templates.tsv"
        text = path.read_text()
        path.write_text(text + text.splitlines()[1] + "\n")
        with self.assertRaisesRegex(ValueError, "template"):
            self.run_gen(False)

    def test_mismatched_facts(self):
        path = self.tools / "facts/signer.tsv"
        sha = gen.sets(self.tools)["signer-v2"][0]
        path.write_text(path.read_text().replace(sha, "0" * 64))
        with self.assertRaisesRegex(ValueError, "facts SHA"):
            self.run_gen(False)


if __name__ == "__main__":
    unittest.main()
