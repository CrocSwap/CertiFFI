# SPDX-License-Identifier: Apache-2.0
"""Synthetic registry, target projection and staging checks."""
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest

from .output_plan import OutputPlan
from .output_stage import stage
from .program import Program


OWNER = Program("CertiFFI.Programs.Example", roots=("caller", "leaf", "other"))
BASE = Path(*OWNER.function.split("."))
STAND = "Card/CTKernel/Standalone/"
LEAF = STAND + "LeafEntry.lean"
CALLER = STAND + "Caller.lean"
SITE = STAND + "ToLeaf.lean"
OTHER = STAND + "Other.lean"
PILOT = STAND + "LeafBind2.lean"
COMMON = STAND + "Deck.lean"
DATA = "CTKernel/Gen/Rows.lean"


def example(**options):
    plan = OutputPlan(OWNER)
    plan.schedule({s: SimpleNamespace(calls=((2, "leaf"),) if s == "caller" else ()) for s in OWNER.roots}, **options)
    plan.add(COMMON, "module", common=True)
    plan.add(CALLER, "module", owner="caller")
    plan.add(LEAF, "module", owner="leaf")
    plan.add(SITE, f"public import {OWNER.card}.Standalone.LeafBind2", owner="leaf", incoming=True)
    plan.add(OTHER, "module", owner="other")
    plan.pilot(PILOT, f"import {OWNER.gen}.Rows")
    plan.pilot(LEAF, "module")
    return plan


class OutputPlanTests(unittest.TestCase):
    def test_projection_from_same_registry(self):
        plan = example().close([DATA])
        self.assertEqual(set(plan.select([])), {COMMON})
        self.assertEqual(set(plan.select(["caller"])), {COMMON, CALLER, LEAF})
        sites = plan.select(["caller"], incoming=True)
        self.assertEqual(set(sites), {COMMON, CALLER, LEAF, SITE, PILOT})
        self.assertLess(list(sites).index(PILOT), list(sites).index(SITE))
        self.assertEqual(plan.registered(), {**sites, OTHER: "module"})
        self.assertEqual(plan.select(["other", "caller"]), plan.select(["caller", "other"]))
        self.assertEqual(plan.select(["leaf"])[LEAF], plan.registered()[LEAF])

    def test_partial_callee_only_supplies_entry_until_body_requested(self):
        entry = STAND + "LeafLive.lean"
        plan = example(expand=())
        plan.add(entry, "module", owner="leaf", entry=True)
        plan.close([DATA])
        self.assertEqual(set(plan.select(["caller"])), {COMMON, CALLER, entry})
        self.assertIn(LEAF, plan.select(["caller"], incoming=True))
        self.assertIn(LEAF, plan.select(["caller", "leaf"]))
        self.assertIn(LEAF, example(expand=(), leaves={"leaf"}).close([DATA]).select(["caller"]))

    def test_reject_noncanonical_targets(self):
        plan = example().close([DATA])
        for roots in [["caller", "caller"], ["missing"], []]:
            with self.assertRaises(ValueError):
                plan.select(roots, incoming=True)
        with self.assertRaises(ValueError):
            plan.add("Late.lean", "module")

    def test_whitespace_between_import_tokens(self):
        for keyword in ("public  import ", "public\timport ", "import\t", " public  import\t"):
            with self.subTest(keyword=keyword):
                plan = example()
                plan.add(STAND+"Use.lean", keyword+OWNER.card+".Standalone.Other", owner="leaf")
                self.assertIn(OTHER, plan.close([DATA]).select(["leaf"]))
                plan = example()
                plan.add(STAND+"Use.lean", keyword+OWNER.card+".Standalone.Absent", owner="leaf")
                with self.assertRaisesRegex(ValueError, "missing generated import"):
                    plan.close([DATA])

    def test_collision_and_missing_producer(self):
        for name in [CALLER, "../Root.lean", "/Tmp.lean", "A//B.lean", "A.b.lean"]:
            with self.assertRaises(ValueError):
                example().add(name, "module")
        with self.assertRaisesRegex(ValueError, "missing generated import"):
            example().close()
        with self.assertRaisesRegex(ValueError, "duplicate prebuilt"):
            example().close([LEAF, DATA])
        with self.assertRaises(ValueError):
            OutputPlan(OWNER).close()

    def test_equal_entry_only_and_no_redeclared_bind(self):
        for path, src in [(LEAF, "different"), (PILOT, "module")]:
            plan = OutputPlan(OWNER)
            plan.add(path, "module")
            with self.assertRaisesRegex(ValueError, "conflicting pilot"):
                plan.pilot(path, src)
        with self.assertRaises(ValueError):
            example().pilot(LEAF, "module")

    def test_dependency_cycles(self):
        plan = example()
        plan.add(STAND+"Loop.lean", f"import {OWNER.card}.Standalone.Loop")
        with self.assertRaises(ValueError):
            plan.close([DATA])
        plan = OutputPlan(OWNER)
        with self.assertRaises(ValueError):
            plan.schedule({"caller": SimpleNamespace(calls=())})


class StageTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        subprocess.run(["git", "init", "-q"], cwd=self.root, check=True)
        self.work = self.root / ".lake/joint"
        self.plan = example().close([DATA])

    def run_stage(self, roots, baseline=()):
        return stage(self.plan, roots, incoming=True, root=self.root, work=self.work, baseline=baseline)

    def old(self, n):
        rel = BASE / STAND / f"OldBundledBind{n}.lean"
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(b"module\n")
        return str(rel), hashlib.sha256(path.read_bytes()).hexdigest()

    def ledger(self, known):
        self.work.mkdir(parents=True, exist_ok=True)
        (self.work / "staged.json").write_text(json.dumps(known))

    def test_five_retired_but_not_prebuilt_or_unselected(self):
        stale = dict(self.old(n) for n in range(5))
        prebuilt, digest = self.old(9)
        self.ledger({**stale, prebuilt: digest})
        _, retired = self.run_stage(["caller"], {prebuilt})
        self.assertEqual(set(retired), set(stale))
        self.assertTrue((self.root / prebuilt).exists())
        for name in stale:
            self.assertFalse((self.root / name).exists())
            self.assertEqual(next(self.work.glob("retired-*/" + name)).read_bytes(), b"module\n")
        _, retired = self.run_stage(["other"], {prebuilt})
        self.assertFalse(retired)
        self.assertTrue((self.root / BASE / CALLER).exists())
        self.assertTrue((self.root / BASE / PILOT).exists())

    def test_modified_stale_is_not_moved(self):
        a, b = self.old(1), self.old(2)
        self.ledger(dict([a, b]))
        (self.root / b[0]).write_text("modified")
        with self.assertRaisesRegex(ValueError, "modified obsolete"):
            self.run_stage(["leaf"])
        self.assertTrue((self.root / a[0]).exists())
        self.assertFalse((self.root / BASE / LEAF).exists())

    def test_refuse_links_and_tracked_files(self):
        name, sha = self.old(1)
        self.ledger({name: sha})
        subprocess.run(["git", "add", name], cwd=self.root, check=True)
        with self.assertRaisesRegex(ValueError, "unsafe retired"):
            self.run_stage(["other"])
        self.ledger({})
        (self.root / BASE / OTHER).symlink_to(self.root / name)
        with self.assertRaisesRegex(ValueError, "unsafe path"):
            self.run_stage(["other"])

    def test_prebuild_and_local_changes_preserved(self):
        with self.assertRaisesRegex(ValueError, "prebuild mismatch"):
            self.run_stage(["leaf"], {str(BASE / LEAF)})
        self.run_stage(["leaf"])
        path = self.root / BASE / LEAF
        path.write_text("local edit")
        with self.assertRaisesRegex(ValueError, "local change"):
            self.run_stage(["leaf"])
        self.assertEqual(path.read_text(), "local edit")
