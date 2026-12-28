# SPDX-License-Identifier: Apache-2.0
"""Exercise linked placement and counted reuse under a second program owner."""
from dataclasses import replace
from pathlib import Path
from runpy import run_path
import sys
from tempfile import TemporaryDirectory
import unittest

# The fixture imports `walk_gen`, not `tools.walk_gen`. Use the same here: with both names Python loads the modules twice, and `rendering()` of the
# fixture's owner is not seen by the generator.
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from walk_gen import linked_placement, linked_reuse, linked_segments, linked_symbols
from walk_gen.cli import generate_from_listings
from walk_gen.linked_cost import costs


# Load the same program-owned inputs as the independent Lean fixture.
path = Path(__file__).resolve().parents[2] / "CertiFFI/Programs/DemoProbe/Checks/fixture.py"
fixture = run_path(str(path))
PROFILE, ENTRIES, FAMILIES = fixture["PROFILE"], fixture["ENTRIES"], fixture["FAMILIES"]
example = fixture["example"]


class LinkedReuseTests(unittest.TestCase):
    def render(self, offset, pages=1):
        self.assertEqual(PROFILE.namespace, "CertiFFI.Programs.DemoProbe")
        k = example(offset, pages)
        self.assertEqual(k.edges, {("entry", 3): "leaf"})
        self.assertEqual(costs(PROFILE, k)["entry", None], 18)
        with TemporaryDirectory() as tmp, PROFILE.rendering():
            stage = Path(tmp)
            out = stage.joinpath(*PROFILE.gen.split("."))
            symbols = linked_reuse.joined_symbols(ENTRIES, FAMILIES)
            items, skipped = generate_from_listings(
                k.source, out, PROFILE.gen, PROFILE.gen, only_symbols=symbols,
                emit_facts=False, emit_blocks=True, record_symbols=symbols,
                segments_only=True, table_segments=True)
            self.assertFalse(skipped)
            self.assertEqual(len(items), 2)
            linked_symbols.generate(k, stage)
            linked_placement.generate(k, stage, tuple(k.rows))
            linked_reuse.generate(PROFILE, k, out, ENTRIES, FAMILIES)
            return {p.relative_to(out).as_posix(): p.read_text() for p in out.rglob("*.lean")}

    def test_relocated_loop_call(self):
        first = self.render(32)
        second = self.render(0x1040, 2)
        for files, addr, imm in ((first, "0x1020", 5), (second, "0x2040", 1037)):
            self.assertIn(f"def entry : BitVec 64 := {addr}#64", files["Leaf.lean"])
            self.assertIn(f"| 3 => .bl {imm}", files["Entry.lean"])
            self.assertIn(f"(Joined.Leaf.pc 0) (words 3) {imm} :=", files["Joined/Entry.lean"])
            self.assertIn("theorem leafPlace", files["Symbols/Leaf.lean"])
            self.assertIn("theorem entryCall3", files["Placed/Entry.lean"])
            self.assertIn("theorem target", files["LeafPlacement.lean"])
            self.assertIn("abbrev cycles : Nat := 3", files["Joined/Leaf.lean"])
            self.assertIn("abbrev steps : Nat := 18", files["Joined/Entry.lean"])
            self.assertIn("theorem counted", files["Joined/Entry.lean"])
            self.assertIn("theorem region_contract", files["EntryRecordedRegion.lean"])
            self.assertIn("theorem back ", files["PilotSites/Entry0.lean"])
            self.assertIn("DemoProbeDisjoint", files["Joined/Entry.lean"])
            self.assertIn("DemoProbeArgs", files["Placed/Leaf.lean"])
            for text in files.values():
                self.assertNotRegex(text, r"Signer|Schnorr|CtSign|\{program\.")

    def test_segment_binding(self):
        k = example(32)
        profile = replace(PROFILE, segments=("leaf",))
        with TemporaryDirectory() as tmp, profile.rendering():
            out = Path(tmp)
            _, skipped = generate_from_listings(
                k.source, out, profile.gen, profile.gen, only_symbols=profile.segments,
                emit_facts=False, emit_blocks=True, record_symbols=profile.segments,
                segments_only=True)
            self.assertFalse(skipped)
            linked_segments.generate(k, out)
            text = (out / "LeafSegments.lean").read_text()
            self.assertIn(profile.gen + ".LeafSegments", text)
            self.assertIn("RecordedContractN plan E P 2", text)
            self.assertNotIn("Signer", text)

    def test_profile_names(self):
        for key in ("image_args", "image_disjoint", "recorded_module",
                    "placement_interface", "placement_module"):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "invalid owner module"):
                replace(PROFILE, **{key: "Bad\nimport X"})

    def test_unknown_family(self):
        with self.assertRaisesRegex(ValueError, "unknown ABI family"):
            linked_reuse.joined_symbols(ENTRIES, {})
