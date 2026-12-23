# SPDX-License-Identifier: Apache-2.0
"""Read-only table witnesses use the signed argument order and the entire footprint."""
import unittest

from . import table_spec, table_witnesses
from .test_witnesses import symbol


def render(header, pc=4096, *, byte_bases=frozenset()):
    source = f"""layout Unit from image using AAPCS64
certify Unit.lookup {header} frame 0 keeps abi models f"""
    layout, roles = table_spec.interfaces(source)
    return table_witnesses.emit(symbol("lookup", pc), roles["lookup"], "Example", layout,
                                author_namespace="Author", byte_bases=byte_bases)


class TableWitnessTests(unittest.TestCase):
    def test_model_order_and_scalar_projection(self):
        text = render("(t : roTable U8 @ x4 fixed 16) (x : U8 @ x0) returns x0")
        self.assertIn("setIfInBounds 4 8192", text)
        self.assertIn(f"setIfInBounds 0 {2**63 + 128}", text)
        self.assertIn("tableValues page 8192 1 16", text)
        self.assertIn("tableInput (d := args) mapping 4096 8192 1 16", text)
        self.assertIn("Done start (model xs4 128) dst", text)
        self.assertIn("concrete_run _root_.Author.Unit.lookup.certified", text)

    def test_independent_tables(self):
        text = render("(s : roTable U @ x0 fixed 1) (t : roTable U8 @ x1 fixed 256) returns x0")
        self.assertIn("tableValues page 8192 8 1", text)
        self.assertIn("tableValues page 8200 1 256", text)
        self.assertIn("entered grant0 grant1", text)
        self.assertIn("start xs0 xs1 loadedHere", text)
        self.assertIn("Done start (model xs0 xs1) dst", text)
        self.assertIn("imageEnv page sites stopPC", text)

    def test_crossing_read_preserves_page_origin(self):
        text = render("(s : roTable U @ x0 fixed 1) (t : roTable U8 @ x1 fixed 256) returns x0",
                      byte_bases={0})
        self.assertIn("tableValues page 8207 8 1", text)
        self.assertIn("tableValues page 8216 1 256", text)
        self.assertIn("fun j => 8192 + 4096 * j)) 8192", text)
        self.assertIn("if 8192 ≤ i ∧ i < 12288", text)

    def test_alignment_and_full_pages(self):
        text = render("(t : roTable U8 @ x7 fixed 3) (u : roTable U32 @ x6 fixed 1024) "
                      "(v : U @ x3) returns U32 @ x1")
        # The two pages must avoid both text at 4096 and the stop address at 12288.
        self.assertIn("List.range 2", text)
        self.assertIn("tableValues page 16384 1 3", text)
        self.assertIn("tableValues page 16392 4 1024", text)
        self.assertIn("model xs7 xs6 128", text)
        self.assertIn("List (BitVec 32) → BitVec 64 → BitVec 32", text)

    def test_impossible_concrete_extent(self):
        with self.assertRaisesRegex(ValueError, "witness space"):
            render(f"(t : roTable U8 @ x0 fixed {2**48}) returns x0")
