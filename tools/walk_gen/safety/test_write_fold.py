# SPDX-License-Identifier: Apache-2.0
"""Validate the writable view against the composed program, with renamed registers."""
from dataclasses import replace
import unittest

from ..compose_cases import copy, fill, listing
from .compose import compose, ENCODINGS
from .loop_skeleton import Unsupported
from .write_fold import Destination, analyze, emit


def program(ops, length):
    return compose(listing(*ops, encodings=ENCODINGS), count_reg=length)


class WriteTests(unittest.TestCase):
    def test_projections(self):
        # Move the store ahead of the flag update without changing the loop.
        reordered = copy()
        reordered[3], reordered[4] = reordered[4], reordered[3]
        for ops, abi in [(copy(), Destination(7, 6, 3)),
                         (reordered, Destination(7, 6, 3)),
                         (copy(True), Destination(7, 6, 3)),
                         (fill(), Destination(4, 3, 7, True))]:
            p = program(ops, abi.length)
            text = emit(analyze(p, abi), "Check")
            self.assertIn("Loop.joinReturn", text)
            self.assertIn("Versions.Effect", text)
            for i, path in enumerate(p.paths):
                lemma = "finish" if path.returns else "body"
                self.assertIn(f"path{i}.{lemma} l good det", text)

    def test_wrong_store_value(self):
        for ops, abi in [(copy(), Destination(7, 6, 3)),
                         (copy(True), Destination(7, 6, 3)),
                         (fill(), Destination(4, 3, 7, True))]:
            store = next(i for i, op in enumerate(ops) if op[0].startswith("str"))
            ops[store] = (*ops[store][:-1], abi.target)
            with self.assertRaisesRegex(Unsupported, "wrong store value"):
                analyze(program(ops, abi.length), abi)

    def test_discarded_or_narrow_move(self):
        for moves in ([("orr", 1, 0, 13, 0, 31, 31), ("orr", 1, 0, 31, 0, 31, 10)],
                      [("orr", 0, 0, 13, 0, 31, 10)]):
            ops = copy()
            ops[0] = ("cbz", 1, 6 + len(moves), 3)
            ops[4] = ("strbPost", 1, 11, 10)
            ops[5] = ("condBranch", -3 - len(moves), 1)
            ops[3:3] = moves
            with self.assertRaisesRegex(Unsupported, "wrong store value"):
                analyze(program(ops, 3), Destination(7, 6, 3))

    def test_wrong_view(self):
        p = program(copy(), 3)
        for a in (Destination(7, 6, 3, True), Destination(6, 7, 3), Destination(7, 7, 3)):
            with self.assertRaises(Unsupported):
                analyze(p, a)
        with self.assertRaises(Unsupported):
            analyze(replace(p, windows={}), Destination(7, 6, 3))
