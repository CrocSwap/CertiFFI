# SPDX-License-Identifier: Apache-2.0
"""Validate the writable view against the composed program, with renamed registers."""
from dataclasses import replace
import unittest

from ..compose_cases import copy, fill, listing
from .compose import compose, ENCODINGS
from .loop_skeleton import Unsupported
from .write_fold import Destination, analyze, emit, emit_reduction


def program(ops, length):
    return compose(listing(*ops, encodings=ENCODINGS), count_reg=length)


class WriteTests(unittest.TestCase):
    def test_masked_countdown(self):
        for dst, value, count in [(0, 1, 2), (6, 7, 5)]:
            ops = [("andImm", 0, 0, 0, 7, value, value),
                   ("cbz", 1, 4, count), ("subImm", 1, count, count, 1, 0),
                   ("strbReg", count, 3, 0, dst, value),
                   ("cbnz", 1, -2, count), ("ret", 30)]
            abi = Destination(dst, value, count, True)
            plan = analyze(program(ops, count), abi)
            self.assertTrue(plan.direct)
            text = emit(plan, "Check")
            self.assertIn("StoreLoop.ByteOutput.fill", text)
            self.assertIn("(!cbzIsZero", text)
            self.assertIn("rw [remain2] at eq2", text)
            overwritten = [("movz", 1, 0, 0, value), *ops]
            with self.assertRaisesRegex(Unsupported, "fill byte lost"):
                analyze(program(overwritten, count), abi)
            for mask in (6, 8):
                mutated = [("andImm", 0, 0, 0, mask, value, value), *ops[1:]]
                with self.assertRaisesRegex(Unsupported, "fill byte lost"):
                    analyze(program(mutated, count), abi)
            with self.assertRaises(Unsupported):
                analyze(program(ops, count), Destination(dst, value, count))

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

    def test_image_keeps_shape_and_frame(self):
        for ops, abi, arg, relation, equation in [
            (copy(src=1, dst=0, n=2), Destination(0, 1, 2),
             ".ro 8 1 (.length 2)", ".disjoint 0 1", "src = f src.length src"),
            (fill(dst=0, n=2, x=1), Destination(0, 1, 2, True),
             ".scalar 8 1", ".single", "List.replicate n b = f n b"),
        ]:
            p = compose(listing(*ops, encodings=ENCODINGS), count_reg=2,
                        inputs={0: "dst", 1: "arg", 2: "n"})
            plan = analyze(p, abi)
            shape = f"⟨[.wo 8 0 (.length 2), {arg}], .ptr 0 0, {relation}, 0⟩"
            proof = emit_reduction(plan, shape)
            for part in [equation, "shape = abi", "StoreLoop.ByteOutput", "WriteNormalOK",
                         "ByteLoop.Same s g", "Recorded plan E", "g[0] = ByteLoop.dest s",
                         "obtain ⟨dst, hRun, hLog, hRet, hDone⟩",
                         "exact ⟨dst, hRun, hLog, hRet, ByteLoop.Done.output hDone",
                         "Loaded img plan E", "path0.finish"]:
                self.assertIn(part, proof)
            self.assertEqual("Versions.Apart" in proof, not abi.constant)
            self.assertNotIn("def listing", proof)
            self.assertNotIn("img : BitVec 64", proof)
            for bad in [shape.replace(".wo", ".ro"), shape.replace(".ptr 0 0", ".ptr 0 1"),
                        shape.replace(".length 2", ".length 3", 1),
                        shape.replace(relation, ".overlap 0 1")]:
                with self.assertRaisesRegex(Unsupported, "shape disagrees"):
                    emit_reduction(plan, bad)
            with self.assertRaisesRegex(Unsupported, "stale byte loop"):
                emit_reduction(replace(plan, cursor=15), shape)
