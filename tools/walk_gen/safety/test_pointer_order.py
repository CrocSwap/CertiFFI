# SPDX-License-Identifier: Apache-2.0
"""Ordered end pointers with a copied read cursor and an advancing store."""
import re
import unittest

from ..compose_cases import compare, listing
from . import array_fold, map_fold
from .compose import compose
from .loop_stop import Guard
from .map_spec import Map, Operand
from .typed_spec import Interface


def loop(write, reverse_entry=False, reverse_latch=True):
    start = [compare(1, 0) if reverse_entry else compare(0, 1)]
    cursor = 0 if write else 3
    body = ([("strPost", 1, 8, cursor, 2)] if write else
            [("ldrPost", 1, 8, cursor, 4), ("addShift", 1, 0, 4, 0, 0, 0)])
    if not write:
        start.insert(0, ("orr", 1, 0, 0, 0, 31, cursor))
    entry = [] if write else [("movz", 1, 0, 0, 0)]
    empty = [] if write else [("movz", 1, 0, 0, 0), ("jump", -2)]
    body.append(compare(1, cursor) if reverse_latch else compare(cursor, 1))
    skip = len(entry) + len(body) + 2 + bool(empty)
    return [*start, ("condBranch", skip, 9 if reverse_entry else 2), *entry, *body,
            ("condBranch", -len(body), 8 if reverse_latch else 3), ("ret", 30), *empty]


def render(ops, write):
    args = {0: "dst", 1: "end", 2: "val"} if write else {0: "ptr", 1: "end"}
    p = compose(listing(*ops), inputs=args)
    if write:
        abi = Map((Operand(0, "wo", 64, 0), Operand(1, "scalar", 64, 2)), 1, True, False)
        return map_fold.emit_reduction(map_fold.analyze(p, abi), abi.lean_abi)
    return array_fold.emit(array_fold.analyze(p, Interface(0, 0, 1, end=True)))


class PointerOrder(unittest.TestCase):
    def test_each_comparison_uses_its_own_order(self):
        for write in (False, True):
            for entry in (False, True):
                for latch in (False, True):
                    with self.subTest(write=write, entry=entry, latch=latch):
                        src = render(loop(write, entry, latch), write)
                        self.assertEqual(src.count("Loop.cursorLe"), 4)
                        self.assertEqual(src.count("Loop.cmpHigher"), 2 * (entry + latch))
                        self.assertEqual(src.count("Loop.lsOfHigher"), 2 * entry)
                        self.assertEqual(src.count("Loop.cmpOrdered"), 4 - 2 * (entry + latch))
                        self.assertNotIn("FlagValue.moreThanOne", src)

    def test_reject_wrong_register_polarity_width_and_stride(self):
        for write in (False, True):
            ops = loop(write)
            j = len(ops) - (3 if write else 5)
            _, delta, _ = ops[j+1]
            r = 0 if write else 3
            mutations = [(j, compare(2, r)), (j, compare(r, 1)),
                         (j, ("subsShift", 0, 0, r, 0, 1, 31)),
                         (j+1, ("condBranch", delta, 9)),
                         (j+1, ("condBranch", delta, 12)),
                         (j+1, ("condBranch", delta, 3)),
                         (2 if write else 4, ("strPost", 1, 4, 0, 2) if write else
                          ("ldrPost", 1, 4, 3, 4))]
            for k, op in mutations:
                with self.subTest(write=write, k=k, op=op), self.assertRaises(ValueError):
                    render([*ops[:k], op, *ops[k+1:]], write)

    def test_stale_flags(self):
        ops = loop(True)
        ops[1] = ("condBranch", 5, 2)
        ops[4] = ("condBranch", -3, 8)
        ops.insert(4, ("subsImm", 1, 31, 2, 1, 0))
        with self.assertRaises(ValueError):
            render(ops, True)

    def test_order_premise_and_polarity_follow_the_machine_operands(self):
        """The cursor is below the end in the premise, whichever register CMP names first."""
        for write in (False, True):
            cursor = 0 if write else 3
            for entry in (False, True):
                for latch in (False, True):
                    with self.subTest(write=write, entry=entry, latch=latch):
                        src = render(loop(write, entry, latch), write)
                        premises = re.findall(r"have ordered : (\w+)\.g\[(\d+)\]\.toNat ≤ \1\.g\[(\d+)\]\.toNat", src)
                        self.assertEqual({(int(a), int(b)) for _, a, b in premises}, {(0, 1), (cursor, 1)})
                        # Rule arguments are rm then rn of the decoded comparison.
                        higher = {(int(a), int(b)) for a, b in re.findall(r"Loop\.cmpHigher \S+ (\d+) (\d+)", src)}
                        lower = {(int(a), int(b)) for a, b in re.findall(r"Loop\.cmpOrdered \S+ (\d+) (\d+)", src)}
                        self.assertEqual(higher, ({(0, 1)} if entry else set()) | ({(cursor, 1)} if latch else set()))
                        self.assertEqual(lower, (set() if entry else {(1, 0)}) | (set() if latch else {(1, cursor)}))
                        # LS and HS state equality, HI and LO its negation.
                        for rule, negated in (("Loop.lsOfHigher (Loop.cmpHigher", False),
                                              ("Loop.hsFlag (Loop.cmpOrdered", False),
                                              ("Loop.loFlag (Loop.cmpOrdered", True)):
                            for m in re.finditer(re.escape(rule) + r".*\n\s*change _ = (!?)\(", src):
                                self.assertEqual(m[1] == "!", negated, rule)
                        for m in re.finditer(r"have test := Loop\.cmpHigher.*\n\s*change _ = (!?)\(", src):
                            self.assertEqual(m[1], "!")

    def test_reversed_order_needs_an_end_pointer(self):
        """CMP count, index with HI stays outside every index-counted loop."""
        from . import add_fold, exit_fold
        from .add_fold import Arrays
        from .test_add_fold import build
        from .test_exit_fold import indexed
        from .loop_skeleton import Unsupported, discover
        message = "accepted only for an end pointer"
        abi = Arrays(0, 1, 2)
        ops = [("cbz", 1, 9, 2), ("movz", 1, 0, 0, 3),
               ("ldrReg", 0, 3, 3, 1, 0, 4), ("ldrReg", 0, 3, 3, 1, 1, 5),
               ("addShift", 0, 0, 5, 0, 4, 4), ("strReg", 0, 3, 3, 1, 0, 4),
               ("addImm", 1, 3, 3, 1, 0), ("subsShift", 1, 0, 3, 0, 2, 31),
               ("condBranch", -6, 1), ("ret", 30)]
        add_fold.analyze(build(ops, abi), abi)
        ops[7:9] = [("subsShift", 1, 0, 2, 0, 3, 31), ("condBranch", -6, 3)]
        add_fold.analyze(build(ops, abi), abi)
        ops[7:9] = [("subsShift", 1, 0, 3, 0, 2, 31), ("condBranch", -6, 8)]
        with self.assertRaisesRegex(ValueError, message):
            add_fold.analyze(build(ops, abi), abi)
        with self.assertRaisesRegex(ValueError, message):
            discover(listing(*indexed(latch=8)))
        counted = [("movz", 1, 0, 0, 3), ("subsShift", 1, 0, 3, 0, 1, 31), ("condBranch", 5, 9),
                   ("ldrReg", 1, 3, 3, 1, 0, 4), ("addImm", 1, 3, 3, 1, 0),
                   ("subsShift", 1, 0, 3, 0, 1, 31), ("condBranch", -3, 8), ("ret", 30)]
        with self.assertRaisesRegex(ValueError, message):
            discover(listing(*counted))
        counted[5:7] = [("subsShift", 1, 0, 1, 0, 3, 31), ("condBranch", -3, 3)]
        with self.assertRaisesRegex(ValueError, "wrong guard width or polarity"):
            discover(listing(*counted))
        counted[1:3] = [("subsShift", 1, 0, 1, 0, 3, 31), ("condBranch", 5, 2)]
        self.assertEqual(discover(listing(*counted)).kind, "count-up")

    def test_same_exit_at_low_span_boundary(self):
        for count in (0, 1, 2, 17, 2**52):
            end = 2**55
            p = end - 8 * count
            self.assertEqual(Guard(64, 3, True).first_false(p, 8, end), count)
            self.assertEqual(Guard(64, 8, True).first_false(p, 8, end, reverse=True), count)
