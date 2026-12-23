# SPDX-License-Identifier: Apache-2.0
"""Check the path contracts for synthetic loops using the shared emitter."""
from dataclasses import replace
from types import SimpleNamespace
import unittest

from ..compose_cases import compare_bytes, copy, fill, listing, pointer_fold, rotated, split
from .certification import plan
from .typed_spec import Interface
from .compose import compose, ENCODINGS, Gap
from .test_compose import check_paths


class LoopPaths(unittest.TestCase):
    def test_endpoint_is_an_address(self):
        # Deliberately put the bound register in the load address. Planning
        # must expose that term to the consumer, even on a mismatched ABI.
        fn = SimpleNamespace(rows=listing(*pointer_fold(src=7, limit=5)))
        endpoint = plan(fn, Interface(5, 8, 7, end=True)).windows[4]
        self.assertEqual((endpoint.terms, endpoint.count_scale), (((7, 1),), 0))
        counted = plan(fn, Interface(5, 8, 7)).windows[4]
        self.assertEqual((counted.terms, counted.count_scale), ((), 1))

    def test_paths(self):
        byte = [("skip", (0, 6)), ("enter", (0, 1)),
                ("back", (2, 3, 4, 5)), ("exit", (2, 3, 4, 5, 6))]
        cases = [
            (copy(), 2, byte), (fill(), 2, byte),
            (copy(True), 2, [("skip", (0, 7)), ("enter", (0, 1)),
                             ("back", (2, 3, 4, 5, 6)), ("exit", (2, 3, 4, 5, 6, 7))]),
            (pointer_fold(), 4, [("skip", (0, 1, 2, 3, 8)), ("enter", (0, 1, 2, 3)),
                                 ("back", (4, 5, 6, 7)), ("exit", (4, 5, 6, 7, 8))]),
            (split(), 3, [("skip", (0, 1, 9, 10, 11)), ("enter", (0, 1, 2)),
                          ("back", (3, 4, 5, 6)), ("exit", (3, 4, 5, 6, 7, 8))]),
            (compare_bytes(), 1, [("skip", (0, 7, 8, 9)), ("enter", (0,)),
                                  ("exit", (1, 2, 3, 4, 8, 9)), ("back", (1, 2, 3, 4, 5, 6)),
                                  ("exit", (1, 2, 3, 4, 5, 6, 7, 8, 9))]),
            (rotated(), 5, [("skip", (0, 9)), ("enter", (0, 1)),
                            ("back", (5, 6, 2, 3, 4)), ("exit", (5, 6, 2, 3, 4, 9)),
                            ("back", (5, 6, 7, 8, 2, 3, 4)), ("exit", (5, 6, 7, 8, 2, 3, 4, 9))]),
        ]
        for ops, head, expected in cases:
            with self.subTest(ops=ops):
                rows = listing(*ops, encodings=ENCODINGS)
                check_paths(self, rows, head, expected)
                for i, row in enumerate(rows):
                    stale = rows.copy()
                    stale[i] = replace(row, word=row.word ^ 1)
                    with self.assertRaises(Gap, msg=f'stale word {i}'):
                        compose(stale)
