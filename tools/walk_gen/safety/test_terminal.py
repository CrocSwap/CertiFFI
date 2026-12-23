# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
import unittest

from ..encodings import decode
from .terminal import emit_exit


def rows(*words):
    return tuple(decode("fixture", i, word) for i, word in enumerate(words))


class TerminalTests(unittest.TestCase):
    def setUp(self):
        self.args = dict(out="out", run="prefix.run", cursor="cur", snap="view",
                         log="trace", saved="keeps 30 (by decide) (by decide)",
                         post="fun dst h => done dst h", cost="by omega")

    def test_multiple_exits_and_padding(self):
        code = rows(0xb4000040, 0xd65f03c0, 0xd65f03c0, 0xaa0003e0)
        for i in (1, 2):
            text = emit_exit(code, i, loaded="layout img", **self.args)
            self.assertIn(f"Finish.atRet (i := {i}) (out := out)", text)
            self.assertIn("(layout img) (good) (det) (by decide +kernel)", text)
            self.assertIn("(prefix.run) (cur) (view) (trace) (low) (lr)", text)
            self.assertIn("(keeps 30 (by decide) (by decide))", text)
            self.assertIn("(fun dst h => done dst h) (by omega)", text)

    def test_entry_return(self):
        code = rows(0xd65f03c0)
        params = dict(self.args, cost="rfl", out="initial s")
        self.assertIn("(i := 0) (out := initial s)", emit_exit(code, 0, **params))

    def test_bad_indices(self):
        for i in (-1, 1, False, None):
            with self.assertRaisesRegex(ValueError, "missing return site"):
                emit_exit(rows(0xd65f03c0), i, **self.args)

    def test_ret_operand(self):
        for word in (0xd65f03a0, 0xd65f03e0, 0xaa0003e0, 0x94000002):
            with self.assertRaisesRegex(ValueError, "expected RET X30"):
                emit_exit(rows(word), 0, **self.args)

    def test_reject_stale_exit(self):
        ret, = rows(0xd65f03c0)
        for bad in (replace(ret, word=0xd65f03a0), replace(ret, fields=(1,)),
                    replace(ret, targets=(1,)), replace(ret, flow="next")):
            with self.assertRaisesRegex(ValueError, "decoded row mismatch"):
                emit_exit([bad], 0, **self.args)
