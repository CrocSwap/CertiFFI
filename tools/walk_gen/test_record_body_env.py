# SPDX-License-Identifier: Apache-2.0
from unittest import TestCase
from .record_body_env import emit_body_env


class BodyEnvTests(TestCase):
    def test_anchor(self):
        text = emit_body_env()
        for name in ("scalar", "field", "point", "linked", "spantblPtr"):
            self.assertIn("BodyEnv." + name + " ", text)
        self.assertIn("plan = Indexed.access index", text)
        self.assertIn("stores : StoreCoverage E P s", text)
        self.assertIn("memory : Mapped P s", text)
        self.assertEqual(text.count("(atSnap c.s₀ v)"), 2)
        self.assertIn("A.RecordedAttempted", text)
        self.assertIn("V.RecordedVerified", text)
        self.assertNotIn("stopAt", text)
