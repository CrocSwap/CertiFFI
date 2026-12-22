# SPDX-License-Identifier: Apache-2.0
from types import SimpleNamespace as Struct
from unittest import TestCase

from .record_point_mult import body


class MultTests(TestCase):
    def test_parent_site(self):
        child = Struct(spec=Struct(symbol="mul"))
        with self.assertRaisesRegex(ValueError, "not a multiplication site"):
            body(Struct(calls=[(3, "different")]), child, 3, "")

    def test_require_original_call(self):
        child = Struct(spec=Struct(symbol="mul", buffers=[Struct(reg=i) for i in range(3)]), depth=64)
        parent = Struct(calls=[(3, "mul")], spec=Struct(frame=496))
        with self.assertRaisesRegex(ValueError, "expected linked"):
            body(parent, child, 3, "  intro z st atZ")
