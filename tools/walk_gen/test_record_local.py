# SPDX-License-Identifier: Apache-2.0
from types import SimpleNamespace as Obj
import unittest
from unittest.mock import patch

from .record_children import _site
from .loop_bindings import Site
from .record_local import _ready


class LocalTests(unittest.TestCase):
    def setUp(self):
        self.bind = Obj(snap="t", pre="∀ t, A t", base="u", pointers=("h.ptr",), post="R t")
        self.plan = Obj(calls=((0,"ct_test"),), depth=96, spec=Obj(frame=64))
        self.spec = Obj(symbol="ct_test", buffers=[Obj(reg=0,size=32,align=8,active="True",
                                                      writable=False)],scalars=())

    @patch("walk_gen.record_local.pointers", return_value={0:(None,48)})
    def test_offset_and_entry(self, _):
        text = _ready(self.plan, (), 0, self.spec, self.bind, {})
        self.assertIn("c.sp + 16#64", text)
        self.assertIn("ctx.memory.walk ctx.sep snap.1", text)
        _, site = _site(Site(0, "ct_test", 1, None), [Obj(tag="bl", fields=(42,))], self.bind, "CtRoot")
        self.assertIn("(fun x => x = v')", site)

    @patch("walk_gen.record_local.pointers", return_value={0:(None,24)})
    def test_no_slot_below_sp(self, _):
        with self.assertRaises(ValueError):
            _ready(self.plan, (), 0, self.spec, self.bind, {})

    def test_budget_needs_aligned_reservation(self):
        from .record_window import windows
        with self.assertRaises(ValueError):
            windows(self.plan, Obj(reserve=16), "c")
        with self.assertRaises(ValueError):
            windows(self.plan, Obj(reserve=45), "c")
        text = windows(self.plan, Obj(reserve=64), "c")
        self.assertIn("p.stack.slice 2 96", text)
        self.assertIn("c.sp - 32#64", text)
        self.assertIn("Apart.outside full span (by decide) pos", text)

    @patch("walk_gen.record_window.emit_call", return_value=([], ["(sp : x)"], []))
    def test_require_all_pointer_locations(self, _):
        from .record_window import ready
        with self.assertRaises(ValueError):
            ready(self.plan, Obj(spec=self.spec,depth=0), (), 0, Obj(), self.bind, {})
