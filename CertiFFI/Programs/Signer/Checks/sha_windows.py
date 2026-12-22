# SPDX-License-Identifier: Apache-2.0
"""Compression access bindings for the existing SHA.Region invariants."""
from walk_gen.region_windows import Binding, View, Window

WINDOWS = {
    "frame": Window("c.stack", 304, 16, True),
    "state": Window("c.dst", 32, 8),
    "input": Window("c.src", 64, 1),
    "table": Window("c.ptr", 256, 1),
}
_SP = "show sp = c.stack from h.1.sp"
_DST = View("state", ("show g[0] = c.dst from h.1.dst",))
_STACK = View("frame", (_SP,))
_T = "⟨g,sp,fl,V⟩"
BINDINGS = {
    0: Binding({31: View("frame", ("Frame.allocated", "Call.stack"))}, "", initial=True),
    1: Binding({1: View("input", ("Input.source", "show g[1] = _ from h.2.src"), "i.val", 4),
                8: View("frame", ("Input.target", "show g[8] = _ from h.2.dst", _SP), "i.val", 4)},
               "(inputLE c.msg i)", f"{{i : Fin 16}} (h : Loading c i.val {_T})"),
    2: Binding({31: _STACK}, "(scheduleView c.msg 0)", f"(h : Loading c 16 {_T})"),
    3: Binding({11: View("frame", ("add64", "LogicalShift.Orr.operands", "show g[9] = _ from h.2.off",
                                  "show g[10] = sp from h.2.start", _SP), "n", 4, 64)},
               " ".join(f"(scheduleView c.msg (n+{j}))" for j in (1, 14, 9)),
               f"{{n : Nat}} (hn : n < 48) (h : ExpandingWords c n {_T})"),
    4: Binding({0: _DST}, " ".join(f"(lanes c.state).{x}" for x in "abcdefgh"),
               f"(h : ExpandingWords c 48 {_T})"),
    5: Binding({16: View("table", ("show g[16] = _ from h.2.table",), "n", 4),
                17: View("frame", ("show g[17] = _ from h.2.schedule", _SP), "n", 4)},
               "(c.keys n) (scheduleView c.msg n)", f"{{n : Nat}} (hn : n < 64) (h : Running c n {_T})"),
    6: Binding({0: _DST, 31: _STACK}, " ".join(f"c.init.g[{i}]" for i in (20, 19, 22, 21, 29, 23)),
               f"(h : Finished c {_T})"),
}
