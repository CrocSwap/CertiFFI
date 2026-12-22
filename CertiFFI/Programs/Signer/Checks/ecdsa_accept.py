# SPDX-License-Identifier: Apache-2.0
from walk_gen.record_caller import tracked
from walk_gen.record_path import Path
from ecdsa_descriptions import INNER


def accept_sources(root, roots):
    if INNER.symbol not in roots:
        return {}
    modules = ("Callees", "MaskLoop", "MaskResult", "Verify", "VerifyPre")
    sources = tracked(root, ["ECDSA." + m for m in modules])
    return {INNER.symbol: Path(sources, ("VerifyCall", "AttemptCall"), {
        "copy": ("init.g[22] 65 1", ""),
        "result": ("t.g[22] 65 1", "by rw [h22]; exact window"),
        "verify": ("(t.sp + 5#64) 65 1", "by rw [src]; exact window"),
        "accepted": ("c.sp 288 16", "by rw [h.sp]; exact window.subspan 5 (by decide) rfl (by decide) (by decide)"),
    }, {12: ("j.val", "64", "h.src")})}
