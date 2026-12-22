# SPDX-License-Identifier: Apache-2.0
"""Placement bindings for the verification body's tracked snapshot contracts."""
from ecdsa_snapshots import snapshots
from ecdsa_descriptions import VERIFY


def verify_sources(root, roots):
    return snapshots(root, roots, VERIFY, "Verify", "Frame Decode Setup Middle Xor Exit Finish Proof",
        scalar_users=("at10 at14 at19 at22 at28 at31 at35 at41 decode "
                      "join50 join54 join58 join78 middle finishBody body"),
        point_users="join44 join61 middle body", input_users="body",
        named=("xorRun",), aliases={"Verified":"c.s₀"}, forward={
            "(hk0 : v.g[0] = world.key)": ["at10"],
            "(hm1 : v.g[1] = world.msg)": ["at41"],
            "(hp2 : v.g[2] = world.sp + 5#64)": ["at19","at28"],
        }, binders={
            "decode": "(hk0 : v.g[0] = world.key) (hm1 : v.g[1] = world.msg) (hp2 : v.g[2] = world.sp + 5#64)",
            "xorRun": "(frameSpan : SpanAt P t.sp 496 16)",
            "epilogue": "(frameSpan : SpanAt P t.sp 496 16)",
        }, arguments={
            **{("at"+str(i), test): (f"(by rw [h.dst]; exact (budgetSpan world.stores (h.live.stack m.acc)).subspan {off} (by decide) rfl (by decide) (by decide))",)
               for i, test, off in ((14,"zeroCall",400),(22,"zeroCall",336),(31,"zeroCall",304),(35,"highCall",304))},
            ("finishBody","zeroCall"): ("(by rw [dst]; exact (budgetSpan world.stores stack).subspan 304 (by decide) rfl (by decide) (by decide))",),
            ("body","decode"): ("(args.key.trans hk) (args.msg.trans hm) (by rw [args.ptr,hsp])",),
            ("at10","importAt"): ("(by rw [h.src,hk0]; exact world.spanKey)",),
            ("at19","importAt"): ("(by rw [h.src,hp2]; exact world.frame.subspan 5 (by decide) rfl (by decide) (by decide))",),
            ("at28","importAt"): ("(by rw [h.src,hp2,BitVec.add_assoc]; exact world.frame.subspan 37 (by decide) rfl (by decide) (by decide))",),
            ("at41","importAt"): ("(by rw [h.src,hm1]; exact world.spanMsg)",),
            ("join78","importAt"): ("(by rw [src]; exact (budgetSpan world.stores stack).subspan 8 (by decide) rfl (by decide) (by decide))",),
            ("xorStep","xorRun"): ("(frameSpan := budgetSpan world.stores stack)",),
            ("finishBody","epilogue"): ("(by rw [sp]; exact budgetSpan world.stores stack)",),
        }, extras={20:"(frame := frameSpan)"}, pairs={19:("t","fp",432,"frameSpan")})
