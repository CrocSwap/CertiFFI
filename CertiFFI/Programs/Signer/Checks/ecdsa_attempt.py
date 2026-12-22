# SPDX-License-Identifier: Apache-2.0
"""Bindings for the recorded signing attempt up to its RET."""
from ecdsa_snapshots import snapshots
from ec_descriptions import ATTEMPT


def _slice(reg, stack, off):
    return (f"(by rw [{reg}]; exact (budgetSpan world.stores ({stack})).subspan {off} "
            "(m := 32) (d := 8) (by decide) rfl (by decide) (by decide))")


def attempt_sources(root, roots):
    return snapshots(root, roots, ATTEMPT, "Attempt",
        "Frame Decode Checks PointStage Args Carry Sign Low Joined Mask Exit Serialize Tail Run",
        extra_scalars="addCall negateCall selectCall outputCall",
        scalar_users=("importSlot decode checks pointStage throughPoint checkR sumStage signStage checkS "
                      "lowStage from51 withPoint arithmetic throughLow serializeBoth tailJoin tailRun "
                      "finishAttempt attemptRun"),
        point_users="pointStage throughPoint throughLow attemptRun",
        input_users="decode throughPoint throughLow attemptRun",
        binders={
            "importSlot": "(srcSpan : SpanAt P t.g[1] 32 1)",
            "checks": "(acc : AttemptAccess E s v)",
            "checkS": "(acc : AttemptAccess E s v)",
            "serializeBoth": "(srcSpan : SpanAt P t.g[1] 32 8) (nextSpan : SpanAt P (t.sp + 232#64) 32 8)",
            "exitRun": "(frameSpan : SpanAt P t.sp 496 16)",
        }, arguments={
            ("importSlot","importAt"): ("srcSpan",),
            ("decode","importSlot"): (
                "(by rw [p0,args.key,hk]; exact world.spanKey)",
                "(by rw [nt,args.src,hsp]; exact world.frame.subspan 72 (by decide) rfl (by decide) (by decide))",
                "(by rw [mz,args.msg,hm]; exact world.spanMsg)"),
            ("pointStage","importSlot"): (
                "(by rw [p3]; exact (budgetSpan world.stores (co.frame.toLive.stack acc)).subspan 0 (by decide) rfl (by decide) (by decide))",),
            ("throughPoint","checks"): ("access",),
            ("from51","checkS"): ("acc",),
            ("checks","zeroCall"): (_slice("p1","(h.frame.step e1).toLive.stack acc",360),
                                    _slice("p3","(fb.step e3).toLive.stack acc",296)),
            ("checkR","zeroCall"): (_slice("p1","(h.frame.step e1.toStep).toLive.stack acc",264),),
            ("checkS","zeroCall"): (_slice("p1","cx.frame.toLive.stack acc",232),),
            ("checkS","highCall"): (_slice("p2","cz.frame.toLive.stack acc",232),),
            ("tailJoin","serializeBoth"): (_slice("q","stack",264)+" "+_slice("sp","stack",232),),
            ("serializeBoth","outputCall"): ("srcSpan", "(by rw [q,ea.sp]; exact nextSpan)"),
            ("tailJoin","exitRun"): ("(by rw [sz]; exact budgetSpan world.stores stack)",),
        }, extras={9: "(frame := budgetSpan world.stores stack)",
                   18: "(frame := budgetSpan world.stores stack)", 20: "(frame := frameSpan)"},
        pairs={18: ("t","h.fp",400,"budgetSpan world.stores stack")})
