# SPDX-License-Identifier: Apache-2.0
"""Snapshot sources and frame equalities for the inner signing loop."""
from walk_gen.record_caller import tracked
from walk_gen.record_assembly import Assembly
from walk_gen.record_flow import Flow
from walk_gen.record_body_binding import BodyBinding, BodyBindings
from ec_descriptions import ATTEMPT
from ecdsa_descriptions import ENVELOPE, INNER, VERIFY


def flow_sources(root, roots):
    if INNER.symbol not in roots:
        return {}
    modules = ("ECDSA.Zero", "ECDSA.Retry", "ECDSA.Return", "ECDSA.Prefix", "ECDSA.AttemptPre")
    sources = tracked(root, ("ECDSA.NextPost", "ECDSA.InnerContract"))
    assembly = Assembly(sources, ("loop", "keyTest", "contract", "returns"), {
        "ctx": ("attempt", "Key.prologue", "Key.check", "Key.branch"),
        "ctx frame": ("rounds", "accepted", "resume"),
        "ctx children": ("generate", "Key.decodeCall", "Key.zeroCall", "Key.seedRound", "keyTest"),
        "ctx frame children": ("loop", "contract", "returns"),
    }, "ChildRuns plan E P base scalar c tab", "{scalar : BitVec 64}",
       ("retryRegion pr.image a p pr.next pr.links bodies", "loop pr.image a pr.next bodies"))
    projections = ("ECDSA.AttemptBody", "ECDSA.AttemptEntry", "ECDSA.VerifyKey", "ECDSA.VerifyEntry")
    bodies = BodyBindings(tracked(root, projections), (
        BodyBinding(ATTEMPT.symbol, "attempt", "attemptRun", "entryAttempt"),
        BodyBinding(VERIFY.symbol, "verifyKey", "body", "entryVerify"),
    ), "entryBodies")
    return {INNER.symbol: Flow(tracked(root, modules), {7: "h.sp", 13: "h.sp"}, "c.sp",
                               (("Accept", "AttemptCall"),), assembly,
                               tracked(root, ("ECDSA.Bodies",)),
                               entry=(ENVELOPE.symbol, ("key", "msg", "aux", "constants")), bodies=bodies)}
