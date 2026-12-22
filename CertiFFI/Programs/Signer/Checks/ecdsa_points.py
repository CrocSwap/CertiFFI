# SPDX-License-Identifier: Apache-2.0
from walk_gen.record_caller import tracked
from walk_gen.record_point_calls import PointCalls
from ec_descriptions import ATTEMPT
from ecdsa_descriptions import VERIFY


def point_sources(root, roots):
    result = {}
    for spec, owner, modules, calls in (
        (ATTEMPT, "A", "AttemptPoints AttemptBytes", "genCall affineCall serialize"),
        (VERIFY, "V", "VerifyPointCall VerifyOps VerifyBytes", "genCall affineCall multCall addCall serialize"),
    ):
        if spec.symbol in roots:
            sources = tracked(root, ("ECDSA."+m for m in modules.split()))
            result[spec.symbol] = PointCalls(sources, "ECDSA.Inner."+owner, tuple(calls.split()))
    return result
