# SPDX-License-Identifier: Apache-2.0
from walk_gen.record_caller import tracked
from walk_gen.record_scalar_calls import ScalarCalls
from ec_descriptions import ATTEMPT
from ecdsa_descriptions import VERIFY


def scalar_sources(root, roots):
    result = {}
    common = ("invert", "multiply", "importAt", "zeroCall", "highCall")
    for spec, owner, modules, extra in (
        (ATTEMPT, "A", "AttemptScalar AttemptBytes AttemptTests AttemptNeg AttemptSelect AttemptOutput",
         ("addCall", "negateCall", "selectCall", "outputCall")),
        (VERIFY, "V", "VerifyScalar VerifyImports VerifyTests", ()),
    ):
        if spec.symbol in roots:
            sources = tracked(root, ("ECDSA."+m for m in modules.split()))
            result[spec.symbol] = ScalarCalls(sources, "ECDSA.Inner."+owner, common+extra)
    return result
