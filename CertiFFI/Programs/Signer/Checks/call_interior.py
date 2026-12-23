# SPDX-License-Identifier: Apache-2.0
"""Bind ordinary successor proofs to the signer route context."""
from generate import PROGRAM
from walk_gen.safety.call_interior import emit as emit_segment, residuals, static_arguments


def emit(c, data, row, child, *, regs, index, counted):
    return emit_segment(c, data, row, child, program=PROGRAM, context="CT0Route.Context", access="EnvelopePlan.access",
                        regs=regs, index=index, counted=counted)
