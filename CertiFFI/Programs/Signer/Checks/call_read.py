# SPDX-License-Identifier: Apache-2.0
"""Bind byte-input observations to the signer route context."""
from generate import PROGRAM
from walk_gen.safety.call_read import emit as emit_observation, fixture_residue


def emit(row, specs, *, interior=False):
    return emit_observation(row, specs, program=PROGRAM, context="CT0Route.Context", access="EnvelopePlan.access", interior=interior)
