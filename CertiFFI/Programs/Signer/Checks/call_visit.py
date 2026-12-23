# SPDX-License-Identifier: Apache-2.0
"""Select the registered child contracts for the signer call sites."""
from generate import PROGRAM
from field_descriptions import FIELD_CHAINS
from scalar_descriptions import SCALAR_LEAVES
from call_start import projections
from walk_gen.safety import call_visit
from walk_gen.safety.loop_child import LoopInterface


INTERFACE = LoopInterface(
    PROGRAM, "CT0Route.Context", "EnvelopePlan.access",
    (f"{PROGRAM.card}.PlacementFacts",),
    ("CertiFFI.Math.Limbs4 FE OSWitness.Machine",),
)


def leaf_mode(plan):
    return call_visit.leaf_mode(plan, SCALAR_LEAVES)


def emit(row, plans, specs, *, interior=False):
    return call_visit.emit(INTERFACE, row, plans, specs, groups=FIELD_CHAINS,
                           leaves=SCALAR_LEAVES, projections=projections, interior=interior)
