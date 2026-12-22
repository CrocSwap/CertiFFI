# SPDX-License-Identifier: Apache-2.0
"""Recording arguments shared by the two pre-return signing bodies."""
from generate import PROGRAM
from walk_gen.function_entry import _camel_name
from walk_gen.record_body_binding import body_grants
from walk_gen.record_caller import tracked
from walk_gen.record_snapshot import Snapshot
from ecdsa_points import point_sources


def snapshots(root, roots, spec, prefix, modules, *, scalar_users, point_users,
              input_users, extra_scalars="", forward=None, **kwargs):
    """Use the same point methods, linked bases and input grants as the entry."""
    if spec.symbol not in roots:
        return {}
    name = _camel_name(spec.symbol)
    sources = tracked(root, ["ECDSA.Prologue", *("ECDSA."+prefix+m for m in modules.split())])
    scalar = "importAt zeroCall highCall invert multiply".split() + extra_scalars.split()
    points = point_sources(root, [spec.symbol])[spec.symbol].methods
    imports = tuple(PROGRAM.card+".Standalone."+m for m in ("BodyEnv",name+"ScalarCalls",name+"PointCalls"))
    grants = body_grants(scalar + scalar_users.split(), ["genCall", *point_users.split()], input_users.split())
    return {spec.symbol: Snapshot(sources, imports+(PROGRAM.card+".NestedWindows",),
                                  external=tuple(scalar)+points, forward=grants | (forward or {}), **kwargs)}
