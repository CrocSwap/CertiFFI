# SPDX-License-Identifier: Apache-2.0
"""Schedule recorded callers from their loop shape and typed descriptions."""
from dataclasses import dataclass

from .function_entry import require
from .record_caller import Caller, emit_caller
from .record_children import Children, emit_children
from .record_direct import Direct, emit_direct
from .record_limb import Limb, emit_limbs
from .record_flow import Flow, emit_flow
from .record_nested import Nested, emit_nested
from .record_point_calls import PointCalls, emit_point_calls
from .record_snapshot import Snapshot, emit_snapshot
from .record_path import Path, emit_path


@dataclass(frozen=True)
class ScalarCalls:
    sources: dict[str, str]
    owner: str
    methods: tuple[str, ...]


_KINDS = (Path, Direct, Limb, PointCalls, ScalarCalls, Snapshot, Flow, Children, Caller, Nested)


def register(plans, roots, families, scope_families, providers, *, scope_callers=()):
    """A caller gets a scope even before its first adapter is supplied."""
    direct = set(scope_callers)
    require(direct <= plans.keys() and all(plans[s].calls and not plans[s].spec.loops
            and families.get(s) in scope_families for s in direct), "invalid direct caller")
    scoped = {s: {} for s in roots if plans[s].calls and (plans[s].spec.loops or s in direct)
              and families.get(s) in scope_families}
    for descriptions in providers:
        for symbol, spec in descriptions.items():
            require(symbol in scoped, f"unused recorded caller {symbol}")
            kind = type(spec)
            require(kind in _KINDS, f"unknown recorded adapter for {symbol}")
            require(kind not in scoped[symbol], f"duplicate {kind.__name__} for {symbol}")
            scoped[symbol][kind] = spec
    return scoped


def emit_registered(plan, rows, adapters, deck, plans, edges, *, emitters=None):
    """Select only scheduled adapters, preserving dependencies within a root."""
    dispatch = {
        Path: lambda spec: emit_path(plan, spec),
        Direct: lambda spec: emit_direct(plan, rows, spec),
        Limb: lambda spec: emit_limbs(plan, rows, spec, emitters=emitters, plans=plans),
        PointCalls: lambda spec: emit_point_calls(plan, rows, spec, plans),
        ScalarCalls: lambda spec: emitters.emit_scalar_calls(plan, plans, spec),
        Snapshot: lambda spec: emit_snapshot(plan, spec, rows),
        Flow: lambda spec: emit_flow(plan, spec, emitters=emitters, plans=plans, edges=edges, children=adapters.get(Children)),
        Children: lambda spec: emit_children(plan, rows, spec, plans=plans),
        Caller: lambda spec: emit_caller(plan, spec, deck=deck),
        Nested: lambda spec: emit_nested(plan, spec, deck=deck, plans=plans),
    }
    for kind in _KINDS:
        if kind in adapters:
            for suffix, code in dispatch[kind](adapters[kind]).items():
                # These providers discharge incoming sites. Limb and Flow also
                # produce ordinary modules, which retain the same definitions.
                site = (kind in (Direct, PointCalls, ScalarCalls, Snapshot, Caller, Nested)
                        or (kind is Limb and suffix == "LimbCalls")
                        or (kind is Flow and suffix in ("EntryGrant", "EntryReturn", "BodyBinding")))
                yield suffix, code, site
