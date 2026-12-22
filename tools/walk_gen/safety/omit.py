# SPDX-License-Identifier: Apache-2.0
"""Placement proofs for direct-call subtrees on a restricted access plan."""
from .layout import footprint


def descendants(functions, required, edges):
    """Follow every direct call below each required site, including shared children.

    The root may be a prefix. Recheck the complete BL inventory of each
    descendant, since dropping an interior edge could hide a placement gap.
    """
    required = set(required)
    footprint(functions, required, edges)
    children = {}
    result = {}
    for site in sorted(required):
        caller, word = site
        resume = functions[caller]["va"] + 4 * (word + 1)
        pending = [edges[site]]
        seen = set()
        while pending:
            child = pending.pop()
            if child in seen:
                continue
            seen.add(child)
            f = functions[child]
            start, code = f["va"], f["words"]
            stop = start + 4 * len(code)
            if not code or start < 0 or start % 4 or stop > 2**55:
                raise ValueError(f"{caller}/{word}: invalid listing {child}")
            if start <= resume < stop:
                raise ValueError(f"{caller}/{word}: resume inside listing {child}")
            if child not in children:
                sites = {(child, i) for i, w in enumerate(code) if w >> 26 == 0x25}
                missing = sites - required
                if missing:
                    raise ValueError(f"{caller}/{word}: missing descendant calls {sorted(missing)}")
                children[child] = sorted({edges[k] for k in sites})
            pending.extend(children[child])
        result[site] = tuple(sorted(seen))
    return result


def emit_omit(caller, word, child, *, args, plan, env, pc, base, text, width, placement):
    """Use the supplied placement, which can itself be on a masked plan."""
    resume = f"(({pc}) + 4#64)"
    return f"""theorem omit{caller}_{word}_{child} {args} :
    Placed (CertiFFI.Card.Entry.omitPC ({plan}) {resume}) ({env})
      ({base}) {text} ({width}) :=
  ({placement}).omit {resume} (by decide +kernel)
"""
