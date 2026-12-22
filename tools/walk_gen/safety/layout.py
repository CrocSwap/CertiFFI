# SPDX-License-Identifier: Apache-2.0
"""Infer candidate page equations for decoded adjacent ADRP and ADD pairs."""
from ..encodings import decode, signed
from .transfer import Expr


def pages(rows, va, roots):
    """Return word-indexed page expressions for Transfer.trace.

    va and roots are loaded addresses in the same placement. A named object
    must start at the resolved byte, not merely on the same page. Unmatched
    shapes retain opaque provenance and require a separate proof.
    """
    limit = 1 << 55
    if type(va) is not int or va % 4 or va < 0 or va + 4*len(rows) > limit:
        raise ValueError("invalid loaded listing range")
    targets = {}
    for root, addr in roots.items():
        if type(root) is not int or root < 32 or type(addr) is not int or not 0 <= addr < limit:
            raise ValueError("invalid layout root")
        if addr in targets:
            raise ValueError("ambiguous layout root")
        targets[addr] = root
    result = {}
    for i, (page, add) in enumerate(zip(rows, rows[1:])):
        if page.tag != "adrp" or add.tag != "addImm":
            continue
        for j, row in ((i, page), (i+1, add)):
            actual = decode("layout", j, row.word)
            if (actual.tag, actual.fields) != (row.tag, row.fields):
                raise ValueError(f"decoded operand mismatch at word {j}")
        lo, hi, reg = page.fields
        sf, rd, rn, off, shift = add.fields
        if reg == 31 or (sf, rd, rn, shift) != (1, reg, reg, 0):
            continue
        origin = ((va + 4*i) & ~4095) + (signed((hi << 2) | lo, 21) << 12)
        if origin + off in targets:
            result[i] = Expr(targets[origin + off], -off)
    return result
