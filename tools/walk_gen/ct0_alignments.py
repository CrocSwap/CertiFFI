# SPDX-License-Identifier: Apache-2.0
"""Shared exceptions to the natural alignment of ordinary Recorded rows."""
from .ct0_widths import width


def alignments(kernel) -> dict[tuple[str, int], int]:
    """Select byte alignment for inputs lacking a natural-alignment proof.

    Match by instruction form and address register. Check the expected count
    for each base. This permits site moves with the same count. Lean
    still checks the placement and NormalEvents for every such visit.
    """
    result = {}
    # SHA reads arbitrary block bytes and a constant stream with no independent
    # alignment grant. The scalar decoder accepts even packed signature slices.
    for symbol, tag, sf, base, count in (
        ("ct_sha256_compress", "ldrPost", 0, 1, 1),
        ("ct_sha256_compress", "ldrPost", 0, 16, 1),
        ("ct_sc_from_bytes", "ldp", 1, 1, 2),
    ):
        if symbol not in kernel.rows:
            continue
        sites = [i for i, row in enumerate(kernel.rows[symbol])
                 if row.tag == tag and row.fields[0] == sf and row.fields[-2] == base]
        if len(sites) != count:
            raise ValueError(f"{symbol}: expected {count} {tag} sites on X{base}, "
                             f"found {len(sites)}")
        for i in sites:
            result[symbol, i] = width(kernel.rows[symbol][i], 1)
    return result
