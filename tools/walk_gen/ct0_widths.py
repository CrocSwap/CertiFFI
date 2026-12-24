# SPDX-License-Identifier: Apache-2.0
"""Choose the alignment field of a shared Recorded access plan.

The result is an obligation for each visit. It neither establishes the
alignment at a call site nor replaces the Lean instruction and event checks.
"""

from .encodings import Row


# Keep the placeholder explicit. New memory and system forms must not fall
# through to a register row. The joint deck also has cbz and jump rows.
_NO_DATA = frozenset("""
    adc adcs addImm addsImm addsExtend addShift addsShift adrp andImm andShift andsShift bicsShift
    bfm bic bl cbz condBranch csel csinc csinv eorImm eorShift extr jump lsrv
    madd movk movn movz orn orr orrImm ret rev sbc sbcs sbfm subImm subsImm
    subShift subsShift ubfm umulh
""".split())


def width(row: Row, alignment: int | None = None) -> int:
    """Return plan alignment in bytes, using natural alignment by default.

    Only X offset LDP and W scalar reads may select a weaker guarantee.
    Those sites require NormalEvents. W LDP uses 8 with separate arithmetic
    headroom. W STP uses LaneEvents at 4 even at an eight-aligned address.
    """
    tag = row.tag
    if tag in _NO_DATA:
        allowed = (8,)
    elif tag in ("ldrbU", "strbU", "ldrbPost", "strbPost"):
        allowed = (1,)
    elif tag in ("ldrhPost", "ldrsbPost", "ldrshPost", "ldrswPost"):
        allowed = ({"ldrsbPost": 1, "ldrswPost": 4}.get(tag, 2),)
    elif tag == "ldp":
        allowed = (8, 4, 1) if row.fields[0] else (8,)
    elif tag in ("ldrU", "ldrPost", "ldur"):
        allowed = (8,) if row.fields[0] else (4, 1)
    elif tag in ("stp", "strU", "strPost"):
        allowed = (8,) if row.fields[0] else (4,)
    elif tag in ("ldpPost", "stpPre", "stpPost") and row.fields[0]:
        allowed = (8,)
    else:
        raise ValueError(f"unsupported recorded form {tag} at {row.word:#010x}")

    if alignment is None:
        return allowed[0]
    if type(alignment) is not int or alignment not in allowed:
        raise ValueError(f"{tag} at {row.word:#010x}: unsupported alignment "
                         f"{alignment!r}, expected one of {allowed}")
    return alignment
