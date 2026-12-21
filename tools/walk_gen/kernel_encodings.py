# SPDX-License-Identifier: Apache-2.0
"""Extended AArch64 encoding table for CT kernel narrow-DIT + publicConst + envelope forms (D2907 Stage B)."""

from .encodings import (
    IMM,
    MASK,
    PAIR,
    RA,
    RD,
    RM,
    RN,
    RT,
    RULES,
    SF,
    SHIFT,
    UNSCALED,
    WIDE,
    compile_encodings,
)

# Additive rules beyond the 36 Signer RULES in encodings.py.
# Field order matches IsaWitness.Forms.Impl.Forms.*.Fields constructors in v0.15.
KERNEL_RULES = (
    ("addsShift", 0x2B000000, SHIFT),
    ("addsImm", 0x31000000, IMM),
    ("adc", 0x1A000000, [SF, RM, RN, RD]),
    ("adcs", 0x3A000000, [SF, RM, RN, RD]),
    ("sbc", 0x5A000000, [SF, RM, RN, RD]),
    ("sbcs", 0x7A000000, [SF, RM, RN, RD]),
    ("madd", 0x1B000000, [SF, RM, RA, RN, RD]),
    ("umulh", 0x9BC07C00, [RM, RN, RD]),
    ("sbfm", 0x13 << 24, MASK),
    ("bfm", 0x33000000, MASK),
    ("extr", 0x138 << 20, [SF, (22, 1), RM, (10, 6), RN, RD]),
    ("csel", 0x1A800000, [SF, RM, (12, 4), RN, RD]),
    ("csinv", 0x5A800000, [SF, RM, (12, 4), RN, RD]),
    ("csneg", 0x5A800400, [SF, RM, (12, 4), RN, RD]),
    ("eorShift", 0x4A000000, SHIFT),
    ("eorImm", 0x52000000, MASK),
    ("orrImm", 0x32000000, MASK),
    ("andsShift", 0x6A000000, SHIFT),
    ("rev", 0x5AC00800, [SF, (10, 1), RN, RD]),
    ("rbit", 0x5AC00000, [SF, RN, RD]),
    ("lslv", 0x1AC02000, [SF, RM, RN, RD]),
    ("lsrv", 0x1AC02400, [SF, RM, RN, RD]),
    ("asrv", 0x1AC02800, [SF, RM, RN, RD]),
    ("rorv", 0x1AC02C00, [SF, RM, RN, RD]),
    ("movk", 0x72800000, WIDE),
    ("movn", 0x128 << 20, WIDE),
    ("ldrPost", 0xB8400400, UNSCALED),
    ("strPost", 0xB8000400, UNSCALED),
    ("ldur", 0xB8400000, UNSCALED),
    ("stur", 0xB8000000, UNSCALED),
    ("stpPost", 0x28800000, PAIR),
    ("ldpPre", 0x29C00000, PAIR),
    ("msr", 0xD5100000, [(19, 1), (16, 3), (12, 4), (8, 4), (5, 3), RT]),
    ("msrImm", 0xD500401F, [(16, 3), (8, 4), (5, 3)]),
    ("sb", 0xD50330FF, []),
)

ALL_RULES = RULES + KERNEL_RULES
ALL_ENCODINGS = compile_encodings(ALL_RULES)
