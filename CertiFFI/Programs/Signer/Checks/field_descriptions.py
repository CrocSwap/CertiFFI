# SPDX-License-Identifier: Apache-2.0
"""Field ABI descriptions for the three joint tests and their callees."""
from walk_gen.function_spec import Buffer, FunctionSpec, Loop, Scalar

NORM = FunctionSpec(
    "ct_fe_norm", (Buffer("rPtr", 0, 32, "rw", 8),), 0, ("rPtr",),
    pre="fun s => FE.NormBase E rPtr s₀ s ∧ FE.FeMemAt s rPtr r",
    post="fun t => FE.NormBase E rPtr s₀ t ∧ FE.FeMemAt t rPtr (feNorm r)",
)

ZERO = FunctionSpec(
    "ct_fe_is_zero", (Buffer("aPtr", 0, 32, "r", 8),), 48, ("x0",),
    pre="fun s => FE.IsZeroState E aPtr sp1 a s₀ s 0",
    post="fun t => FE.IsZeroState E aPtr sp1 a s₀ t 18",
)

ADD = FunctionSpec(
    "ct_fe_add", (Buffer("rPtr", 0, 32, "rw", 8), Buffer("aPtr", 1, 32, "r", 8),
                  Buffer("bPtr", 2, 32, "r", 8)), 16, ("rPtr",),
    aliases=(("rPtr", "aPtr"), ("rPtr", "bPtr"), ("aPtr", "bPtr")),
    pre="FE.AddEntry E rPtr aPtr bPtr sp1 a b s₀",
    post="FE.AddExit E rPtr sp1 a b s₀",
)

MUL = FunctionSpec(
    "ct_fe_mul", ADD.buffers, 64, ("rPtr",), aliases=ADD.aliases,
    pre="FE.MulEntry E rPtr aPtr bPtr sp1 a b s₀",
    post="FE.MulExit E rPtr sp1 a b s₀",
)

SQR = FunctionSpec(
    "ct_fe_sqr", (Buffer("rPtr", 0, 32, "rw", 8), Buffer("aPtr", 1, 32, "r", 8)),
    16, ("rPtr",), aliases=(("rPtr", "aPtr"),),
    pre="fun s => FE.SqrState E rPtr aPtr sp1 a s₀ s 0",
    post="fun t => FE.SqrState E rPtr aPtr sp1 a s₀ t 5",
)

SQR_N = FunctionSpec(
    "ct_fe_sqr_n", SQR.buffers, 64, ("rPtr",), aliases=SQR.aliases,
    scalars=(Scalar("n", 2, 32),),
    loops=(Loop(11, "n", "fun k s => n ≠ 0 ∧ k < n ∧ "
                "s.regs.gpr[20] = BitVec.ofNat 64 (k + 1) ∧ "
                "FE.SqrNFrame E rPtr sp1 s₀ s ∧ FE.FeMemAt s sp1 (feSqrN a (n - 1 - k))"),),
    pre="fun s => FE.SqrNFrontState E rPtr aPtr sp1 a n s₀ s 0",
    post="fun t => FE.SqrNTailState E rPtr sp1 (feSqrN a n) s₀ t 7",
)

SPECS = {f.symbol: f for f in (NORM, ZERO, ADD, MUL, SQR, SQR_N)}
FIELD = tuple(SPECS.values())
