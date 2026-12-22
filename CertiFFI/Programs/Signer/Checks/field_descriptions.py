# SPDX-License-Identifier: Apache-2.0
"""Field ABI descriptions for the three joint tests and their callees."""
from walk_gen.function_spec import Buffer, FunctionSpec, Scalar
from walk_gen.function_field_caller import FieldCaller
from walk_gen.function_field_groups import FieldGroups
from walk_gen.function_field_leaf import FieldLeaf
from limb_descriptions import limb_loop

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
    loops=(limb_loop("FE.SqrN", 11, "n", "fun k s => n ≠ 0 ∧ k < n ∧ "
                "s.regs.gpr[20] = BitVec.ofNat 64 (k + 1) ∧ "
                "FE.SqrNFrame E rPtr sp1 s₀ s ∧ FE.FeMemAt s sp1 (feSqrN a (n - 1 - k))"),),
    pre="fun s => FE.SqrNFrontState E rPtr aPtr sp1 a n s₀ s 0",
    post="fun t => FE.SqrNTailState E rPtr sp1 (feSqrN a n) s₀ t 7",
)

SPECS = {f.symbol: f for f in (NORM, ZERO, ADD, MUL, SQR, SQR_N)}
FIELD = tuple(SPECS.values())

# Partial overlap is excluded by the correctness predicate even when the
# calling convention permits both exact and disjoint operands.
CMOV = FunctionSpec(
    "ct_fe_cmov", SQR.buffers, 0, ("rPtr",), disjoint_or_same=SQR.aliases,
    scalars=(Scalar("flag", 2, 64),),
    pre="fun s => (rPtr = aPtr ∨ FE.Disjoint32 rPtr aPtr) ∧ "
        "FE.CmovBase E rPtr aPtr s₀ s ∧ s.regs.gpr[2] = flag ∧ "
        "FE.FeMemAt s rPtr r ∧ FE.FeMemAt s aPtr a",
    post="fun t => FE.CmovBase E rPtr aPtr s₀ t ∧ "
         "FE.FeMemAt t rPtr (if flag &&& 1#64 = 0#64 then r else a)",
)

SUB = FunctionSpec(
    "ct_fe_sub", ADD.buffers, 16, ("rPtr",), aliases=ADD.aliases,
    pre="FE.SubEntry E rPtr aPtr bPtr sp1 a b s₀",
    post="FE.SubExit E rPtr sp1 a b s₀",
)

NEG = FunctionSpec(
    "ct_fe_neg", SQR.buffers, 48, ("rPtr",), aliases=SQR.aliases,
    pre="fun s => FE.FeCanonical a ∧ FE.NegState E rPtr aPtr sp1 a s₀ s 0",
    post="fun t => FE.NegState E rPtr aPtr sp1 a s₀ t 10",
)

FROM_BYTES = FunctionSpec(
    "ct_fe_from_bytes", (Buffer("rPtr", 0, 32, "rw", 8), Buffer("bPtr", 1, 32, "r", 8)),
    16, ("rPtr",),
    pre="fun s => FE.FromBytesState E rPtr bPtr sp1 b s₀ s 0",
    post="fun t => FE.FromBytesState E rPtr bPtr sp1 b s₀ t 16",
)

TO_BYTES = FunctionSpec(
    "ct_fe_to_bytes", (Buffer("outPtr", 0, 32, "rw", 8), Buffer("aPtr", 1, 32, "r", 8)),
    64, ("outPtr",), aliases=(("outPtr", "aPtr"),),
    pre="fun s => FE.ToBytesState E outPtr aPtr sp1 a s₀ s 0",
    post="fun t => FE.ToBytesState E outPtr aPtr sp1 a s₀ t 22",
)

INV = FunctionSpec(
    "ct_fe_inv", SQR.buffers, 224, ("rPtr",), aliases=SQR.aliases,
    pre="FE.InvPre E rPtr aPtr sp1 a s₀",
    post="FE.InvPost E rPtr aPtr sp1 a s₀",
)

FIELD_ALL = FIELD + (CMOV, SUB, NEG, FROM_BYTES, TO_BYTES, INV)

FIELD_LEAVES = {
    CMOV.symbol: FieldLeaf(("rPtr", "aPtr"), 8, "cmovStop"),
    NORM.symbol: FieldLeaf(("rPtr",), 16, "normStop"),
}

FIELD_CALLERS = {
    SUB.symbol: FieldCaller("subEntryStop", "subExitStop", ("aPtr", "bPtr")),
    TO_BYTES.symbol: FieldCaller("stack64Stop", "toBytesOutStop", state="ToBytesState"),
}

FIELD_CHAINS = {
    INV.symbol: FieldGroups("InvLinks", "invAccessStop", (SQR.symbol, SQR_N.symbol, MUL.symbol)),
}
