# SPDX-License-Identifier: Apache-2.0
"""Scalar pre-RET descriptions. Open CTKernel, Scalar, Scalar.Math Walk.OpStep and SvebM1b.

The snapshot predicates use the initial g, sp, fl, V and the witnesses of the
corresponding ct_sc_*_contract. Stack, code and access proofs stay with the caller.
"""
from walk_gen.function_spec import Buffer, FunctionSpec, Scalar
from limb_descriptions import limb_loop

_DST = Buffer("rPtr", 0, 32, "w", 8)
_SRC = Buffer("aPtr", 1, 32, "r", 8)
_UNARY = (_DST, _SRC)
_BINARY = (*_UNARY, Buffer("bPtr", 2, 32, "r", 8))
_OVERLAP = (("rPtr", "aPtr"),)
_ALL = (*_OVERLAP, ("aPtr", "bPtr"), ("rPtr", "bPtr"))
_TEST = (Buffer("aPtr", 0, 32, "r", 8),)
_ENTRY = "atState s₀ g sp fl V"
_READ = "g[1] = aPtr ∧ CtScInv.Reads s₀ V aPtr a ∧ "
_WRITE = "g[0] = rPtr ∧ CtScInv.Output E s₀ rPtr ∧ "
_TWO = _WRITE + _READ + "g[2] = bPtr ∧ CtScInv.Reads s₀ V bPtr b ∧ "
_RETURN = "fun t => ∃ (g' : Vector (BitVec 64) 31) (fl' : Option (BitVec 4)), FramePreserved g sp t ∧ "

CMOV = FunctionSpec(
    "ct_sc_cmov", (Buffer("rPtr", 0, 32, "rw", 8), _SRC), 0, ("rPtr",),
    aliases=_OVERLAP, scalars=(Scalar("flag", 2, 64),),
    pre="CtScCmov.InvHalf E rPtr aPtr flag r a g sp 0",
    post="CtScCmov.InvHalf E rPtr aPtr flag r a g sp (Gen.CtScCmov.count - 1)",
)
ZERO = FunctionSpec(
    "ct_sc_is_zero", _TEST, 0, ("x0",),
    pre="CtScIsZero.Inv aPtr a g sp 0",
    post="CtScIsZero.Inv aPtr a g sp (Gen.CtScIsZero.count - 1)",
)


def _compare(symbol, op):
    state = "HasLimbs4 s aPtr a ∧ FramePreserved g sp s ∧ s.regs.gpr[0] = "
    return FunctionSpec(symbol, _TEST, 0, ("x0",),
                        pre="fun s => " + state + "aPtr",
                        post="fun s => " + state + op + " a")


CANONICAL = _compare("ct_sc_is_canonical", "scIsCanonical")
HIGH = FunctionSpec(
    "ct_sc_is_high", _TEST, 0, ("x0",),
    pre="fun s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = aPtr ∧ FramePreserved g sp s",
    post="fun s => HasLimbs4 s aPtr a ∧ s.regs.gpr[0] = "
         "(if a.val > scH then 1#64 else 0#64) ∧ FramePreserved g sp s",
)
NEG = FunctionSpec(
    "ct_sc_neg", _UNARY, 0, ("rPtr",), aliases=_OVERLAP,
    pre="fun s => a.val < scN ∧ rPtr.toNat + 32 ≤ 2^55 ∧ HasLimbs4 s aPtr a ∧ "
        "HalfOutput E s rPtr ∧ s.regs.gpr[0] = rPtr ∧ s.regs.gpr[1] = aPtr ∧ FramePreserved g sp s",
    post="fun t => HasLimbs4 t rPtr (scNeg a) ∧ FramePreserved g sp t",
)
ADD = FunctionSpec(
    "ct_sc_add", _BINARY, 0, ("rPtr",), aliases=_ALL,
    pre="fun s => a.val < scN ∧ b.val < scN ∧ " + _TWO + _ENTRY + " s",
    post=_RETURN + "atState s₀ g' sp fl' (CtScAdd.patchLimbs4 V rPtr (scAdd a b)) t",
)
MUL = FunctionSpec(
    "ct_sc_mul", _BINARY, 48, ("rPtr",), aliases=_ALL,
    pre="fun s => " + _TWO + _ENTRY + " s",
    post=_RETURN + "atState s₀ g' sp fl' (CtScMul.patchLimbs4 "
         "(CtScMul.patchStack48 V sp g[24] g[23] g[22] g[21] g[20] g[19]) rPtr (scMul a b)) t",
)

# Both signature halves (SP+5 and SP+37) are byte aligned. x0 also returns overflow.
FROM_BYTES = FunctionSpec(
    "ct_sc_from_bytes", (_DST, Buffer("inPtr", 1, 32, "r", 1)), 0, ("rPtr", "x0"),
    aliases=(("rPtr", "inPtr"),),
    pre="fun s => " + _WRITE + "g[1] = inPtr ∧ ECDSA.ScalarBuffer s₀ V inPtr bs ∧ " + _ENTRY + " s",
    post=_RETURN + "g'[0] = (scFromBytes bs).2 ∧ "
         "atState s₀ g' sp fl' (CtScFromBytes.patchLimbs4 V rPtr (scFromBytes bs).1) t",
)
TO_BYTES = FunctionSpec(
    "ct_sc_to_bytes", (Buffer("rPtr", 0, 32, "w", 1), _SRC), 0, ("rPtr",),
    aliases=_OVERLAP,
    pre="fun s => " + _READ + "g[0] = rPtr ∧ (∀ i, i < 32 → WriteOK E s₀ (rPtr + BitVec.ofNat 64 i) 1) ∧ " + _ENTRY + " s",
    post=_RETURN + "atState s₀ g' sp fl' (CtScToBytes.patchBytes32 V rPtr (scToBytes a)) t",
)
# k counts iterations left after this one. n = 0 bypasses the header.
SQR_N = FunctionSpec(
    "ct_sc_sqr_n", _UNARY, 64, ("rPtr",), aliases=_OVERLAP, scalars=(Scalar("n", 2, 32),),
    loops=(limb_loop("Scalar.CtScSqrN", 11, "n", "CtScSqrN.LoopInv s₀ sp rPtr g V a n", snapshot=True),),
    pre="fun s => " + _WRITE + _READ + "n < 2^32 ∧ g[2].extractLsb' 0 32 = BitVec.ofNat 32 n ∧ " + _ENTRY + " s",
    post=_RETURN + "∃ U, (∀ q, CtScMul.Disjoint64 (sp - 112#64) 112 q 1 → U q = V q) ∧ "
         "atState s₀ g' sp fl' (CtScMul.patchLimbs4 U rPtr (scSqrN a n)) t",
)
# All 78 BL edges come from the listing. The deepest chain uses 400 + 64 + 48 bytes.
INV = FunctionSpec(
    "ct_sc_inv", _UNARY, 400, ("rPtr",), aliases=_OVERLAP,
    pre="fun s => " + _WRITE + _READ + _ENTRY + " s",
    post="CtScInv.Result s₀ sp g V (CtScInv.inverse a)",
)

SCALAR_LEAVES = frozenset((MUL.symbol, ZERO.symbol, HIGH.symbol, ADD.symbol, NEG.symbol, CMOV.symbol,
                           FROM_BYTES.symbol, TO_BYTES.symbol))
SCALAR_COUNTED_CALLERS = frozenset((SQR_N.symbol,))

SCALAR = (CMOV, ZERO, CANONICAL, HIGH, NEG, ADD, MUL, FROM_BYTES, TO_BYTES, SQR_N, INV)
SPECS = {f.symbol: f for f in SCALAR}
