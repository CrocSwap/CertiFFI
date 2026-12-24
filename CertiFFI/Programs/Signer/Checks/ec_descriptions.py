# SPDX-License-Identifier: Apache-2.0
"""EC and attempt descriptions for the signer joint.

Lean terms use the binders of EC.ct_*_contract and ECDSA.Inner.A.Attempted.
The EC contracts end after RET. Attempted ends at word 119 before RET.
Loop terms describe the data and counter at the header. The generator still
owes saved-register, memory-frame and continuation joins.
"""
from dataclasses import replace

from walk_gen.function_spec import Buffer, FunctionSpec, Loop, LoopScope, Scalar


def _entry(pred, *args):
    regs = " ∧ ".join(f"gprAt s {i} = {arg}" for i, arg in enumerate(args))
    return f"fun s => s = s₀ ∧ {pred} ∧ {regs} ∧ gprAt s 30 = retPC"


def _exit(result):
    return f"fun t => {result} ∧ EC.CalleeSavedEq s₀ t ∧ EC.MemAgreeOn P s₀ t"


def _point(eq, kind="Gej"):
    return _exit(f"(∃ out : EC.{kind}Val, EC.{kind}MemAt t rPtr out ∧ "
                 f"EC.{kind}Canonical out ∧ {eq})")


# The contract's rNoOverlapA further restricts the optional alias to equality.
def _move(kind, size):
    return FunctionSpec(
        f"ct_{kind.lower()}_cmov",
        (Buffer("rPtr", 0, size, "rw", 8), Buffer("aPtr", 1, size, "r", 8)),
        48, ("rPtr",), scalars=(Scalar("flag", 2, 64),), disjoint_or_same=(("rPtr", "aPtr"),),
        pre=_entry(f"EC.{kind}CmovPre E 0 (EC.CmovAccess E) rPtr aPtr s ∧ "
                   f"EC.{kind}MemAt s rPtr r ∧ EC.{kind}MemAt s aPtr a", "rPtr", "aPtr", "flag"),
        post=_exit(f"EC.{kind}MemAt t rPtr (EC.{kind.lower()}CmovVal r a flag)"),
    )


GE_CMOV = _move("Ge", 72)
GEJ_CMOV = _move("Gej", 96)
_R = Buffer("rPtr", 0, 96, "w", 8)
_A = Buffer("aPtr", 1, 96, "r", 8)
_INPUT_PAIRS = (("rPtr", "aPtr"), ("rPtr", "bPtr"), ("aPtr", "bPtr"))

DOUBLE = FunctionSpec(
    "ct_gej_double", (_R, _A), 224, ("rPtr",), aliases=(("rPtr", "aPtr"),),
    pre=_entry("EC.doublePre E rPtr aPtr s ∧ EC.GejMemAt s aPtr a", "rPtr", "aPtr"),
    post=_point("out.toJacPt = jacDouble a.toJacPt"),
)
ADD = FunctionSpec(
    "ct_gej_add", (_R, _A, Buffer("bPtr", 2, 96, "r", 8)), 672, ("rPtr",),
    aliases=_INPUT_PAIRS,
    pre=_entry("EC.GejAddPre E EC.fieldDepths (EC.fieldPres E) 304 48 "
               "(EC.doublePre E) (EC.movePre E) rPtr aPtr bPtr s ∧ "
               "EC.GejCanonical a ∧ EC.GejCanonical b ∧ EC.GejMemAt s aPtr a ∧ "
               "EC.GejMemAt s bPtr b", "rPtr", "aPtr", "bPtr"),
    post=_point("out.toJacPt.toAff = affAdd a.toJacPt.toAff b.toJacPt.toAff"),
)
ADD_GE = FunctionSpec(
    "ct_gej_add_ge", (_R, _A, Buffer("bPtr", 2, 72, "r", 8)), 672, ("rPtr",),
    aliases=_INPUT_PAIRS,
    pre=_entry("EC.mixedPre E rPtr aPtr bPtr s ∧ EC.GejCanonical a ∧ EC.GeCanonical b ∧ "
               "EC.GejMemAt s aPtr a ∧ EC.GeMemAt s bPtr b", "rPtr", "aPtr", "bPtr"),
    post=_point("out.toJacPt.toAff = affAdd a.toJacPt.toAff b.toAffPt"),
)
AFFINE = FunctionSpec(
    "ct_gej_to_affine", (Buffer("rPtr", 0, 72, "w", 8), _A), 128, ("rPtr",),
    pre=_entry("EC.GejToAffinePre E EC.fieldDepths (EC.fieldPres E) rPtr aPtr s ∧ "
               "EC.GejMemAt s aPtr a", "rPtr", "aPtr"),
    post=_point("out.toAffPt = a.toJacPt.toAff", "Ge"),
)

# tblPtr points at entry 1. Entry 0 is synthesized and occupies no table bytes.
_TABLE = Buffer("tblPtr", None, 15 * 72, "r", 8, base="tblPtr", rodata_offset="layout.gTableOff + 72")
_EC = "CertiFFI.Programs.Signer.Function.CTKernel.EC"
_TABLE_SCOPE = LoopScope(
    imports=(_EC + ".TableSelect",), opens=(_EC,),
    binders=(("s₀", "State"), ("tbl", "Nat → EC.GeVal")),
    bindings=(("outPtr", "z.p0"), ("idx", "z.x1"),
              ("tblPtr", f"Load.layout.rodataBase + BitVec.ofNat 64 ({_TABLE.rodata_offset.replace('layout.', 'Load.layout.')})")),
    ascending=True)
_TABLE_PRE = "EC.TableSelectPre E base tblPtr tbl geCmovStack geCmovPre outPtr s"
TABLE = FunctionSpec(
    "ct_table_select", (Buffer("outPtr", 0, 72, "w", 8), _TABLE), 128, ("outPtr",),
    scalars=(Scalar("idx", 1, 64, "idx < 16"),),
    loops=(Loop(15, 15, "fun i s => i < 15 ∧ gprAt s 19 = outPtr ∧ gprAt s 20 = idx ∧ "
                "gprAt s 21 = tblPtr + BitVec.ofNat 64 (72 * i) ∧ "
                "gprAt s 22 = BitVec.ofNat 64 (i + 1) ∧ "
                "EC.GeMemAt s (s₀.regs.SP_EL0 - 120#64) (if idx.toNat ≤ i then tbl idx.toNat else tbl 0) ∧ "
                "(∀ j < 15, EC.GeMemAt s (tblPtr + BitVec.ofNat 64 (72 * j)) (tbl (j + 1)))",
                scope=_TABLE_SCOPE),),
    pre=_entry(_TABLE_PRE, "outPtr", "idx"),
    post=_exit("EC.GeMemAt t outPtr (tbl idx.toNat)"),
)


def _limbs(generator):
    # The last limb reuses the scalar pointer register for the loaded word.
    heads = (16, 41, 66, 91) if generator else (18, 35, 52, 69)
    count, stride, ptr, slot = (16, 4, 20, 144) if generator else (64, 1, 21, 160)
    op = "ecmultGen" if generator else "ecmult"
    arg = "(fun j => smul M j G)" if generator else "point"
    scope = LoopScope(
        imports=(_EC + ".CallChains",),
        opens=(_EC, "CertiFFI.Math.Limbs4", "CertiFFI.Math.WeierstrassJac"),
        binders=(("s₀", "State"), ("scalarValue", "Limbs4"), ("FL", "FieldLaw EC.Fp"),
                 ("α", "Type"), ("M", "AddMonoidLaw α"), ("embed", "α → AffPt EC.Fp")) +
                ((("G", "α"),) if generator else (("point", "α"), ("p", "EC.GeVal"))),
        bindings=(("rPtr", "z.p0"), ("k", "scalarValue")) +
                 ((("kPtr", "z.p1"),) if generator else (("pPtr", "z.p1"), ("kPtr", "z.p2"))),
        ascending=True, instances=("FL",))
    for j, head in enumerate(heads):
        if j == 3:
            scope = replace(scope, bindings=tuple(b for b in scope.bindings if b[0] != "kPtr"))
        word = ptr if j == 3 else ptr + 1
        keep = "" if j == 3 else f"gprAt s {ptr} = kPtr ∧ "
        src = "" if generator else "gprAt s 20 = pPtr ∧ EC.GeMemAt s pPtr p ∧ "
        yield Loop(head, count,
                   f"fun i s => i < {count} ∧ gprAt s 19 = rPtr ∧ {src}{keep}"
                   f"gprAt s {word} = EC.limbMSB k {j} ∧ "
                   f"gprAt s {word + 1} = BitVec.ofNat 64 ({stride} * ({count - 1} - i)) ∧ "
                   f"∃ acc : EC.GejVal, EC.GejMemAt s (s₀.regs.SP_EL0 - {slot}#64) acc ∧ "
                   f"EC.GejCanonical acc ∧ acc.toJacPt.toAff = embed (EC.{op}Inner M {arg} "
                   f"(EC.limbMSB k {j}) (EC.{op}Outer M {arg} k {j}) i)", scope=scope)


MULT = FunctionSpec(
    "ct_ecmult", (_R, Buffer("pPtr", 1, 72, "r", 8), Buffer("kPtr", 2, 32, "r", 8)),
    256, ("rPtr",), loops=tuple(_limbs(False)),
    aliases=(("rPtr", "pPtr"), ("rPtr", "kPtr"), ("pPtr", "kPtr")),
    pre=_entry("EC.EcmultPre E base 304 976 48 (EC.doublePre E) (EC.mixedPre E) "
               "(EC.movePre E) rPtr pPtr kPtr s ∧ EC.GeCanonical p ∧ embed point = p.toAffPt ∧ "
               "EC.GeMemAt s pPtr p ∧ FE.FeMemAt s kPtr k", "rPtr", "pPtr", "kPtr"),
    post=_point("out.toJacPt.toAff = embed (smul M k.val point)"),
)
MULT_GEN = FunctionSpec(
    "ct_ecmult_gen", (_R, Buffer("kPtr", 1, 32, "r", 8), _TABLE), 224, ("rPtr",),
    loops=tuple(_limbs(True)), aliases=(("rPtr", "kPtr"), ("kPtr", "tblPtr")),
    pre=_entry("EC.EcmultGenPre E base 304 176 976 (EC.doublePre E) "
               "(EC.TableSelectPre E tsBase tblPtr EC.ctGTableGeVal 48 "
               "(EC.GeCmovPre E 0 (EC.CmovAccess E))) (EC.mixedPre E) rPtr kPtr s ∧ "
               "FE.FeMemAt s kPtr k", "rPtr", "kPtr"),
    post=_point("out.toJacPt.toAff = embed (smul M k.val G)"),
)

# AttemptArgs binds dst to SP+4 and nonce to SP+72. The actual stores are bytes.
ATTEMPT = FunctionSpec(
    "ct_ecdsa_attempt",
    (Buffer("dst", 0, 66, "w", 4, residue=4), Buffer("key", 1, 32, "r", 1),
     Buffer("msg", 2, 32, "r", 1), Buffer("noncePtr", 3, 32, "r", 8),
     Buffer("tblPtr", None, 15 * 72, "r", 8, base="EC.tableAddress b", rodata_offset="layout.gTableOff + 72")),
    496, ("dst",), aliases=(("key", "msg"), ("key", "tblPtr"), ("msg", "tblPtr")),
    pre="fun s => ECDSA.Inner.AttemptArgs c nonce v ∧ ECDSA.Inner.AttemptAccess E c.s₀ v ∧ "
        "atSnap c.s₀ v s",
    post="holds c.s₀ (ECDSA.Inner.BeforeRet v (ECDSA.AttemptPost c.es c.a nonce v))",
)

EC_SPECS = (ATTEMPT, MULT_GEN, DOUBLE, TABLE, GE_CMOV, ADD_GE, GEJ_CMOV, AFFINE, MULT, ADD)
SPECS = {f.symbol: f for f in EC_SPECS}
