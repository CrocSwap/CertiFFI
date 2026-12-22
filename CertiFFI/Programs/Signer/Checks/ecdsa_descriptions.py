# SPDX-License-Identifier: Apache-2.0
"""ECDSA descriptions for the signer joint.

The inner return at 122 starts the restore block. The outer Post uses
SysSnap and the external continuation of Envelope.run. Its 4096-byte
scrub window is reused after BL, beneath the 32-byte public save area.
"""
from dataclasses import replace
from itertools import combinations

from walk_gen.function_spec import Buffer, FunctionSpec, Loop, LoopScope, Scalar
from sha_descriptions import INNER_RETRY


_TABLE = Buffer("tblPtr", None, 15 * 72, "r", 8, base="EC.tableAddress b",
                rodata_offset="layout.gTableOff + 72")
VERIFY = FunctionSpec(
    "ct_ecdsa_verify_key",
    (Buffer("key", 0, 32, "r", 1), Buffer("msg", 1, 32, "r", 1),
     Buffer("sig", 2, 64, "r", 1, residue=5), _TABLE),
    496, ("x0",), aliases=(("key", "msg"), ("key", "tblPtr"), ("msg", "tblPtr")),
    pre="fun s => ECDSA.Inner.VerifyArgs c sig v ∧ ECDSA.Inner.VerifyAccess E c.s₀ v ∧ "
        "atSnap c.s₀ v s",
    post="holds c.s₀ (ECDSA.Inner.BeforeRet v (ECDSA.VerifyPost c.es c.a sig v))",
)

_ARGS = (Buffer("dst", 0, 65, "w", 1), Buffer("key", 1, 32, "r", 1),
         Buffer("msg", 2, 32, "r", 1), Buffer("aux", 3, 32, "r", 1, active="flag ≠ 0"),
         _TABLE, Buffer("constants", None, 256, "r", 1, base="SHA.Compression.tableAddress sha",
                        rodata_offset="layout.sha256KOff"))
_FLAG = (Scalar("flag", 4, 32),)
# The final copy happens after all reads of the four register arguments.
_ALIAS = tuple(combinations(("dst", "key", "msg", "aux"), 2)) + tuple(
    (x, y) for x in ("key", "msg", "aux") for y in ("tblPtr", "constants"))

_ROOT = "CertiFFI.Programs.Signer.Function"
_INNER_SCOPE = LoopScope(imports=(_ROOT + ".CTKernel.ECDSA.Retry",),
                         opens=(_ROOT + ".Card.EcdsaSign",), binders=(("c", "ECDSA.Inner.Call"),))
_MASK_SCOPE = replace(_INNER_SCOPE, imports=(_ROOT + ".CTKernel.ECDSA.MaskLoop",),
                      binders=_INNER_SCOPE.binders + (("snap116", "StateSnap"),
                          ("b", _ROOT + ".Card.EcdsaSign.Bytes 65"), ("ok", "Bool")))

INNER = FunctionSpec(
    "ct_ecdsa_sign_inner", _ARGS, 288, ("dst", "x0"), scalars=_FLAG, aliases=_ALIAS,
    loops=(replace(INNER_RETRY, scope=_INNER_SCOPE), Loop(116, 65, "fun k => holds c.s₀ "
                             "(ECDSA.Mask.Loop snap116 b ok (64 - k))", scope=_MASK_SCOPE)),
    pre="fun s => ECDSA.Inner.Start E c ∧ ECDSA.Inner.Permissions E c ∧ "
        "ECDSA.Inner.Key.Valid c ∧ atSnap c.s₀ c.init s",
    post="holds c.s₀ (ECDSA.Inner.Post c)",
)

ENVELOPE = FunctionSpec(
    "ct_ecdsa_sign_envelope", _ARGS, 4128, ("dst", "x0"), scalars=_FLAG, aliases=_ALIAS,
    loops=(Loop(11, 256, "fun k => holds c.s₀ (ECDSA.Envelope.Loop snap8 (255 - k))"),),
    pre="fun s => ECDSA.Envelope.Start E c ∧ ECDSA.Inner.Key.Valid (c.inner base) ∧ "
        "atSysSnap c.s₀ c.init s",
    post="fun t => ∃ v, ECDSA.Envelope.Post c v ∧ atSysSnap c.s₀ v t",
)

ECDSA = (VERIFY, INNER, ENVELOPE)
SPECS = {f.symbol: f for f in ECDSA}
