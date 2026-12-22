# SPDX-License-Identifier: Apache-2.0
"""Existing correctness theorems. Paths and names are relative to CTKernel."""
from walk_gen.ct0 import _camel_name


def sources(specs):
    refs = {
        "ct_sha256_compress": ("SHA.Region", "SHA.Compression.contract"),
        "ct_hmac_sha256": ("SHA.HmacContract", "SHA.Hmac.contract"),
        "ct_rfc6979_init": ("SHA.InitContract", "SHA.Init.contract"),
        "ct_rfc6979_next": ("SHA.NextContract", "SHA.Next.contract"),
        "ct_ecdsa_attempt": ("ECDSA.AttemptBody", "ECDSA.Inner.A.attempt"),
        "ct_ecdsa_verify_key": ("ECDSA.VerifyProof", "ECDSA.Inner.V.body"),
        "ct_ecdsa_sign_inner": ("ECDSA.InnerContract", "ECDSA.Inner.returns"),
        "ct_ecdsa_sign_envelope": ("ECDSA.EnvelopeContract", "ECDSA.Envelope.run"),
    }
    for spec in specs:
        n = spec.symbol
        if n.startswith("ct_sc_"):
            module = "Scalar." + _camel_name(n)
            refs[n] = (module, f"{module}.{n}_contract")
        elif n.startswith(("ct_ge", "ct_ecmult", "ct_table_")):
            refs[n] = ("EC." + _camel_name(n[3:]), f"EC.{n}_contract")
    return {s.symbol: refs[s.symbol] for s in specs}
