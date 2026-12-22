# SPDX-License-Identifier: Apache-2.0
"""Direct proofs using the indexed entry and the reached loop snapshot."""
from ec_descriptions import GE_CMOV, TABLE, MULT, MULT_GEN
from walk_gen.record_caller import tracked
from walk_gen.record_limb import Limb
from walk_gen.record_direct import Direct


def direct_sources(root, roots, incoming):
    if TABLE.symbol not in roots or GE_CMOV.symbol not in roots or not incoming:
        return {}
    source = tracked(root, ("EC.TableSelect", "EC.FeCallees"))
    return {TABLE.symbol: Direct(
        "EC.TableSelect", source["EC.TableSelect"], source["EC.FeCallees"], "Ge",
        ("k", "hk", "hSt.walk", "hSt.sp", "hSt.x21", "⟨r1.run.walk,hT1.2⟩"),
        ("geCmovPC", "geCmovStack", "geCmovPre", "tblPtr"))}


def limb_sources(root, roots, incoming):
    result = {}
    for spec, name in ((MULT, "EC.Ecmult"), (MULT_GEN, "EC.EcmultGen")):
        if spec.symbol in roots:
            result[spec.symbol] = Limb(name, tracked(root, (name,))[name], "kPtr", incoming)
    return result
