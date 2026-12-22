# SPDX-License-Identifier: Apache-2.0
"""HMAC caller binding for the compression region."""
from generate import PROGRAM
from walk_gen.region_grants import Subcall

SOURCES = {"frame": None, "state": "state", "input": "block", "table": "constants"}
SUBCALL = Subcall(
    PROGRAM.function + ".CTKernel.SHA.Subcall",
    PROGRAM.function + ".Card.EcdsaSign",
    "{s₀ : State} {t : StateSnap} (pc : VA) (v : Sha256State) "
    f"(b : {PROGRAM.function}.Card.EcdsaSign.Bytes 64) (ptr : VA) (keys : SHA.View)",
    "SHA.Hmac.sub s₀ t pc v b ptr keys",
    {"frame": "t.sp - 304#64", "state": "t.g[0]", "input": "t.g[1]", "table": "ptr"},
    "SHA.Compression.Call.stack, SHA.Compression.Call.dst, SHA.Compression.Call.src, "
    "SHA.Hmac.sub, linked")
