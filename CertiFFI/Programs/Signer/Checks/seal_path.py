# SPDX-License-Identifier: Apache-2.0
"""Render the synthetic stack-pair probe and the first seal-to-body chunk."""
from pathlib import Path
import re

DIRECTORY = Path("CertiFFI/Programs/Signer/Function/Runtime/SealWitness/Path")
TEMPLATES = Path(__file__).resolve().parents[1] / "Inputs" / "path"


def pair_fields(word):
    fields = [(31, 1), (15, 7), (10, 5), (5, 5), (0, 5)]
    return "⟨" + ", ".join(f"{(word >> shift) % (1 << width)}#{width}"
                           for shift, width in fields) + "⟩"


def values(img, bias):
    import factsloc
    wrapper = "__wrap_secp256k1_ecdsa_sign"
    seal, = factsloc.bls(img, wrapper, "v1_seal")
    start = seal + 4
    body, code = img.words("secp256k1_ecdsa_sign")
    _, once = img.words("___pthread_once")
    if len(once) < 6 or len(code) < 2:
        raise ValueError("incomplete signer entry functions")
    out = {"stp": hex(once[0]), "ldp": hex(once[5]),
           "x": pair_fields(once[0]), "y": pair_fields(once[5])}
    for i in range(9):
        pc = start + 4*i if i < 7 else body + 4*(i-7)
        word = int.from_bytes(img.read(pc, 4), "little")
        if pc % 4 or not any(s["flags"] & 1 and s["vaddr"] <= pc
                             and pc + 4 <= s["vaddr"] + s["filesz"] for s in img.loads):
            raise ValueError("unaligned or unmapped signer instruction")
        out[f"p{i}"], out[f"w{i}"] = bias + pc, word
        if i < 6:
            out[f"d{i}"], out[f"r{i}"] = word & 31, (word >> 16) & 31
    if factsloc.bl_target(out["w6"], start + 24) != body:
        raise ValueError("unexpected seal wrapper call")
    out.update(bl=hex(out["w6"]), link=out["w6"] % (1 << 26),
               probeTarget=hex(factsloc.bl_target(out["w6"], 8)),
               delta=(out["w7"] >> 10) & 4095)
    return out


def generate(img, stage):
    from seal_program import BIAS
    fields = values(img, BIAS)
    for name in ("Start", "Static", "Mem", "Run", "First"):
        template = (TEMPLATES / (name + ".lean.in")).read_text()
        text = re.sub(r"@@(\w+)@@", lambda match: str(fields[match[1]]), template)
        if "@@" in text:
            raise ValueError(f"unresolved placeholder in {name}")
        directory = stage / DIRECTORY
        if name != "First":
            directory /= "Probe"
        directory.mkdir(parents=True, exist_ok=True)
        with (directory / (name + ".lean")).open("x") as dest:
            dest.write(text)
