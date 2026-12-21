# SPDX-License-Identifier: Apache-2.0
"""Produce kernel-checked symbol proofs from the linked listings and signer ELF."""
from pathlib import Path

import seal_program

CARD = Path("CertiFFI/Programs/Signer/Function/Card/CTKernel")
PREFIX = ".".join(CARD.parts)
NS = "CertiFFI.Programs.Signer.Function.Card.CTKernel.Symbols"
HEADER = ["/- SPDX-License-Identifier: Apache-2.0 -/", "module"]


def generate(img, stage, functions):
    origin, _, _ = img.sym("ct_ecdsa_sign_envelope", func=True)
    directory = stage / CARD / "Gen"
    directory.mkdir(parents=True, exist_ok=True)
    index = HEADER.copy()
    groups = {}
    for fn in functions:
        symbol = fn["name"]
        addr, size, _ = img.sym(symbol, func=True)
        if addr < origin or size != 4 * len(fn["words"]) or not size:
            raise ValueError(f"invalid kernel extent for {symbol}")
        name = "".join(part.capitalize() for part in symbol.split("_"))
        key = name[0].lower() + name[1:]
        offset = addr - origin
        module = f"KernelText{offset // 2048}"
        requests = groups.setdefault(module, [])
        index.append(f"public import {PREFIX}.Gen.{name}")
        lines = HEADER + [
            f"public import {PREFIX}.EntryChunks",
            f"public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.{name}",
            f"public import {'.'.join(seal_program.DIRECTORY.parts)}.{module}",
            "", "@[expose] public noncomputable section", f"namespace {NS}",
            "open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness",
            f"open CertiFFI.Programs.Signer.Function.CTKernel.Gen.{name}",
            "set_option autoImplicit false", "set_option maxRecDepth 40000",
            "set_option maxHeartbeats 4000000", "",
            f"def {key}Off : Nat := {offset}",
        ]
        proof = None
        for k in range(0, size, 64):
            n = min(size - k, 64)
            tag = f"{key}At{k}"
            requests.append((tag, addr + k, n))
            lines.extend(["", f"private theorem part{k} : WordChunk {key}Off words {k//4} {n//4} :=",
                          f"  WordChunk.checked (n := {n//4}) virtual_{tag} (by decide +kernel) (by decide +kernel)"])
            proof = f"({proof}.join part{k})" if proof else f"part{k}"
        lines.extend(["", f"theorem {key} : ImageSymbol witnessLayout witnessImage {key}Off count words :=",
                      f"  {proof}.symbol (by decide +kernel) (by decide +kernel)",
                      "", f"end {NS}", "end", ""])
        with (directory / f"{name}.lean").open("x") as out:
            out.write("\n".join(lines))
    for module, requests in groups.items():
        seal_program.selection(img, stage, module, requests)
    with (stage / CARD / "EntrySymbols.lean").open("x") as out:
        out.write("\n".join(index) + "\n")

    addr, length, _ = img.sym("SHA256_K", func=False)
    if length != 256:
        raise ValueError("unexpected SHA256_K length")
    seal_program.selection(img, stage, "KernelSHAKeys",
                           [(f"shaKeys{i}", addr + i, 64) for i in range(0, length, 64)])

    addr, length, _ = img.sym("CT_G_TABLE", func=False)
    if length != 16 * 72:
        raise ValueError("unexpected CT_G_TABLE length")
    rows = []
    for i in range(1, 16):
        rows.append((f"gPoint{i}", addr + 72 * i, 64))
        rows.append((f"gFlag{i}", addr + 72 * i + 64, 8))
    seal_program.selection(img, stage, "KernelGeneratorRows", rows)
