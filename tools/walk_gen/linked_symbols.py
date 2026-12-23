# SPDX-License-Identifier: Apache-2.0
"""Generate section-to-listing correspondence from a linked program profile."""
from .cli import camel_name
from .program import program


def generate(kernel, stage):
    reg = program()
    directory = stage.joinpath(*reg.gen.split("."), "Symbols")
    directory.mkdir(parents=True, exist_ok=True)
    ns = reg.card + ".Symbols"
    for symbol in sorted(kernel.rows):
        name = camel_name(symbol)
        key = name[0].lower() + name[1:]
        count = len(kernel.rows[symbol])
        lines = [
            "/- SPDX-License-Identifier: Apache-2.0 -/",
            "module",
            f"public import {reg.card}.EntryChunks",
            f"public import {reg.gen}.{name}",
            "",
            "@[expose] public noncomputable section",
            f"namespace {ns}",
            f"open {reg.gen}.{name}",
            "set_option autoImplicit false",
            "set_option maxRecDepth 40000",
            "set_option maxHeartbeats 4000000",
            "",
            f"def {key}Off : Nat := entry.toNat - {reg.gen}.Image.textVaddr",
            "",
            f"theorem {key}Place : BitVec.ofNat 64 KernelImage.loadBias + entry =",
            f"    KernelImage.layout.textBase + BitVec.ofNat 64 {key}Off := by decide +kernel",
        ]
        proof = None
        for start in range(0, count, 16):
            n = min(16, count - start)
            label = f"{key}At{start}"
            lines.extend(["", f"private theorem {label} : WordChunk {key}Off words {start} {n} :=",
                          "  WordChunk.checked (by decide +kernel)"])
            proof = f"({proof}.join {label})" if proof else label
        lines.extend(["", f"theorem {key} : ImageSymbol KernelImage.layout KernelImage.image {key}Off count words :=",
                      f"  {proof}.symbol (by decide +kernel) (by decide +kernel)",
                      "", f"end {ns}", "end", ""])
        with (directory / f"{name}.lean").open("x", encoding="utf-8") as out:
            out.write("\n".join(lines))
