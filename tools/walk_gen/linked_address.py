# SPDX-License-Identifier: Apache-2.0
"""Emit checked placements for adjacent ADRP and ADD instructions."""
from .cli import camel_name
from .encodings import require


def address_pair(rows):
    pages = [i for i, row in enumerate(rows) if row.tag == "adrp"]
    require(len(pages) == 1, "expected one page-relative reference")
    i = pages[0]
    require(i + 1 < len(rows) and rows[i + 1].tag == "addImm", "missing ADD after ADRP")
    lo, hi, reg = rows[i].fields
    sf, rd, rn, offset, shift = rows[i + 1].fields
    require(sf == 1 and rd == rn == reg != 31 and shift == 0, "unsupported address pair")
    return i, lo, hi, offset, reg


def emit_one(program, kernel, symbol, constant, displacement):
    require(symbol in kernel.rows and constant.isidentifier() and
            type(displacement) is int and displacement >= 0, "invalid image reference")
    rows = kernel.rows[symbol]
    i, lo, hi, offset, reg = address_pair(rows)
    calls = [(j, camel_name(kernel.edges[symbol, j]))
             for j, row in enumerate(rows) if row.tag == "bl"]
    name = camel_name(symbol)
    ns = f"{program.gen}.{name}Placement"
    imports = [f"{program.gen}.{callee}" for callee in sorted({c for _, c in calls})]
    lines = [
        "/- SPDX-License-Identifier: Apache-2.0 -/",
        "module",
        f"public import {program.namespace}.{program.placement_interface}",
        f"public import {program.card}.KernelImage",
        f"public import {program.gen}.{name}",
        *(f"public import {path}" for path in imports),
        "",
        "@[expose] public noncomputable section",
        f"namespace {ns}",
        f"open {program.namespace}.{program.placement_module}",
        f"open {program.gen}.{name}",
        f"open {program.card}.KernelImage (loadBias)",
        "set_option autoImplicit false",
        "set_option maxRecDepth 40000",
        "",
        f"def pair : AddressPair := ⟨{lo}, {hi}, {offset}, {reg}⟩",
        "",
        f"theorem pairAt : pair.At listing {i} := by",
        "  constructor",
        "  · decide +kernel",
        "  · decide +kernel",
        "  · rfl",
        "  · rfl",
        "  · decide +kernel",
        "  · decide +kernel",
        "",
        f"theorem target : pair.target (BitVec.ofNat 64 loadBias + entry + {4*i}#64) =",
        f"    BitVec.ofNat 64 (loadBias + Image.rodataVaddr + Image.{constant} + {displacement}) := by",
        "  decide +kernel",
    ]
    for j, callee in calls:
        lines += [
            "",
            f"theorem call{j} :",
            f"    (listing.op {j}).encode = listing.words {j} ∧",
            f"    (listing.op {j}).destinations (BitVec.ofNat 64 loadBias + entry + {4*j}#64) =",
            f"      .call (BitVec.ofNat 64 loadBias + {program.gen}.{callee}.entry) (BitVec.ofNat 64 loadBias + entry + {4*(j+1)}#64) := by",
            "  decide +kernel",
        ]
    lines += ["", f"end {ns}", "end", ""]
    return name + "Placement.lean", "\n".join(lines)
