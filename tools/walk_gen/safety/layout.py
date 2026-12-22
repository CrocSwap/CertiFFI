# SPDX-License-Identifier: Apache-2.0
"""Infer candidate page equations for decoded adjacent ADRP and ADD pairs."""
from ..encodings import decode, signed
from .transfer import Expr


def pages(rows, va, roots):
    """Return word-indexed page expressions for Transfer.trace.

    va and roots are loaded addresses in the same placement. A named object
    must start at the resolved byte, not merely on the same page. Unmatched
    shapes retain opaque provenance and require a separate proof.
    """
    limit = 1 << 55
    if type(va) is not int or va % 4 or va < 0 or va + 4*len(rows) > limit:
        raise ValueError("invalid loaded listing range")
    targets = {}
    for root, addr in roots.items():
        if type(root) is not int or root < 32 or type(addr) is not int or not 0 <= addr < limit:
            raise ValueError("invalid layout root")
        if addr in targets:
            raise ValueError("ambiguous layout root")
        targets[addr] = root
    result = {}
    for i, (page, add) in enumerate(zip(rows, rows[1:])):
        if page.tag != "adrp" or add.tag != "addImm":
            continue
        for j, row in ((i, page), (i+1, add)):
            actual = decode("layout", j, row.word)
            if (actual.tag, actual.fields) != (row.tag, row.fields):
                raise ValueError(f"decoded operand mismatch at word {j}")
        lo, hi, reg = page.fields
        sf, rd, rn, off, shift = add.fields
        if reg == 31 or (sf, rd, rn, shift) != (1, reg, reg, 0):
            continue
        origin = ((va + 4*i) & ~4095) + (signed((hi << 2) | lo, 21) << 12)
        if origin + off in targets:
            result[i] = Expr(targets[origin + off], -off)
    return result


def footprint(functions, required, edges):
    """Keep every required caller and callee, rejecting stale target IDs."""
    if not required:
        raise ValueError("empty placement request")
    used = set()
    grouped = {}
    for caller, word in sorted(required):
        target = edges.get((caller, word))
        if any(type(j) is not int or not 0 <= j < len(functions) for j in (caller, target)):
            raise ValueError(f"unknown symbol at {caller}/{word}")
        src = functions[caller]
        if type(word) is not int or not 0 <= word < len(src["words"])-1:
            raise ValueError(f"missing call or resume at {caller}/{word}")
        instr = src["words"][word]
        if instr >> 26 != 0x25:
            raise ValueError(f"expected direct call at {caller}/{word}")
        addr = src["va"] + 4*word + 4*signed(instr & 0x3ffffff, 26)
        if addr != functions[target]["va"]:
            raise ValueError(f"wrong call destination at {caller}/{word}")
        used.update((caller, target))
        grouped.setdefault(caller, []).append((word, target))
    return sorted(used), grouped


def emit_call(caller, word, target, *, args, plan, env, pc, dest, bindings, good):
    """Render a proof from the two independently placed listings."""
    return f"""theorem call{caller}_{word} {args} (good : {good}) :
    Return.CallRow ({plan}) ({env}) ({pc}) ({dest}) ∧
    ∃ w, ({env}).code (({pc}) + 4#64) w :=
  checkedCall (i := {word}) (placed{caller} {bindings}) (placed{target} {bindings})
    good (by decide +kernel) (by decide)
"""


def emit_return(symbol, word, *, args, plan, env, pc, bindings):
    return f"""theorem ret{symbol}_{word} {args} :
    Return.RetRow ({plan}) ({env}) ({pc}) :=
  checkedRet (i := {word}) (placed{symbol} {bindings}) (by decide +kernel)
"""


def emit_page(symbol, word, rows, *, base, text, root):
    lo, hi, reg = rows[word].fields
    offset = rows[word+1].fields[3]
    return f"""def pair{symbol}_{word} : AddressPair := ⟨{lo}, {hi}, {offset}, {reg}⟩

theorem page{symbol}_{word} :
    (pair{symbol}_{word}).At ({base}) {text} {word} ({root}) :=
  AddressPair.checked (by decide +kernel)
"""
