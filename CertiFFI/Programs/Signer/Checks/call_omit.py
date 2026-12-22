# SPDX-License-Identifier: Apache-2.0
"""Instantiate omitted-plan placement for all required direct calls."""
import call_layout as layout
from generate import require
from walk_gen.safety.omit import descendants, emit_omit


def emit(functions, specs, census):
    require(len(functions) == len(specs), "symbol table length mismatch")
    reach = descendants(functions, census["required"], census["edges"])
    out = {}
    for caller in sorted({j for j, _ in reach}):
        imports = [layout.GENERIC + ".LayoutOmit", layout.NS + f".Edge{caller}"]
        pieces = []
        for (j, word), children in reach.items():
            if j != caller:
                continue
            pc = layout._pc(layout._listing(specs[caller]), word)
            for child in children:
                imports.append(layout.NS + f".Placement{child}")
                text = layout._listing(specs[child])
                pieces.append(emit_omit(caller, word, child, args=layout.ARGS,
                                        plan=layout.PLAN, env=layout.ENV, pc=pc,
                                        base="Shared.base " + text, text=text,
                                        width="Indexed.width " + text,
                                        placement=f"placed{child} hc a"))
        path = layout.NS.replace(".", "/") + f"/Omit{caller}.lean"
        out[path] = layout._module(dict.fromkeys(imports), pieces)
    return out
