# SPDX-License-Identifier: Apache-2.0
"""Render the adapter inventory. Lean derives each rule from the actual theorem type."""
from .program import program
import re

from .ct0 import _camel_name
from .encodings import require


def emit_adapters(specs, sources):
    """sources maps each symbol to (module, declaration) relative to CTKernel."""
    expected = {s.symbol for s in specs}
    require(len(expected) == len(specs) and expected == set(sources), "adapter inventory mismatch")
    imports = ["CertiFFI.Card.Entry.FunctionalAdapter"]
    rules = []
    for spec in specs:
        module, decl = sources[spec.symbol]
        require(all(re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*", part)
                    for part in (module, decl)), "invalid theorem reference")
        imports.append(f"{program().kernel}.{module}")
        name = _camel_name(spec.symbol)
        rules.append(f"def {name} := FunctionalAdapter.build (@{decl})")
    return ("/- SPDX-License-Identifier: Apache-2.0 -/\nmodule\n" +
            "".join(f"public import {m}\n" for m in dict.fromkeys(imports)) + f"""
@[expose] public noncomputable section
open CertiFFI.Card.Entry {program().kernel}
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace {program().card}.Functional
""" + "\n".join(rules) + f"""
end {program().card}.Functional
end
""")
