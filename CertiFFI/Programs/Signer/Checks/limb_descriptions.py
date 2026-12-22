# SPDX-License-Identifier: Apache-2.0
"""Shared parameter context for limb arithmetic invariants."""
from walk_gen.function_spec import Loop, LoopScope


def limb_loop(module, head, count, predicate, *, snapshot=False):
    root = "CertiFFI.Programs.Signer.Function.CTKernel."
    binders = (("s₀", "State"), ("a", "Limbs4"))
    bindings = (("rPtr", "z.p0"),)
    if snapshot:
        binders += (("g", "Vector VA 31"), ("V", "CertiFFI.Card.Walk.Bytes"))
        bindings += (("sp", "s₀.regs.SP_EL0"),)
    else:
        bindings += (("E", "FunctionEntry.env"), ("sp1", "s₀.regs.SP_EL0 - {frame}#64"))
    return Loop(head, count, predicate, scope=LoopScope(
        imports=(root + module,),
        opens=("CertiFFI.Math.Limbs4", root + module.rsplit(".", 1)[0]),
        binders=binders, bindings=bindings))
