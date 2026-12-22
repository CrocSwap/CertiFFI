# SPDX-License-Identifier: Apache-2.0
"""Interface at the entry to the final straight-line block."""
from .program import program
from .function_entry import lean_header, _camel_name
from .encodings import require, signed


def saved_offset(plan, rows):
    saves = [(row.tag, signed(row.fields[1], 7) * 8)
             for row in rows[:plan.blocks[0].end]
             if row.tag in ("stp", "stpPre") and row.fields[2:] == (30, 31, 29)]
    require(len(saves) == 1, "expected a single FP/LR slot")
    tag, off = saves[0]
    return plan.depth + off - (0 if tag == "stpPre" else plan.spec.frame)


def emit_tail(plan, rows, *, live=False):
    name = _camel_name(plan.spec.symbol)
    ns = f"{program().card}.Standalone.{name}"
    header = lean_header().replace(f"public import {program().card}.WindowFacts",
        f"public import {program().card}.Standalone.{name}Prefix\n"
        f"public import {program().card}.Standalone.{name}{'Live' if live else 'Placement'}\n"
        f"public import {program().card}.RecordedReturn")
    saved = saved_offset(plan, rows)
    sp = plan.depth - plan.spec.frame
    destinations = {r.fields[3] for r in rows[plan.blocks[-1].start:]
                    if r.tag == "stp" and r.fields[3] != 31}
    require(len(destinations) <= 1, "need multiple live output bindings")
    text = header + f"""
namespace {ns}
open IsaWitness.Std.Translate

structure Tail (P : VA → Prop) (z : Args) (s₀ t : State) : Prop where
  mem : Mapped P t
  sp : t.regs.SP_EL0 = z.stack + {sp}#64
  saved : SavedPair (el0ReadByte? (seeReset t)) (z.stack + {saved}#64) s₀.regs.gpr[29] z.lr
"""
    for r in destinations:
        text += f"  dst : t.regs.gpr[{r}] = z.p0\n"
    return text + f"end {ns}\nend\n"
