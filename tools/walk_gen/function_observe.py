# SPDX-License-Identifier: Apache-2.0
"""Project a reached entry and read all outputs under an independent snapshot anchor."""
from .program import program
from .active_buffers import active_premise
from .function_entry import lean_header, _camel_name, active, expr


def emit_observe(plan):
    spec = plan.spec
    name = _camel_name(spec.symbol)
    ns = f"{program().card}.Standalone.{name}"
    hdr = lean_header().replace(f"{program().card}.WindowFacts", f"{ns}Entry\npublic import {ns}Calls")
    fields = [("sp", f"v.sp = a.stack + {plan.depth}#64"), ("lr", "v.g[30] = a.lr")]
    for buf in active(spec):
        r = buf.reg
        if r is not None:
            prop = active_premise([buf], f"v.g[{r}] = a.p{r}")
            fields.append((f"reg{r}", expr(prop, spec)))
    for sc in spec.scalars:
        r = sc.reg
        fields.append((f"scalar{r}", f"v.g[{r}].extractLsb' 0 {sc.bits} = a.x{r}"))
        if sc.domain != "True":
            fields.append((f"domain{r}", expr(sc.domain, spec)))
    out = hdr + f"""
namespace {ns}

structure SnapshotArgs (P : VA → Prop) (a : Args) (v : StateSnap) : Prop where
  filled : Filled P v.V
"""
    for key, term in fields:
        out += f"  {key} : {term}\n"
    out += """
variable {E : Env} {P : VA → Prop} {a : Args} {s₀ s t : State} {v : StateSnap}

theorem Ready.snapshot (h : Ready E P a s) (atS : atSnap s₀ v s) :
    SnapshotArgs P a v := by
  constructor
  · intro q hq
    rw [← atS.2.2.2.2 q (h.memory.low q hq)]
    exact h.memory.present q hq
"""
    for key, term in fields:
        if key.startswith("domain"):
            out += f"  · exact h.{key}\n"
        else:
            eq = "atS.2.2.1" if key == "sp" else "atS.2.1"
            out += f"  · simpa only [{eq}] using h.{key}\n"
    if spec.result:
        memory = any(b.name in spec.result for b in active(spec))
        arg = "a " if memory else ""
        use = "h fill " if memory else ""
        out += f"""
theorem Ready.observeRun {{n : Nat}} (h : Ready E P a s) (run : Run E n s t)
    (last : atSnap s₀ v t) (fill : Filled P v.V) :
    Mapped P t ∧ Observed {arg}t (results {arg}v) := by
  have here : atSnap s v t := ⟨run.walk,last.2⟩
  exact ⟨h.memory.atSnapshot here fill,observe {use}here⟩
"""
    return out + f"\nend {ns}\nend\n"
