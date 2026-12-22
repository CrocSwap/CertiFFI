# SPDX-License-Identifier: Apache-2.0
"""Expose the exact body and RET cost of a scalar child to a caller."""
from .program import program
from .encodings import require
from .function_entry import lean_header, _camel_name


def emit_scalar_chain(plan, plans, rows):
    """Preserve the count already proved by the leaf or counted scalar producer."""
    spec = plan.spec
    name = _camel_name(spec.symbol)
    ns = f"{program().card}.Standalone.{name}"
    require(len(plan.returns) == 1 and plan.returns[0] == len(rows) - 1
            and rows[-1].tag == "ret", "expected one final RET")
    require(spec.buffers and spec.result == (spec.buffers[0].name,)
            and spec.buffers[0].reg == 0 and spec.buffers[0].writable
            and spec.buffers[0].size == 32, "expected a scalar limb result at X0")
    cost = target = ""
    if plan.calls:
        require(len(plan.calls) == 1 and len(spec.loops) == 1, "expected a single counted call")
        pc, child = plan.calls[0]
        require(0 <= pc < len(rows) and rows[pc].tag == "bl" and child in plans
                and plans[child].spec.symbol == child, "missing counted child")
        target = f"    (target : Standalone.{_camel_name(child)}.Placed plan)\n"
        proof = "  exact internalReturn k good det code h clear low cont rows target bl start"
    else:
        require(not spec.loops and len(plan.blocks) == 1 and plan.depth == spec.frame
                and len(spec.buffers) == 3 and all(r.flow == "next" for r in rows[:-1]),
                "expected a straight binary leaf")
        cost = f"def bodyCost (_z : Args) : Nat := {plan.returns[0]}\n\n"
        proof = """  obtain ⟨_,_,_,t,_,run,_,_,last,out,ret,log⟩ :=
    liveReturn k good det code h clear low cont rows bl start
  exact ⟨t,run.append last,out,ret,log⟩"""
    return lean_header().replace(f"{program().card}.WindowFacts", ns+"Scalar") + f"""
namespace {ns}
open CertiFFI.Card.Entry OSWitness.Linux

{cost}theorem chainReturn {{z : Args}} {{s₀ : State}} {{E : Env}} {{P : VA → Prop}}
    {{plan : AccessPlan}} {{u : State}} {{imm : BitVec 26}}
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (h : Ready E P z s₀) (clear : Live.Clear z.lr)
    (low : z.lr.toNat < 2^55) (cont : ∃ w, E.code z.lr w) (rows : Placed plan)
{target}    (bl : BlPost u s₀ imm) (start : At E (Live.loc 0) s₀) :
    ∃ t, Run E (bodyCost z+1) s₀ t ∧ At E z.lr t ∧ Returns E P z.p0 z.stack {plan.depth} u t ∧
      Recorded plan E P (bodyCost z+1) s₀ t := by
{proof}

end {ns}
end
"""
