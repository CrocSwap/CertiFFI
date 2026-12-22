# SPDX-License-Identifier: Apache-2.0
"""Specialize recorded edges to an indexed plan without changing block premises."""
from .program import program
import re

from .function_entry import lean_header, _camel_name, require


def _extras(k, coverage):
    token = f"theorem Coverage{k}.ofAccess "
    require(coverage.count(token) == 1, f"missing coverage {k}")
    args = coverage.split(token)[1].split(" :\n    Coverage", 1)[0]
    extra = re.findall(r"^    (\((?:read\d+|frame) : SpanAt P [^\n]+\))", args, re.M)
    extra = [re.sub(r"g\[(\d+)\]", r"(g.get ⟨\1, by decide⟩)", x) for x in extra]
    return "".join("\n    " + x for x in extra), "".join(" " + x[1:].split()[0] for x in extra)


def _edge(k, stem, raw, coverage, name, last):
    token = f"theorem {stem} "
    require(raw.count(token) == 1, f"missing edge {stem}")
    signature = raw.split(token)[1].split(" := by\n", 1)[0]
    old, sep, result = signature.partition(" :\n    RecordedContract plan E P ")
    args, cut, obligations = old.partition("\n    (align : Nat → Nat)")
    require(sep and cut and f"(placed : ∀ i < {last}," in obligations, "unexpected edge shape")
    params = re.findall(r"(?:^| )\((\w+) : ", args)
    require(params[:5] == ["E", "good", "det", "s₀", "base"] and "hOk" in params, "edge binders")
    extra = proof = ""
    if "(cover :" in obligations:
        extra, xs = _extras(k, coverage)
        proof = f"\n    (Coverage{k}.ofAccess ctx.stores hOk{xs})"
    return f"""
theorem Scope.{stem} {args}
    (ctx : Scope plan E P s₀ base){extra} :
    RecordedContract plan E P {result} :=
  {name}RecordedBlocks.{stem} {' '.join(params)} width{name}
    (fun i hi => ctx.rows i (Nat.lt_trans hi (by decide))) positive{proof}
"""


def placed_rows(name):
    """Use the common deck even when the imported selector is family-local."""
    listing = f"Gen.{name}.listing"
    return f"""  have rows := bound hc (l := {listing})
    (by repeat first | exact .head _ | apply List.Mem.tail)
  rw [select{name}] at rows
  intro i hi
  have row := rows i hi
  rw [Context.pc,ite_eq_right (Nat.ne_of_lt (show i < {listing}.count from hi)),hc] at row
  exact row"""


def emit_region_scope(plan, wrappers, coverage, *, deck):
    require(re.fullmatch(r"Indexed[A-Za-z0-9]*Deck", deck), "invalid scope deck")
    name = _camel_name(plan.spec.symbol)
    root = program().function + ".CTKernel.Gen."
    ns = root + name + "RecordedBlocks"
    imports = [program().card + ".Standalone." + name + "StoreCoverage", program().card + ".Standalone." + deck]
    edges = []
    for b in plan.blocks:
        file = f"{name}RecordedBlock{b.idx}"
        require(file + ".lean" in wrappers, f"missing recorded block {b.idx}")
        imports.append(root + file)
        for suffix in (("_taken", "_fall") if b.kind in ("cbz", "condBranch") else ("",)):
            edges.append(_edge(b.idx, f"block{b.idx}{suffix}", wrappers[file + ".lean"],
                               coverage, name, plan.returns[0]))
    return lean_header().replace(program().card + ".WindowFacts", "\npublic import ".join(imports)) + f"""
namespace {ns}
open {name} {name}Blocks CertiFFI.Card.Entry CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open {program().card}.Standalone.Indexed

structure Scope (plan : AccessPlan) (E : Env) (P : BitVec 64 → Prop) (s₀ : State) (base : BitVec 64) : Prop where
  stores : StoreCoverage E P s₀
  rows : ∀ i < count, plan (pcAt base i) = some (operands i,width{name} i)

open CT0Route in
theorem Scope.ofIndexed {{ctx : Context}} {{E : Env}} {{P : BitVec 64 → Prop}} {{s₀ : State}}
    {{base : BitVec 64}} (hc : ctx.base = Shared.base)
    (stores : StoreCoverage E P s₀) (atBase : Shared.base Gen.{name}.listing = base) :
    Scope (Indexed.access ctx) E P s₀ base := by
  subst base
  refine ⟨stores, ?_⟩
{placed_rows(name)}

private theorem positive : ∀ i < count, 0 < width{name} i := by
  have check : (List.range count).all (fun i => decide (0 < width{name} i)) = true := by decide +kernel
  exact fun i hi => of_decide_eq_true (List.all_eq_true.mp check i (List.mem_range.mpr hi))

variable {{plan : AccessPlan}} {{P : BitVec 64 → Prop}}
{''.join(edges)}
end {ns}
end
"""
