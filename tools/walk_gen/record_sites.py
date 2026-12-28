# SPDX-License-Identifier: Apache-2.0
"""Lift a tracked snapshot body interface and its call/return composition."""
from .program import program
import re

from .function_entry import _camel_name, require


def plain_guard(word: str) -> str:
    return f"{word}.extractLsb' 12 20 ≠ 0xD69F0#20"


def _once(src, old, new):
    require(src.count(old) == 1, "missing or ambiguous site step: " + old[:48])
    return src.replace(old, new)


def _through(src):
    """Preserve the tracked result projection, flag weakening and saved LR."""
    src = _once(src, "theorem through ", """theorem recorded_through {plan : AccessPlan} {scope : BitVec 64 → Prop}
    {d r : Nat} """)
    src = _once(src, """(bl : Link E pc start imm)
    (target : E.code start w) (low : start.toNat < 2^55)""", f"""(site : BlSite E pc start w imm)
    (callRow : plan pc = some (.bl imm,d)) (plain : {plain_guard('w')})
    (retRow : plan finish = some (.ret retX30Fields,r))""")
    src = _once(src, "apply Walk.OpStep.call good det bl target low",
                "apply RecordedContract.snapshotCall good det site callRow plain")
    src = _once(src, "(returnThroughLR (P := ", "(RecordedContract.returnThroughLR (A := ")
    src = _once(src, "good det ret resume small", "good det retRow ret resume small")
    src = re.sub(r"\bContract E ", "RecordedContract plan E scope ", src)
    return re.sub(r"\bContract\.", "RecordedContract.", src)


def _route(name, child, field, pc, ret):
    listing = f"Gen.{child}.listing"
    return f"""    have site := code.bl Standalone.{name}.bl_{pc}
    unfold Standalone.{name}.pc_{pc} at site
    rw [callerBase, {field}Base] at site
    have last := Indexed.bound hc (l := {listing})
      (by repeat first | exact .head _ | apply List.Mem.tail) {ret} (by decide)
    rw [CT0Route.Context.pc, ite_eq_right (Nat.ne_of_lt
      (by decide : {ret} < {listing}.count)), hc, {field}Base] at last"""


def emit_sites(plan, sources, plans, sites):
    """Use the actual linked caller schedule and each child's unique RET."""
    require(len(sources) == 1 and plans, "expected a tracked body module and child schedules")
    (module, src), = sources.items()
    require(re.fullmatch(r"[A-Za-z]\w*(?:\.[A-Za-z]\w*)*", module), "invalid site module")
    name = _camel_name(plan.spec.symbol)
    _, sep, section = src.partition("@[expose] public noncomputable section\n")
    header, _, _ = section.partition("\n\nnamespace ")
    require(sep and header.startswith("namespace ") and header != section, "missing body namespace")
    ns = header.splitlines()[0].split()[1]
    decls = [d.rstrip() for d in re.split(r"(?m)^(?=\S)", section)]

    def decl(prefix):
        ds = [d for d in decls if d.startswith(prefix)]
        require(len(ds) == 1, "expected one " + prefix)
        return ds[0]

    bodies = decl("structure Bodies ")
    bodies = _once(bodies, "structure Bodies (E : Env) ",
                   "structure RecordedBodies (plan : AccessPlan) (E : Env) (P : BitVec 64 → Prop) ")
    bodies = bodies.replace("Contract E ", "RecordedContract plan E P ")
    through = _through(decl("theorem through "))
    composed = decl("theorem composed ")
    targets = {site.pc: site.child for site in sites}
    require(len(targets) == len(sites), "duplicate call site")
    fields = re.findall(r"^  (\w+) : ∀ ", bodies, re.M)
    require(fields and len(set(fields)) == len(fields) == bodies.count("RecordedContract plan E P "),
            "unexpected body fields")
    bases, used = [], set()
    for field in fields:
        call = f"    obtain ⟨imm,bl⟩ := l.{field}\n"
        part = composed.partition(call)[2].split("\n  · intro ", 1)[0]
        at = re.search(r"have args := \w+\.link \(pcAt base (\d+)\)", part)
        require(at and f"bodies.{field} " in part, "missing linked argument")
        pc = int(at[1])
        require(pc in targets and pc not in used and targets[pc] in plans, "unknown or repeated site")
        used.add(pc)
        child = _camel_name(targets[pc])
        returns = plans[targets[pc]].returns
        require(len(returns) == 1 and f"Gen.{child}.words {returns[0]} = Branch.RET.encode " in part,
                "body return disagrees with child schedule")
        ret, = returns
        bases.append(f"    ({field}Base : Shared.base Gen.{child}.listing = base)")
        composed = _once(composed, call, _route(name, child, field, pc, ret) + "\n")
        step = f"refine through im.good im.det bl l.{field}Entry l.{field}Low ret resume low body"
        composed = _once(composed, step, f"""refine recorded_through im.good im.det site (scope.rows {pc} (by decide))
      (by decide +kernel) last ret resume low body""")
    require(used == targets.keys(), "unused body site")
    composed = _once(composed, "theorem composed ", f"""theorem recorded_composed {{route : CT0Route.Context}} {{P : BitVec 64 → Prop}}
    (hc : route.base = Shared.base) (code : LinkedCode E)
    (callerBase : Shared.base Gen.{name}.listing = base)
""" + "\n".join(bases) + """
    (scope : Scope (Indexed.access route) E P c.s₀ base)
    """)
    composed = _once(composed, "(bodies : Bodies E base c) : Sites E base c",
                     """(bodies : RecordedBodies (Indexed.access route) E P base c) :
    RecordedSites (Indexed.access route) E P base c""")
    require(not re.search(r"\bContract\b|\bthrough\b|(?<!\.)\breturnThroughLR\b", bodies+through+composed),
            "unlifted snapshot composition")
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {program().kernel}.{module}
public import {program().card}.LivePlacement
public import {program().card}.Standalone.{name}Calls
public import {program().card}.Standalone.{name}Assembly
public import CertiFFI.Card.Entry.RecordedSnapshotCall

@[expose] public noncomputable section
{header}
open CertiFFI.Card.Entry CertiFFI.Card.Walk.CalleeFrame IsaWitness.Release.Export.Walk.CalleeFrame
open {program().card} {program().card}.Standalone
open {program().kernel}.Gen.{name}RecordedBlocks (Scope)

{bodies}

{decl('variable {E : Env}')}

{through}

{composed}

end {ns}
end
"""
