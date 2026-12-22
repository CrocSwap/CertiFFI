# SPDX-License-Identifier: Apache-2.0
"""Thread placed snapshot children into single-call segments of a tracked caller."""
from .program import program
from dataclasses import dataclass
import re

from .function_entry import _camel_name, require
from .record_source import PARAMS, _blocks, _common


@dataclass(frozen=True)
class Child:
    theorem: str
    base: str
    snap: str
    pre: str
    args: str
    post: str
    project: str = ""
    pointers: tuple[str, ...] = ()
    site: str = ""
    locate: str = ""


@dataclass(frozen=True)
class Children:
    sources: dict[str, str]
    owner: str
    parameters: str
    calls: dict[int, Child]
    reserve: int = 0
    apart: tuple[str, ...] = ()


def _site(site, rows, child, name):
    pc = site.pc
    require(rows[pc].tag == "bl" and len(rows[pc].fields) == 1,
            "child binding requires a linked direct call")
    imm = rows[pc].fields[0]
    target = f"(Gen.{_camel_name(site.child)}Blocks.pcAt {child.base} 0)"
    pre = "(fun x => x = v')" if child.pointers else f"(atSnap c.s₀ (linked (pcAt base {pc}) {child.snap}))"
    link = f"  site{pc} : BlSite E (pcAt base {pc}) {target} (Gen.{name}.words {pc}) {imm}#26\n"
    return link, f"""{child.pre} →
    ∀ u v', At E (pcAt base {pc}) u → atSnap c.s₀ {child.snap} u →
      BlPost u v' {imm}#26 → Run E 1 u v' → At E {target} v' →
      atSnap c.s₀ (linked (pcAt base {pc}) {child.snap}) v' →
      RecordedContract plan E P {target} (pcAt base {pc} + 4#64)
        {pre} (holds c.s₀ ({child.post}))
"""


def _proof(key, decl, site, child, names, params, name):
    pc = site.pc
    sig, sep, body = decl.partition(" := by\n")
    require(sep and f"pcAt base {pc}" in body and "(im : Image E base)" in sig,
            "expected a snapshot call over the caller image")
    sig = _common(sig.replace(f"theorem {key} ", f"theorem recorded_{key} ", 1), name)
    missing = " ".join("{" + b + "}" for b in params if not re.search(rf"\b{b.split()[0]}\b", sig))
    prefix = f"{PARAMS} {missing} (ctx : Scope plan E P c.s₀ base)\n    (children : ChildRuns plan E P base {names})"
    sig = sig.replace("(im : Image E base)", prefix + " (im : Image E base)", 1)
    rule = "snapshotCallExact" if child.pointers else "snapshotCallAt"
    call = f"""  have call := RecordedContract.{rule} (t := {child.snap}) (d := width{name} {pc})
    im.good im.det children.site{pc} (ctx.rows {pc} (by decide)) (by decide +kernel)
    (children.body{pc} {child.args})
  rw [show pcAt base {pc} + 4#64 = pcAt base {site.resume} by unfold pcAt; bv_omega] at call
"""
    if child.project:
        require(f"Contract E (pcAt base {pc}) (pcAt base {site.resume}) (atSnap " in decl,
                "projection requires a single direct call")
        body = call + f"""  refine RecordedContract.conseq (fun _ x => x) call ?_
  rintro z ⟨u,post,atU⟩
  exact ⟨u,{child.project},atU⟩"""
    else:
        before, found, rest = body.partition("  obtain ⟨imm,bl⟩ := ")
        _, cut, after = rest.partition("  rw [next] at call\n")
        require(found and cut and "Contract.seq (block" in after, "missing snapshot call composition")
        body = _blocks(_common(before + call + after, name), "ctx", lambda _: "")
    return sig + sep + body


def emit_children(plan, rows, children, *, plans=None):
    name = _camel_name(plan.spec.symbol)
    owner = f"{program().kernel}.{children.owner}"
    params = re.findall(r"\((\w+ : [^()]+)\)", children.parameters)
    require(" ".join(f"({b})" for b in params) == children.parameters, "bad child parameters")
    names = " ".join(b.split()[0] for b in params)
    imports = [program().kernel + "." + m for m in children.sources]
    imports += [f"{program().card}.Standalone.{name}Scope", "CertiFFI.Card.Entry.RecordedSnapshotCall"]
    text = "/- SPDX-License-Identifier: Apache-2.0 -/\nmodule\n"
    text += "".join(f"public import {m}\n" for m in imports)
    text += f"""
@[expose] public noncomputable section
open CertiFFI.Card.Entry CertiFFI.Card.Walk CertiFFI.Card.Walk.CalleeFrame
open {program().card}.Standalone.Indexed
open {program().kernel}.Gen.{name}RecordedBlocks (Scope)
namespace {owner}
open CertiFFI.Card Walk.OpStep Walk.Region OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle
open Gen.{name}Blocks
set_option autoImplicit false
structure ChildRuns (plan : AccessPlan) (E : Env) (P : BitVec 64 → Prop)
    (base : BitVec 64) {children.parameters} : Prop where
"""
    bindings, bodies = {}, {}
    sites = {s.pc: s for s in plan.bind(rows).sites}
    require(children.calls.keys() <= sites.keys(), "unknown child site")
    for pc, child in children.calls.items():
        require(child.theorem not in bindings, "duplicate call theorem")
        bindings[child.theorem] = (sites[pc], child)
        link, body = _site(sites[pc], rows, child, name)
        bodies[pc] = (sites[pc], body)
        text += link + f"  body{pc} : {body}"
    text += f"end {owner}\n"
    for source in children.sources.values():
        _, sep, body = source.partition("@[expose] public noncomputable section\n")
        require(sep and body.rstrip().endswith("\nend"), "missing module section")
        text += "section\n"
        for decl in re.split(r"(?m)^(?=\S)", body):
            if decl.startswith(("namespace ", "open ", "variable ", "set_option ", "section", "end")):
                text += decl.rstrip() + "\n"
                continue
            match = re.match(r"theorem (\w+) ", decl)
            if match and match[1] in bindings:
                site, child = bindings.pop(match[1])
                text += _proof(match[1], decl.rstrip(), site, child, names, params, name) + "\n"
    require(not bindings, "missing call theorem")
    result = {"Children": text + "end\n"}
    if any(b.pointers for b in children.calls.values()):
        from .record_local import emit_local
        result["Local"] = emit_local(plan, rows, children, plans, names, bodies)
    return result
