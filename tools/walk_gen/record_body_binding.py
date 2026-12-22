# SPDX-License-Identifier: Apache-2.0
"""Lift the tracked final result projections and their joint entry witness."""
from .program import program
from dataclasses import dataclass
import re

from .function_entry import _camel_name, require
from .record_source import PARAMS, _common
from .record_sites import _once


@dataclass(frozen=True)
class BodyBinding:
    symbol: str
    projection: str
    worker: str
    entry: str


@dataclass(frozen=True)
class BodyBindings:
    sources: dict[str, str]
    bodies: tuple[BodyBinding, ...]
    pair: str


def _tracked(sources, key):
    """Keep namespaces and binders, and select exactly the requested proof."""
    matches = []
    for src in sources.values():
        _, sep, section = src.partition("@[expose] public noncomputable section\n")
        require(sep and section.rstrip().endswith("\nend"), "bad projection section")
        context, previous = [], ""
        for item in re.split(r"(?m)^(?=\S)", section):
            item = item.rstrip()
            if item.startswith(("end ", "section ", "omit ")):
                context.clear()
            if item.startswith(("namespace ", "open ", "variable ", "set_option ")):
                context.append(item)
            if item.startswith(f"theorem {key} "):
                require(not any(x in item for x in ('"', "--", "/-", chr(96))), "unexpected projection syntax")
                require(context and context[0].startswith("namespace ") and
                        sum(d.startswith("namespace ") for d in context) == 1, "bad projection namespace")
                ns = context[0].split()[1]
                if previous.startswith("include "):
                    context.append(previous)
                matches.append(("\n".join(context), item, ns))
            previous = item
    require(len(matches) == 1, "missing or ambiguous projection: " + key)
    return matches[0]


_GRANTS = {
    "scalar": ("hsc", "sc", "by unfold BodyEnv.scalar; decide +kernel"),
    "point": ("hb", "b", "by unfold BodyEnv.point; decide +kernel"),
    "key": ("hk", "c.init.g[1]", "rfl"),
    "msg": ("hm", "c.init.g[2]", "rfl"),
    "sp": ("hsp", "c.sp", "rfl"),
}


def _grant_binders():
    for role, (binder, lhs, _) in _GRANTS.items():
        yield role, binder, f"({binder} : {lhs} = world.{role})"


def body_grants(scalar, point, inputs):
    """Use the entry projection's binder order at each nested snapshot."""
    targets = {"scalar": scalar, "point": point, "key": inputs, "msg": inputs, "sp": inputs}
    return {decl: list(targets[role]) for role, _, decl in _grant_binders()}


def _projection_context(pre, decl):
    """A name introduced by the proof must not leak in as a section argument."""
    header, _, proof = decl.partition(" := by")
    local = {n for row in re.findall(r"(?m)^  intro ([\w ]+)$", proof) for n in row.split()}
    local.difference_update(re.findall(r"\b\w+\b", header))

    def prune(match):
        names = [n for n in match[1].split() if n not in local]
        return "{" + " ".join(names) + " : " + match[2] + "}" if names else ""

    lines = []
    for line in pre.splitlines():
        if line.startswith("variable "):
            line = re.sub(r"\{([\w ]+) : ([^{}]+)\}", prune, line).rstrip()
            if line == "variable":
                continue
        lines.append(line)
    return "\n".join(lines)


def _project(sources, binding):
    name = _camel_name(binding.symbol)
    pre, decl, ns = _tracked(sources, binding.projection)
    pre = _projection_context(pre, decl)
    args = f"{PARAMS}\n    (scope : Gen.{name}RecordedBlocks.Scope plan E P c.s₀ base)\n"
    args += "    (world : BodyEnv plan E P c.s₀ base)"
    actual = ["scope", "world"]
    for _, binder, grant in _grant_binders():
        args += f"\n    {grant}"
        actual.append(binder)
    key = binding.projection
    decl = _once(decl, f"theorem {key} ", f"theorem recorded_{key} {args}\n    ")
    alias = re.findall(r"\n    (\w+) E base c := by", decl)
    require(len(alias) == 1, "missing body predicate")
    pred, = alias
    decl = _once(decl, f"{pred} E base c := by", f"Recorded{pred} plan E P base c := by")
    decl = _once(decl, " " + binding.worker + " ", f" recorded_{binding.worker} {' '.join(actual)} ")
    decl = _common(decl, name)
    require(not re.search(r"\bContract\b", decl), "unlifted result projection")
    return f"{pre}\n{decl}\nend {ns}\n", pred, ns


def _entry_head(decl, key):
    decl = _once(decl, f"theorem {key} ", f"theorem recorded_{key} {{route : CT0Route.Context}} "
                 "(hc : route.base = Shared.base)\n    ")
    entry = "(x : CtSignX witnessLayout a witnessImage F sk msg nd r k s)"
    return _once(decl, entry + " :", entry + """
    (p : Permissions (imageEnv witnessLayout a witnessImage)
      ((entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd).inner (envBase witnessLayout))) :""")


def _entry(sources, binding, pred, expected_ns):
    pre, decl, ns = _tracked(sources, binding.entry)
    require(ns == expected_ns, "entry and body namespaces differ")
    name = _camel_name(binding.symbol)
    decl = _entry_head(decl, binding.entry)
    decl = _once(decl, f"{pred} (imageEnv witnessLayout a witnessImage)",
                 f"Recorded{pred} (Indexed.access route) (imageEnv witnessLayout a witnessImage)\n"
                 "      (ctDataScope witnessLayout a)")
    args = ["scope", "world"]
    for _, _, value in _GRANTS.values():
        args.append(value if value == "rfl" else f"({value})")
    step = f"  exact {binding.projection} hp cl ha hs"
    return pre + "\n" + _once(decl, step, f"""  let grant := LocalFrame.ofEntry hc (Secp.spec hp cl ha hs) ctx x p
  let world := BodyEnv.ofFrame k grant
  have scope := Gen.{name}RecordedBlocks.Scope.ofIndexed hc grant.stores
    (by decide +kernel : Shared.base Gen.{name}.listing = witnessLayout.textBase + innerUnit)
  exact recorded_{binding.projection} hp cl ha hs {' '.join(args)}""") + f"\nend {ns}\n"


def _pair(spec):
    pre, decl, ns = _tracked(spec.sources, spec.pair)
    decl = _entry_head(decl, spec.pair)
    decl = _once(decl, "Bodies (imageEnv witnessLayout a witnessImage)",
                 "RecordedBodies (Indexed.access route) (imageEnv witnessLayout a witnessImage)\n"
                 "      (ctDataScope witnessLayout a)")
    for b in spec.bodies:
        decl = _once(decl, f"{b.entry} hf hs ctx x", f"recorded_{b.entry} hf hs hc ctx x p")
    return f"{pre}\n{decl}\nend {ns}\n"


def emit_body_binding(plan, spec, children):
    """No extra witness for the linked entry beyond its existing permissions."""
    require(spec.sources and all(re.fullmatch(r"[A-Za-z]\w*(?:\.[A-Za-z]\w*)*", m)
                                 for m in spec.sources), "bad body module")
    require(children.calls.keys() <= dict(plan.calls).keys() and
            len(dict(plan.calls)) == len(plan.calls), "unlinked or duplicate local call")
    require(re.fullmatch(r"[A-Za-z]\w*(?:\.[A-Za-z]\w*)*", children.owner), "bad local namespace")
    require(all(re.fullmatch(r"[A-Za-z]\w*", ident)
                for b in spec.bodies for ident in (b.projection, b.worker, b.entry, spec.pair)),
            "bad body binding identifier")
    targets = [callee for pc, callee in plan.calls if pc not in children.calls]
    require(targets and sorted(targets) == sorted(b.symbol for b in spec.bodies)
            and len(set(targets)) == len(targets), "body bindings disagree with linked sites")
    ns = program().kernel + "." + children.owner
    name = _camel_name(plan.spec.symbol)
    imports = [program().kernel + "." + m for m in spec.sources]
    imports += [program().card + ".Standalone." + name + "EntryReturn", program().card + ".Standalone.BodyEnv"]
    imports += [program().card + ".Standalone." + _camel_name(child) + "Snapshot" for child in targets]
    text = "/- SPDX-License-Identifier: Apache-2.0 -/\nmodule\n"
    text += "".join(f"public import {m}\n" for m in imports)
    text += f"""
@[expose] public noncomputable section
open CertiFFI.Card.Entry {program().card} {program().card}.Standalone
namespace {ns}
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine OSWitness.Linux
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def BodyEnv.ofFrame {{plan : AccessPlan}} {{a : CtSignArgs}} {{c : Call}} {{tab : Table}}
    (k : LinuxK)
    (g : LocalFrame plan (imageEnv witnessLayout a witnessImage) (ctDataScope witnessLayout a)
      (innerBase witnessLayout) Linked.scalarBase c tab) :
    BodyEnv plan (imageEnv witnessLayout a witnessImage) (ctDataScope witnessLayout a) c.s₀
      (witnessLayout.textBase + Linked.innerUnit) where
  index := g.index
  placed := g.placed
  common := g.common
  linkedBase := Linked.innerLocation.symm
  k := k
  code := g.code
  memory := g.memory
  sep := g.sep
  stores := g.stores
  table := by
    refine ⟨by decide +kernel, by decide +kernel, ?_⟩
    intro i hi
    refine .inl ⟨witnessLayout.gTableOff + 72 + i, ?_, ?_⟩
    · have fit := witnessLayout.gTable_in
      omega
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  sp := c.sp
  key := c.init.g[1]
  msg := c.init.g[2]
  frame := g.frame
  spanKey := g.span1
  spanMsg := g.span2

end {ns}
"""
    _, _, pair_owner = _tracked(spec.sources, spec.pair)
    require(pair_owner.startswith(ns + "."), "pair outside calling namespace")
    for binding in spec.bodies:
        code, pred, owner = _project(spec.sources, binding)
        require(owner.startswith(ns + "."), "body outside calling namespace")
        text += "\n" + code + "\n" + _entry(spec.sources, binding, pred, owner)
    return text + "\n" + _pair(spec) + "end\n"
