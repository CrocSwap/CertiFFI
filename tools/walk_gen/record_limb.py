# SPDX-License-Identifier: Apache-2.0
"""Retain the original limb induction and record its blocks and reached calls."""
from .program import program
from dataclasses import dataclass
import re

from .function_entry import _camel_name, pointers, require
from .record_direct import _blocks
from .loop_bindings import Site


@dataclass(frozen=True)
class Limb:
    module: str
    source: str
    scalar: str
    incoming: bool = False


def _words(source, env):
    return re.sub(r"\b\w+\b", lambda m: env.get(m[0], m[0]), source)


def _address(plan, value):
    root, off = value
    if root is None:
        require(0 <= off < plan.depth, "non-local operand")
        return f"(s₀.regs.SP_EL0 - {plan.depth-off}#64)"
    names = {b.reg: b.name for b in plan.spec.buffers if b.reg is not None}
    require(off == 0 and root in names, "unknown external pointer")
    return names[root]


@dataclass(frozen=True)
class LimbField:
    site: Site
    signature: str
    registers: tuple[tuple[str, int, str], ...]
    bounded_index: bool = False


def _field(plan, rows, site, helper, params):
    """Specialize the tracked call interface to this site's entry and windows."""
    pc = site.pc
    sig = helper.partition(" := by\n")[0]
    match = re.search(r"BlSite E (\w+) \w+\)\s+\(\w+\s+: \w+CalleeContract E \w+ ([^)]+)\)", sig)
    require(match, "missing helper contract")
    old = match[2].split()
    require(len(old) == len(params), "callee arity")
    env = dict(zip(old, params))
    env[match[1]] = f"(pcAt base {pc})"
    _, sep, rest = sig.partition("(s₀ s_entry : State)")
    require(sep and rest.count("Contract E ") == 1, "missing helper anchor")
    premises = rest.partition("Contract E ")[0]
    operands = re.findall(r"\((\w+) : gprAt s_entry (\d+) = (\w+)\)", premises)
    require([int(i) for _, i, _ in operands] == list(range(len(operands)))
            and len(operands) == premises.count("gprAt s_entry "), "incomplete limb arguments")
    args = {int(i): x for _, i, x in operands if x.endswith("Ptr")}
    require(len(set(args.values())) == len(args), "ambiguous operand name")
    regs = pointers(plan.spec, rows, pc, plan.depth)
    require(args and args.keys() <= regs.keys(), "missing operand address")
    env.update({x: _address(plan, regs[i]) for i,x in args.items()})
    explicit = re.match(r" \((\w+Ptr \w+Ptr)( \w+)? : BitVec 64\)", rest)
    supplied = ""
    if explicit:
        require(set(explicit[1].split()) <= env.keys(), "unbound explicit operand")
        supplied = "".join(" " + env[x] for x in explicit[1].split())
        rest = (f" ({explicit[2].strip()} : BitVec 64)" if explicit[2] else "") + rest[explicit.end():]
    implicit = " {idx : BitVec 64}" if "idx : BitVec 64}" in sig else ""
    rest = _words(rest, env).replace("Contract E ", "RecordedPath plan E data ")
    signature = (f"(s_entry : State){implicit}\n"
                 f"    (sp : s_entry.regs.SP_EL0 = s₀.regs.SP_EL0 - {plan.spec.frame}#64)" + rest)
    registers = tuple((h, int(i), env.get(x, x)) for h, i, x in operands)
    return LimbField(site, signature, registers, "(hidx : idx.toNat < 16)" in sig), supplied


def _sites(plan, rows, source, main):
    edges = dict(re.findall(r"\((\w+)\s+: \w+CalleeContract E \w+ ([^)]+)\)", main))
    require(edges, "missing child contracts")
    kinds = re.findall(r"\{([^{}]+ : (?:Nat|BitVec 64 → [^{}]+))\}", main)
    kinds = [x for x in kinds if any(x.startswith(p+" ") for e in edges.values() for p in e.split()[-2:])]
    names = [n for x in kinds for n in x.split(" : ")[0].split()]
    # Only external addresses actually consumed by the child are parameters.
    external = set()
    fields = []
    for site in plan.bind(rows).sites:
        require(site.head is not None, "limb call outside induction")
        pc, child = site.pc, site.child
        key = "call_" + child.removeprefix("ct_")
        token = "private theorem " + key + " "
        require(source.count(token) == 1, "missing typed child helper")
        helper = source.split(token,1)[1]
        pattern = rf"\b{key} good det sites\.bl{pc} (\w+) s₀ (\w+')"
        use = re.search(pattern, source)
        require(use and use[1] in edges, "missing child use")
        field, actual = _field(plan, rows, site, helper, edges[use[1]].split())
        fields.append(field)
        external.update(addr for _, _, addr in field.registers
                        if any(b.reg is not None and b.name == addr for b in plan.spec.buffers))
        frame = re.search(r"\b(hFr\w+')\.walk", source[use.end():])
        require(frame and source.startswith(actual,use.end()), "inconsistent reached address")
        replacement = f"calls.bl{pc} {use[2]} {frame[1]}.sp"
        source = source[:use.start()] + replacement + source[use.end()+len(actual):]
    params = "".join(f" ({x})" for x in kinds) + "".join(f" ({x} : BitVec 64)" for x in sorted(external))
    applied = (*names, *sorted(external))
    data = f"""
structure Children [FieldLaw Fp] (plan : AccessPlan) (E : Env) (data : BitVec 64 → Prop)
    (s₀ : State) (base : BitVec 64){params} : Prop where
"""
    data += "".join(f"  bl{f.site.pc} {f.signature}\n" for f in fields)
    return source, data, applied, edges, fields


def _reads(plan, rows, key):
    extra = {plan.blocks[-1].idx: " route.frame"}
    for b in plan.blocks[:-1]:
        for i in range(b.start,b.end):
            if rows[i].tag != "ldrU":
                continue
            sf, imm, rn, _ = rows[i].fields
            off = imm * 8
            require(sf == 1 and b.idx not in extra and off+8 <= key.size, "unexpected limb load")
            if not b.idx:
                require(rn == key.reg, "wrong initial scalar pointer")
                proof = f"(gprAt_eq_getElem (s := s₀) (i := {rn}) (by decide)).symm.trans hg{rn}"
            else:
                proof = f"hg{rn}"
            extra[b.idx] = (f" (route.key.subspan {off} (by decide) "
                            f"(congrArg (fun x => x + BitVec.ofNat 64 {off}) ({proof})) (by decide) (by decide))")
    require(len(extra) == len(plan.spec.loops)+1, "missing limb read")
    return extra

def emit_limbs(plan, rows, spec, *, plans=None):
    """Record the induction, exposing just the scheduled reached child runs."""
    from .record_limb_entry import emit_limb_entry
    key, = [b for b in plan.spec.buffers if b.name == spec.scalar]
    require(key.size == 8 * len(plan.spec.loops) and len(plan.returns) == 1, "bad limb layout")
    parent = _camel_name(plan.spec.symbol)
    base = program().kernel + ".EC"
    ns = base + ".Recorded" + parent
    _, sep, content = spec.source.partition("namespace " + base + "\n")
    require(sep, "missing limb namespace")
    content, sep, _ = content.rpartition("\nend " + base)
    prefix, cut, body = content.partition("\nprivate ")
    require(sep and cut, "missing limb helpers")
    opens = "\n".join(line for line in prefix.splitlines()
                      if line.startswith(("open ", "set_option ", "attribute ")))
    body = "\nprivate " + body
    theorem = "theorem " + plan.spec.symbol + "_contract "
    require(body.count(theorem) == 1, "bad contract export")
    main = body.split(theorem)[1].split(" := by")[0]
    body, fields, params, edges, sites = _sites(plan, rows, body, main)
    # Their new signatures live in Children. Keep pure state lemmas unchanged.
    chunks = re.split(r"(?m)(?=^(?:private )?(?:theorem|structure|def) )", body)
    lifted = []
    window = f"(route : Windows plan E data s₀ base {key.name})"
    children = f"(calls : Children plan E data s₀ base {' '.join(params)})"
    for d in chunks:
        if d.startswith("private theorem call_"):
            require("stepBlCall" in d, "unrecognized child helper")
            continue
        if "Contract E " not in d:
            lifted.append(d)
            continue
        d, n = re.subn(r"\n +\(\w+\s+: \w+CalleeContract E [^)]+\)", "", d)
        require(n in (0,len(edges)), "incomplete callee set")
        extra = window + (" " + children if n else "")
        if d.startswith(theorem):
            binders = re.search(r"∀ \(s₀ : State\) \((retPC [^:]+) : BitVec 64\)", d)
            require(binders, "missing entry tuple")
            d = d.replace(binders[0], binders[0] + " " + extra)
            intro = "intro s₀ " + binders[1]
            d = d.replace(intro, intro + " route calls")
        else:
            d, count = re.subn(r"\(s₀( s)? : State\)", lambda m:
                       "(s₀ : State) " + extra + (" (s : State)" if m[1] else ""), d, count=1)
            require(count == 1, "missing entry anchor")
        d = d.replace("sites " + " ".join(edges) + " s₀ ", "sites s₀ route calls ")
        d = re.sub(r"(hCode(?: hRetCode)? s₀) ", r"\1 route ", d)
        d = d.replace("stepRetSnap good det hRetCode",
                    f"RecordedPath.ret (scope := data) good det (route.scope.rows {plan.returns[0]} (by decide)) hRetCode")
        lifted.append(d.replace("Contract E ", "RecordedPath plan E data "))
    result = _blocks("".join(lifted), plan, extras=_reads(plan, rows, key))
    require(result.count("RecordedPath.ret ") == 1 and result.count("calls.bl") == len(plan.calls)
            and not re.search(r"\b(?:Contract|stepBlCall|stepRetSnap|\w+CalleeContract)\b", result),
            "incomplete limb lifting")
    section = f"""@[expose] public noncomputable section
namespace {ns}
{opens}
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open {program().kernel}.Gen.{parent}RecordedBlocks (Scope)
set_option maxRecDepth 40000
"""
    modules = {"Limbs": f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {program().kernel}.{spec.module}
public import CertiFFI.Card.Entry.RecordedPath
public import {program().card}.Standalone.{parent}Scope

{section}
structure Windows (plan : AccessPlan) (E : Env) (data : BitVec 64 → Prop)
    (s₀ : State) (base keyPtr : BitVec 64) : Prop where
  scope : Scope plan E data s₀ base
  key : SpanAt data keyPtr {key.size} 8
  frame : SpanAt data (s₀.regs.SP_EL0 - {plan.spec.frame}#64) {plan.spec.frame} 16
{fields}
variable {{plan : AccessPlan}} {{data : BitVec 64 → Prop}}
{result.rstrip()}

end {ns}
end
"""}
    if spec.incoming:
        from .record_limb_calls import emit_limb_calls
        modules.update(emit_limb_calls(plan, spec, plans, section, params, sites))
    modules["LimbEntry"] = emit_limb_entry(plan, spec, attached=spec.incoming)
    return modules
