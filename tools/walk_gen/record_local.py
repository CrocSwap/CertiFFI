# SPDX-License-Identifier: Apache-2.0
"""Discharge reached scalar snapshots directly from a caller's local frame."""
from .program import program
import re

from .function_entry import lean_header, _camel_name, pointers, require
from .record_leaf_walk import leaf_walk, leaf_finish


def _ready(plan, rows, pc, spec, bind, inputs):
    require(not spec.scalars and len(spec.buffers) == len(bind.pointers) and bind.snap == "t",
            "expected fixed snapshot operands")
    regs = pointers(plan.spec, rows, pc, plan.depth)
    vals, facts = ["c.sp", "lr"], []
    for b, eq in zip(spec.buffers, bind.pointers):
        r, n, d = b.reg, b.size, b.align
        require(r in regs and b.active == "True" and isinstance(n, int), "unknown scalar window")
        src, delta = regs[r]
        facts.append(f"Standalone.arg bp {r} (by decide) "
                     f"(by rw [atU.2.1]; exact {eq})")
        if src is None:
            off = delta - (plan.depth - plan.spec.frame)
            require(0 <= off and off+n <= plan.spec.frame and off % d == 0, "bad local span")
            vals.append(f"(c.sp + {off}#64)")
            facts += [f"ctx.frame.subspan {off} (by decide) rfl (by decide) (by decide)",
                      f"Apart.slot ctx.frame {off} (by decide) (by decide)"]
            if b.writable:
                facts.append(f"slices (p.locals.carry snap.1) {off} (by decide)")
        else:
            require(not b.writable and not delta, "expected forwarded input")
            inputs[src,n,d] = None
            vals.append(f"c.init.g[{src}]")
            facts += [f"ctx.span{src}", f"ctx.apart{src}"]
    child = _camel_name(spec.symbol)
    return f"""  let z : {child}.Args := ⟨{','.join(vals)}⟩
  have ready : {child}.Ready E P z s := by
    refine ⟨?_,Standalone.link bp st.1,?_,?_,ctx.memory.walk ctx.sep snap.1,?_{',?_'*(len(facts)-1)}⟩
    · rw [bp.sp,atU.2.2.1,h.sp]; exact (BitVec.add_zero _).symm
    · simpa using ((p.locals.carry snap.1).slice 0 0 (by decide))
    · exact ctx.frame.subspan 0 (by decide) (by simp [z]) (by decide) (by decide)
""" + "".join(f"    · exact {f}\n" for f in facts)


def _functional(source, bind, leaf):
    """Reuse caller input proofs and the existing pre-return scalar theorem."""
    body = source.split("theorem "+bind.theorem+" ",1)[1].split(" := by\n",1)[1].split("\n\n",1)[0]
    code = "(stopAt_safe im.good lr) (stopAt_det im.det lr) (clear.code ctx.code)"
    finish = leaf_finish(leaf)
    local = _camel_name(leaf.spec.symbol)
    if len(bind.pointers) == 1:
        match = re.search(r"have run := ([\w.]+)\.returns \w+ (\w+) v ", body)
        require(match and "  have lr :" in body, "expected scalar predicate projection")
        ns, x = match.groups()
        front = body.split("  have lr :")[0].split("\n",1)[1]
        return front + f"""  have walk := {ns}.contract (Shared.base Gen.{local}.listing) v.g v.sp v.fl v.V {x}
    {code} (lo.atReached (v := v) snap) (hi.atReached (v := v) snap)
{finish} (fun _ r => ⟨r.value,r.regs,r.sp,r.mem⟩)
  exact ⟨{ns}.result _ _ _ _ _ _,{ns}.regs _ _ _ _ _ _,rfl,rfl⟩
"""
    require(len(bind.pointers) == 2 and "  have buf :=" in body, "expected binary input projection")
    buf = body[body.index("  have buf :="):body.index("  have lo :=")]
    match = re.search(r"⟩ := ([\w.]+) \(s₀ := c.s₀\)\n    im.good im.det \w+.code \w+ ([\w.]+) ", body)
    require(match, "missing scalar read contract")
    fn, payload = match.groups()
    return buf + f"""  rw [← {bind.pointers[1]}] at buf
  have rd : Reads s t.g[1] := by
    rw [{bind.pointers[1]}]
    exact ⟨fun j hj => ready.memory.normal _ (ready.span1.covers j hj),ready.span1.low⟩
  have lo := rd.input buf 0 (by decide)
  have hi := rd.input buf 16 (by decide)
  rw [BitVec.add_zero] at lo
  have high := ready.span0.subspan 16 (m := 16) (d := 8) (by decide) rfl (by decide) (by decide)
  obtain ⟨u,out,pres,sp,mem,walk⟩ := {fn} (s₀ := s)
    {code} v {payload} z.p0
    (by simpa [v,linked] using {bind.pointers[0]}) (by simpa [v,linked] using lo)
    (by simpa [v,linked] using hi)
    (by simpa using (ready.writeSlice0 0 16 (by decide)).stopped lr) (beq_iff_eq.mpr ready.span0.aligned)
    ((ready.writeSlice0 16 16 (by decide)).stopped lr) (beq_iff_eq.mpr high.aligned)
{finish} (fun _ r => ⟨⟨r.1.sp,r.1.regs⟩,r.2⟩)
  refine ⟨⟨sp,?_⟩,mem,out⟩
  intro j lo' hi'
  simpa (disch := omega) [v,linked] using pres _ j.isLt lo'
"""


def emit_local(plan, rows, children, plans, names, site):
    require(plans, "need scheduled callees for anchored scalar calls")
    name = _camel_name(plan.spec.symbol)
    ns = f"{program().kernel}.{children.owner}"
    imports = [f"{program().card}.Standalone.{name}Children", f"{program().card}.Standalone.{name}Calls",
               program().card+".MappedWalk", "CertiFFI.Card.Entry.RecordedSnapshotLeaf",
               "CertiFFI.Card.Entry.ReachedAccess", "CertiFFI.Card.Entry.Consume"]
    inputs, locations, rest, proofs, args = {}, [], [], [], []
    sites, extra = {}, {}
    targets = dict(plan.calls)
    for pc, bind in children.calls.items():
        leaf = plans[targets[pc]]
        child = _camel_name(leaf.spec.symbol)
        loc = f"ctx.loc{pc}"
        locations.append(f"  loc{pc} : {bind.base} = Shared.base Gen.{child}.listing")
        args.append(f"""by
      have branch := ctx.code.bl {name}.bl_{pc}
      unfold {name}.pc_{pc} at branch
      rw [ctx.linkedBase,{loc}]
      exact branch""")
        _, body = site(plan, rows, pc, bind, name).split("\n",1)
        if not bind.pointers:
            rest.append(body)
            args.append(f"rest.body{pc}")
            continue
        site_arg = ""
        if bind.site:
            from .record_window import ready
            from .record_nested_link import finish
            imports += [f"{program().card}.Standalone.{child}PlacedRegion", program().kernel+".ECDSA.LinkedHmac", program().card+".NestedWindows"]
            sites[pc] = f"{bind.site} E base c tab"
            site_arg = f" (site : {sites[pc]})"
            intro = bind.args.split(" (")[0]+" req"
            prefix = ""
            proof = ready(plan, leaf, rows, pc, children, bind, extra) + finish(plan, leaf, pc, bind)
        else:
            imports += [f"{program().card}.Standalone.{child}"+m for m in ("Placed", "Clear")]
            src, = [s for s in children.sources.values() if "theorem "+bind.theorem+" " in s]
            require(bind.snap == "t" and re.fullmatch(r"[\w ]+", bind.args), "expected direct sample")
            intro = bind.args
            prefix = f"  rw [{loc}] at atS ⊢\n  have self := ctx.linkedBase\n"
            proof = _ready(plan, rows, pc, leaf.spec, bind, inputs)
            proof += leaf_walk(leaf, pc) + _functional(src, bind, leaf)
        proofs.append(f"""
open {program().card}.Standalone.{child} in
theorem LocalFrame.body{pc} (ctx : LocalFrame plan E P base {names}) (k : LinuxK)
    (im : Image E base) (a : Start E c) (p : Permissions E c){site_arg} :
    {body.split(' : ',1)[1].rstrip()} := by
  intro {intro} before s st atU bp step atS snap
{prefix}  let lr := pcAt base {pc} + 4#64
  have next : pcAt base {pc+1} = lr := by unfold lr pcAt; bv_omega
  obtain ⟨_,cont⟩ := im.code.2 {pc+1} (by decide)
  have low := im.low {pc+1} (by decide)
  rw [next] at cont low
{proof}""")
        args.append(f"ctx.body{pc} k im a p" + (f" site{pc}" if site_arg else ""))
    params = re.sub(r"\((\w+ : [^()]+)\)",r"{\1}",children.parameters)
    fields = "".join(f"  span{r} : SpanAt P c.init.g[{r}] {n} {d}\n"
                     f"  apart{r} : Apart c.sp 0 c.init.g[{r}] {n}\n" for r,n,d in inputs)
    params2 = "".join(f"\n    (site{i} : {ty})" for i,ty in sites.items())
    remaining = ""
    if rest:
        remaining = f"""
structure Remaining (plan : AccessPlan) (E : Env) (P : VA → Prop)
    (base : VA) {children.parameters} : Prop where
{"".join(rest)}"""
        params2 += f"\n    (rest : Remaining plan E P base {names})"
    if sites:
        from .record_window import windows
        proofs.insert(0, windows(plan, children, names))
        fields = "".join(f"  span{r} : SpanAt P c.init.g[{r}] {n} {d}\n" for r,n,d in inputs)
        fields += "  stores : StoreCoverage E P c.s₀\n"
        fields += "".join(v+"\n" for k,v in extra.items() if not any(k == i for i,_,_ in inputs))
        for r, n, d in inputs:
            top = plan.depth - plan.spec.frame
            proofs.insert(1, f"""
theorem LocalFrame.apart{r} (ctx : LocalFrame plan E P base {names})
    (p : Permissions E c) (a : Start E c) : Apart c.sp 0 c.init.g[{r}] {n} := by
  have full := budgetSpan ctx.stores (LocalFrame.budget p)
  have sub := (ctx.outside p ctx.span{r} (by decide) {children.apart[r-1]}).subwindows
    full ctx.span{r} {top} 0 (u := 0) (v := {n}) (by decide) (by decide)
  rw [show c.sp - {top}#64 + BitVec.ofNat 64 {top} = c.sp by bv_omega] at sub
  simpa using sub
""")
            proofs = [pr.replace(f"exact ctx.apart{r}\n",f"exact ctx.apart{r} p a\n") for pr in proofs]
    header = lean_header().replace(program().card+".WindowFacts", "\npublic import ".join(dict.fromkeys(imports)))
    return header + f"""
namespace {ns}
open CertiFFI.Card.Entry OSWitness.Linux CertiFFI.Card.Rules.Release.Export
open {program().card}.CT0Route Gen.{name}Blocks SHA.Init.ScalarView

structure LocalFrame (plan : AccessPlan) (E : Env) (P : VA → Prop)
    (base : VA) {children.parameters} where
  code : LinkedCode E
  index : Context
  placed : index.base = Shared.base
  common : plan = Indexed.access index
  linkedBase : base = Shared.base Gen.{name}.listing
  memory : Mapped P c.s₀
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset c.s₀)
  frame : SpanAt P c.sp {plan.spec.frame} 16
{fields}""" + "\n".join(locations) + f"""

{remaining}
variable {{plan : AccessPlan}} {{E : Env}} {{P : VA → Prop}} {{base : VA}} {params}
{"".join(proofs)}
theorem LocalFrame.children (ctx : LocalFrame plan E P base {names})
    (k : LinuxK) (im : Image E base) (a : Start E c) (p : Permissions E c){params2} : ChildRuns plan E P base {names} :=
  ⟨""" + ",\n    ".join(args) + f"""⟩

end {ns}
end
"""
