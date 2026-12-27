# SPDX-License-Identifier: Apache-2.0
"""Apply the lifted limb contract to a placed entry and the real BL sites."""
from walk_gen.program import program

from walk_gen.function_entry import _camel_name, require
from walk_gen.record_limb import _words


def _site_list(plan):
    name = _camel_name(plan.spec.symbol)
    children = tuple(dict.fromkeys(_camel_name(c) for _, c in plan.calls))
    targets = "".join(f" (Standalone.{child}.Live.loc 0)" for child in children)
    sites = []
    for pc, c in plan.calls:
        child = _camel_name(c)
        sites.append(f"""blockSite (code.bl Standalone.{name}.bl_{pc})
      (Standalone.{child}.Live.lookup code 0 (by decide))
      ⟨_,code _ _ Standalone.{name}.continuation_{pc}⟩""")
    return targets, ",\n    ".join(sites)


def emit_limb_entry(plan, spec, *, attached):
    name = _camel_name(plan.spec.symbol)
    root = f"Standalone.{name}"
    text = f"Gen.{name}.listing"
    origin = f"(Shared.base {text})"
    out, *rest = plan.spec.buffers
    key, = [b for b in rest if b.name == spec.scalar]
    points = [b for b in rest if b.reg is not None and b != key]
    external = [b for b in rest if b.reg is None]
    require(len(points)+len(external) == 1 and out.size == 96 and out.reg == 0
            and key.size == 32 and key.reg == 1+len(points), "unsupported limb operands")
    theorem = plan.spec.symbol + "_contract"
    signature = spec.source.split("theorem " + theorem + " ")[1].split(" := by")[0]
    law = signature[signature.index("{α : Type}"):signature.index("(good : E.Safe)")].strip()
    require(bool(points) != ("(G : α)" in law), "incorrect fixed-base parameters")
    params = "M embed hzero hadd" + ("" if points else " G hG")
    addrs = {b.name:f"z.p{b.reg}" for b in plan.spec.buffers if b.reg is not None}
    table = next((_camel_name(c) for _,c in plan.calls if c.endswith("_table_select")), None)
    if external:
        require(table and external[0].rodata_offset, "missing table")
        pos = f"(Shared.base Gen.{table}.listing)"
        addrs.update({"tsBase":pos, external[0].name:f"(tableAddress {pos})"})
    # Keep the precondition used by the lifted induction in lockstep with
    # the separate memory, canonicality and register arguments below.
    parts = plan.spec.pre.split(" ∧ ")
    values = (["EC.GeCanonical p", "embed point = p.toAffPt",
               f"EC.GeMemAt s {points[0].name} p"] if points else [])
    values.append(f"FE.FeMemAt s {key.name} k")
    regs = [f"gprAt s {b.reg} = {b.name}" for b in (out, *points, key)]
    require(len(parts) >= 2 and parts[0] == "fun s => s = s₀" and
            parts[2:] == values + regs + ["gprAt s 30 = retPC"], "unexpected limb entry premise")
    ptrs = " ".join(f"z.p{i}" for i in range(key.reg + 1))
    pred = _words(parts[1], {**addrs, "s": "s₀", "base": origin})
    kind = spec.module.split(".")[-1]
    prefix = f"EC.{kind}Pre E {origin} "
    suffix = f" {ptrs} s₀"
    require(pred.startswith(prefix) and pred.endswith(suffix), "unrecognized limb pre")
    result = _words(plan.spec.post, {out.name:"z.p0"})
    vals = ""
    extra = proof = ""
    if points:
        require(points[0].reg == 1 and points[0].size == 72, "expected affine input")
        vals = """
    {p : GeVal} {point : α} (canonical : GeCanonical p) (pointEq : embed point = p.toAffPt)
    (pointMem : GeMemAt s₀ z.p1 p)"""
        extra, proof = " canonical point pointEq", "pointMem,"
    targets, sites = _site_list(plan)
    shift = plan.depth - plan.spec.frame
    regs = ",\n      ".join(f"(gprAt_eq_getElem (by decide)).trans h.reg{i}" for i in range(key.reg+1))
    ns = f"{program().kernel}.EC.Recorded{name}"
    deps = [f"{program().card}.{root}Limbs", f"{program().card}.{root}Calls", f"{program().card}.{root}Live",
            program().card+".StoppedCalls", program().card+".MappedWalk", program().kernel+".EC.Addresses"]
    if attached:
        deps.append(f"{program().card}.{root}LimbCalls")
    imports = "\n".join("public import "+m for m in deps)
    if attached:
        formal = " (linux : LinuxK) (fermat : FermatP)"
        derive = "  have calls := childrenIndexed compat fermat hc linux good det code inside h start\n"
    else:
        types = pred.removeprefix(prefix).removesuffix(suffix)
        formal = (f"\n    (calls : Children (Indexed.access deck) E data s₀ {origin}\n"
                  f"      {types}" + (" z.p1" if points else "") + ")")
        derive = ""
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
{imports}

@[expose] public noncomputable section
namespace {ns}
open CertiFFI.Card.Entry CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Interrupt
open KitMem IsaWitness.Release.Export.KitMem
open CertiFFI.Math.WeierstrassJac CertiFFI.Math.Limbs4
open OSWitness.Linux OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open {program().card} {program().card}.Standalone {program().kernel} {program().kernel}.FE {program().kernel}.EC.Secp256k1Table
open {program().kernel}.Gen.{name}RecordedBlocks (Scope)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

theorem sameRun {{E : Env}} {{deck : CT0Route.Context}} {{data : VA → Prop}}
    {{s₀ : State}} {{z : {root}.Args}} [FL : FieldLaw Fp] (compat : FpCompat FL)
    {law}
    (hc : deck.base = Shared.base) (good : E.Safe) (det : CodeDet E.code)
    (code : LinkedCode E) (inside : ∀ q, E.writes q → data q)
    (h : {root}.Ready E data z s₀){formal}
    (input : {pred}){vals}
    {{k : Limbs4}} (key : FeMemAt s₀ z.p{key.reg} k)
    (P : VA → Prop) (low : ∀ q, P q → Untagged q)
    (away : ∀ q, P q → ¬ InRange z.p0 {out.size} q)
    (scratch : ∀ q, P q → ¬ InStackScratch s₀.regs.SP_EL0 {plan.depth} q)
    (start : At E ({root}.Live.loc 0) s₀) :
    ∃ n t, Run E n s₀ t ∧ At E z.lr t ∧
      (Mapped data t ∧ ({result}) t) ∧
      Recorded (Indexed.access deck) E data n s₀ t := by
{derive}  have route : Windows (Indexed.access deck) E data s₀ {origin} z.p{key.reg} :=
    ⟨Scope.ofIndexed hc ⟨inside,h.memory.low,h.memory.normal⟩ rfl,h.span{key.reg},
      h.frame.subspan {shift} (by decide) (by
        rw [h.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
        rfl) (by decide) (by decide)⟩
  let sites : {kind}Sites E {origin}{targets} :=
    ⟨{sites}⟩
  have path := {theorem} compat {params} good det ({root}.Live.code code)
    ({root}.Live.lookup code {plan.returns[0]} (by decide)) sites s₀ z.lr {ptrs}
    route calls {"p " if points else ""}k P{extra} low away scratch
  obtain ⟨n,t,log,exit,post⟩ := path s₀ start
    ⟨rfl,input,{regs},
      (gprAt_eq_getElem (by decide)).trans h.lr,{proof}key⟩
  exact ⟨n,t,log.run,exit,⟨h.memory.afterRun start log.run,post⟩,log.log⟩

end {ns}
end
"""
