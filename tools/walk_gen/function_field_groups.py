# SPDX-License-Identifier: Apache-2.0
"""Attach the repeated-call field contract with a single certificate per target."""
from .program import program
from dataclasses import dataclass
import re

from .function_chain import chain_children
from .function_entry import lean_header, _camel_name, field_terms, require
from .function_field_chain import descent, linked_arguments


@dataclass(frozen=True)
class FieldGroups:
    links: str
    access_stop: str
    targets: tuple[str, ...]


def _shape(plan, plans, link):
    spec = plan.spec
    require(len(plan.returns) == 1 and not spec.loops and not spec.scalars and
            [(b.reg, b.mode, b.size, b.align, b.active) for b in spec.buffers] ==
            [(0,"rw",32,8,"True"), (1,"r",32,8,"True")], "expected unary field chain caller")
    direct = {s for _, s in plan.calls}
    require(direct and direct == set(link.targets) and len(direct) == len(link.targets),
            "call groups must cover exactly the distinct callees")
    chain = max((descent(plans[s], plans) for s in link.targets), key=len)
    require(direct <= {p.spec.symbol for p in chain} and
            plan.depth - spec.frame == chain[0].depth > 0, "expected nested field stages")
    require(all(re.fullmatch(r"\w+", n) for n in (link.links, link.access_stop)) and
            all(re.fullmatch(r"FE\.\w+", t.split()[0]) for t in (spec.pre, spec.post)),
            "invalid field linkage")
    return chain


def emit_grouped_body(plan, plans, link):
    chain = _shape(plan, plans, link)
    names = [_camel_name(p.spec.symbol) for p in chain]
    spec, end = plan.spec, plan.returns[0]
    name = _camel_name(spec.symbol)
    ns = f"{program().card}.Standalone.{name}"
    targets = [_camel_name(s) for s in link.targets]
    imports = [ns+"Live", ns+"Entry", program().card+".LoadGroup", program().card+".StoppedPlacement",
               f"{program().kernel}.FE.Link"]
    imports += [f"{program().card}.Standalone.{n}Bind{p.calls[0][0]}" for n,p in zip(names,chain) if p.calls]
    body = linked_arguments(plan, chain, names, groups="(groupLinks code clear)")
    _, _, vals, off, _, resolve = field_terms(spec, plan.depth, env="E")
    a, = vals
    pre, post = resolve(spec.pre), resolve(spec.post)
    args = " ".join(f"(Standalone.{n}.Live.loc 0)" for n in targets)
    proofs = "".join(f"""
  · exact Shared.placedGroup {name}.listing {n}.listing (clear.lookup code) ⟨_,clear.in{n}.lookup code 0 (by decide)⟩
      (by decide +kernel)""" for n in targets)
    return lean_header().replace(program().card+".WindowFacts", "\npublic import ".join(imports)) + f"""
namespace {ns}
open CertiFFI.Card.Entry CertiFFI.Math.Limbs4 FE
variable {{E : Env}} {{P : VA → Prop}} {{z : Args}} {{s₀ : State}}

theorem groupLinks {{lr : VA}} (code : LinkedCode E) (clear : Live.Clear lr) :
    FE.{link.links} (stopAt E lr) (base {name}.listing) {args} := by
  refine ⟨fun i hi _ => clear.lookup code i hi,Live.low{",?_"*len(targets)}⟩{proofs}

theorem groupInput (h : Ready E P z s₀) ({a} : Limbs4) (bytes : FE.FeMemAt s₀ z.p1 {a}) :
    ({pre}) s₀ := by
  refine ⟨h.reg0,h.reg1,?_,fun _ _ _ => rfl,
    ⟨?_,h.memory.read h.span1,h.memory.read h.span0,fieldWrite h.span0 h.writeSlice0⟩,
    bytes,fun _ _ => rfl⟩
  · rw [h.sp,BitVec.add_assoc]; rfl
  · rw [BitVec.add_sub_cancel]; exact h.budget.toStackBudget

theorem groupBody (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (h : Ready E P z s₀) (clear : Live.Clear z.lr) ({a} : Limbs4) :
    Contract (stopAt E z.lr) (Live.loc 0) (Live.loc {end}) ({pre}) ({post}) := by
  refine Contract.conseq ?_ ({body}) ?_
  · intro t x
    simpa only [{spec.pre.split()[0]},{link.access_stop}] using x
  · intro t x
    simpa only [{spec.post.split()[0]},{link.access_stop}] using x

end {ns}
end
"""


def emit_grouped_return(plan, plans, link):
    """Join Sequence.body to the functional exit, and take the real RET only once."""
    _shape(plan, plans, link)
    spec, end = plan.spec, plan.returns[0]
    name = _camel_name(spec.symbol)
    ns = f"{program().card}.Standalone.{name}"
    _, _, vals, _, _, resolve = field_terms(spec, plan.depth, env="E")
    a, = vals
    children = [_camel_name(s) for s in chain_children(plan, plans)]
    imports = [ns+"Epilogue", ns+"GroupBody", program().card+".RecordedReturn"]
    targets = "".join(f"\n    (rows{c} : Standalone.{c}.Placed plan)" for c in children)
    narrow = "".join(f"""
    · intro i hi
      have sep := separateText Standalone.{c}.Live.low Live.low (Shared.textApart {c}.listing _ (by decide +kernel))
        {end} (by decide) i hi
      exact (omitPC_away plan sep).trans (rows{c} i hi)""" for c in children)
    return lean_header().replace(program().card+".WindowFacts", "\npublic import ".join(imports)) + f"""
namespace {ns}
open CertiFFI.Card.Entry CertiFFI.Math.Limbs4 FE OSWitness.Linux
open CertiFFI.Card.Rules.Release.Export KitMem IsaWitness.Std.Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

abbrev Placed (plan : AccessPlan) := ∀ i < {name}.count,
    plan (Live.loc i) = some ({name}.operands i,8)

theorem internalResult {{E : Env}} {{P : VA → Prop}} {{z : Args}} {{u s₀ : State}}
    {{plan : AccessPlan}} {{imm : BitVec 26}} {{{a} : Limbs4}}
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (h : Ready E P z s₀) (bytes : FE.FeMemAt s₀ z.p1 {a})
    (clear : Live.Clear z.lr) (low : z.lr.toNat < 2^55) (cont : ∃ w, E.code z.lr w)
    (rows : Placed plan){targets}
    (bl : BlPost u s₀ imm) (start : At E (Live.loc 0) s₀) :
    ∃ n b t, Run E n s₀ b ∧ At E (Live.loc {end}) b ∧ ({resolve(spec.post)}) b ∧
      Run E 1 b t ∧ At E z.lr t ∧ Returns E P z.p0 z.stack {plan.depth} u t ∧
      Recorded plan E P (n+1) s₀ t := by
  have walk : RecordedContract (omitPC plan (Live.loc {end})) E P (Live.loc 0) (Live.loc {end})
      (Ready E P z) (fun t => Mapped P t ∧ t.regs.gpr[30] = z.lr) := by
    apply Sequence.body k good det code
    · intro i hi
      have sep : Live.loc i ≠ Live.loc {end} :=
        (by by_distance : ∀ j : Fin {end}, Live.loc j.val ≠ Live.loc {end}) ⟨i,hi⟩
      exact (omitPC_away plan sep).trans (rows i (Nat.lt_trans hi (by decide))){narrow}
  have site : RetSite E (Live.loc {end}) z.lr := ⟨Live.lookup code {end} (by decide),cont,low⟩
  exact fieldReturn k good det site (clear.here 0 (by decide)) (clear.here {end} (by decide))
    (show plan (Live.loc {end}) = some (.ret retX30Fields,8) from rows {end} (by decide))
    bl start walk h (groupBody good det code h clear {a}) (groupInput h {a} bytes)
    (by intro b q; rw [q.1,h.sp,BitVec.add_assoc]; rfl)
    (fun _ q => q.2.1) (by
      intro b q addr hq outside stack
      apply q.2.2.2.2 addr hq outside
      rwa [BitVec.add_sub_cancel])

end {ns}
end
"""


def emit_grouped_chain(plan, plans, link):
    """Keep the measured duration of the same recorded body and its single RET."""
    _shape(plan, plans, link)
    ns = f"{program().card}.Standalone.{_camel_name(plan.spec.symbol)}"
    names = [_camel_name(s) for s in chain_children(plan, plans)]
    rows = "".join(f"\n    (rows{c} : Standalone.{c}.Placed plan)" for c in names)
    args = " ".join("rows" + c for c in names)
    return lean_header().replace(program().card+".WindowFacts", ns+"Internal") + f"""
namespace {ns}
open CertiFFI.Card.Entry OSWitness.Linux

theorem chainReturn {{E : Env}} {{P : VA → Prop}} {{z : Args}} {{u s₀ : State}}
    {{plan : AccessPlan}} {{imm : BitVec 26}}
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (h : Ready E P z s₀) (clear : Live.Clear z.lr)
    (low : z.lr.toNat < 2^55) (cont : ∃ w, E.code z.lr w)
    (rows : Placed plan){rows}
    (bl : BlPost u s₀ imm) (start : At E (Live.loc 0) s₀) :
    ∃ m t, Run E m s₀ t ∧ At E z.lr t ∧ Returns E P z.p0 z.stack {plan.depth} u t ∧
      Recorded plan E P m s₀ t := by
  obtain ⟨a,bytes⟩ := h.memory.value h.span1
  obtain ⟨n,b,t,front,_,_,last,back,ret,log⟩ :=
    internalResult k good det code h bytes clear low cont rows {args} bl start
  exact ⟨n+1,t,front.append last,back,ret,log⟩

end {ns}
end
"""
