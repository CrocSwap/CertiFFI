# SPDX-License-Identifier: Apache-2.0
"""Attach a single field normalization call to a framed arithmetic contract."""
from .program import program
from dataclasses import dataclass
import re

from .function_spills import access
from .function_entry import lean_header, _camel_name, active, require


@dataclass(frozen=True)
class FieldCaller:
    entry_stop: str
    exit_stop: str
    canonical: tuple[str, ...] = ()
    # A PC-indexed conjunction instead of separate entry and exit structures.
    state: str = ""


def emit_field_caller(plan, link, rows=()):
    spec = plan.spec
    require(len(plan.calls) == len(plan.returns) == 1 and not spec.loops and not spec.scalars,
            "expected one field call and one return")
    require(spec.frame == plan.depth and (link.state or spec.frame == 16), "unexpected field frame")
    bufs = sorted(active(spec), key=lambda b: b.reg)
    require([b.reg for b in bufs] == list(range(len(bufs))) and
            all(b.size == 32 and b.align == 8 and b.active == "True" for b in bufs) and
            bufs[0].mode == "rw" and all(b.mode == "r" for b in bufs[1:]),
            "expected a writable field result and readable operands")
    inputs = bufs[1:]
    require(inputs and set(link.canonical) <= {b.name for b in inputs}, "unknown canonical operand")
    require(all(re.fullmatch(r"\w+", t) for t in (link.entry_stop, link.exit_stop)), "invalid transfer lemma")
    pc, child = plan.calls[0]
    name, target = _camel_name(spec.symbol), _camel_name(child)
    ns = f"{program().card}.Standalone.{name}"
    end, = plan.returns
    subst = {b.name: f"z.p{b.reg}" for b in bufs}
    subst["sp1"] = "z.stack"
    vals = {b.name: b.name.removesuffix("Ptr") for b in inputs}
    args = " ".join((*subst.values(), *vals.values()))
    pre, post = (re.sub(r"\w+", lambda m: subst.get(m[0], m[0]), prop) for prop in (spec.pre, spec.post))
    facts = "".join(f"\n    (mem{b.reg} : FE.FeMemAt s₀ z.p{b.reg} {vals[b.name]})" for b in inputs)
    facts += "".join(f"\n    (can{b.reg} : FE.FeCanonical {vals[b.name]})"
                     for b in inputs if b.name in link.canonical)
    reads = "".join(f"    have x{b.reg} := h.reg{b.reg}\n    have read{b.reg} := h.memory.read h.span{b.reg}\n"
                    for b in bufs)
    reads += "".join(f"    have sep{b.reg} := h.apart{b.reg}.excludes h.frame h.span{b.reg}\n" for b in inputs)
    lookup = f"⟨clear.code code,clear.lookup code {end} (by decide)⟩"
    apart = "outside"
    input_proof = reads + """    have wr := fieldWrite h.span0 h.writeSlice0
    have stk := h.budget.toStackBudget
    have sp := h.sp
    constructor <;> first | assumption | rfl"""
    before, after = f"exact {link.entry_stop}.mpr x", f"exact {link.exit_stop}.mp x"
    projections = "(fun _ q => q.sp.trans h.sp.symm) (fun _ q => q.callee) (fun _ q => q.memFrame)"
    if link.state:
        require(re.fullmatch(r"\w+", link.state) and len(inputs) == 1 and not link.canonical,
                "expected unary indexed field state")
        offsets = [off for r in rows[:pc] if r.tag == "strU"
                   for base, off, _ in (access(r),) if base == 31]
        require(len(offsets) == 1 and offsets[0]+8 <= spec.frame, "expected one stack word spill")
        lookup = "(fun i hi _ => clear.lookup code i hi)"
        apart = "(h.apart1.excludes h.frame h.span1) outside"
        input_proof = f"""    exact ⟨h.reg0,h.reg1,h.sp,fun _ _ _ => rfl,
      ⟨h.budget.toStackBudget,(h.budget.write {offsets[0]} 8 (by decide)).access⟩,
      h.memory.read h.span1,⟨h.memory.read h.span0,fieldWrite h.span0 h.writeSlice0⟩,
      mem1,fun _ _ => rfl⟩"""
        before = after = f"simpa only [FE.{link.state},{link.entry_stop},{link.exit_stop}] using x"
        projections = """(fun _ q => q.1.trans h.sp.symm) (fun _ q => q.2.1) (by
      intro b q addr hq out stk
      apply q.2.2.2.2.2 addr _ out stk
      rw [BitVec.getLsbD]
      simp [Nat.testBit_lt_two_pow (show addr.toNat < 2^55 from hq)])"""
    imports = [ns+"Epilogue", f"{program().card}.StoppedPlacement", f"{program().card}.RecordedReturn", f"{program().kernel}.FE.Link"]
    header = lean_header().replace(f"public import {program().card}.WindowFacts", "\n".join("public import "+m for m in imports))
    return header + f"""
namespace {ns}
open CertiFFI.Card.Entry CertiFFI.Math.Limbs4 FE OSWitness.Linux CertiFFI.Card.Rules.Release.Export

abbrev Placed (plan : AccessPlan) := ∀ i < {name}.count,
    plan (Live.loc i) = some ({name}.operands i,8)

theorem internalResult {{E : Env}} {{P : VA → Prop}} {{z : Args}} {{u s₀ : State}}
    {{plan : AccessPlan}} {{imm : BitVec 26}} {{{' '.join(vals.values())} : Limbs4}}
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (h : Ready E P z s₀){facts}
    (clear : Live.Clear z.lr) (low : z.lr.toNat < 2^55) (cont : ∃ w, E.code z.lr w)
    (rows : Placed plan) (child : Standalone.{target}.Placed plan)
    (bl : BlPost u s₀ imm) (start : At E (Live.loc 0) s₀) :
    ∃ m mid t, Run E m s₀ mid ∧ At E (Live.loc {end}) mid ∧ ({post}) mid ∧
      Run E 1 mid t ∧ At E z.lr t ∧ Returns E P z.p0 z.stack {plan.depth} u t ∧
      Recorded plan E P (m+1) s₀ t := by
  have outside := h.apart0.flip.excludes h.span0 h.frame
  have input : ({pre}) s₀ := by
{input_proof}
  have body : Contract (stopAt E z.lr) (Live.loc 0) (Live.loc {end}) ({pre}) ({post}) := by
    refine Contract.conseq ?_ (FE.{spec.symbol}_linked_body (stopAt E z.lr)
      (stopAt_safe good _) (stopAt_det det _) (base {name}.listing) (base {target}.listing)
      {args} _ _ s₀ {lookup}
      (clear.in{target}.lookup code) (code.stoppedBl bl_{pc} (clear.here {pc} (by decide))
        (clear.in{target}.here 0 (by decide))) (by decide +kernel) {apart}) ?_
    · intro t x
      {before}
    · intro t x
      {after}
  have walk : RecordedContract (omitPC plan (Live.loc {end})) E P (Live.loc 0) (Live.loc {end})
      (Ready E P z) (fun t => Mapped P t ∧ t.regs.gpr[30] = z.lr) := by
    apply Sequence.body k good det code
    · intro i hi
      have sep : Live.loc i ≠ Live.loc {end} :=
        (by decide +kernel : ∀ j : Fin {end}, Live.loc j.val ≠ Live.loc {end}) ⟨i,hi⟩
      exact (omitPC_away plan sep).trans (rows i (Nat.lt_trans hi (by decide)))
    · intro i hi
      exact (omitPC_away plan ((Live.childClear_{target} {end} (by decide)).here i hi)).trans (child i hi)
  have site : RetSite E (Live.loc {end}) z.lr := ⟨Live.lookup code {end} (by decide),cont,low⟩
  exact fieldReturn k good det site (clear.here 0 (by decide)) (clear.here {end} (by decide))
    (show plan (Live.loc {end}) = some (.ret retX30Fields,8) from rows {end} (by decide))
    bl start walk h body input {projections}

end {ns}
end
"""
