# SPDX-License-Identifier: Apache-2.0
"""Connect a four-limb leaf's live entry, stopped body and actual return."""
from .program import program
from dataclasses import dataclass
import re

from .function_entry import lean_header, _camel_name, active, pairs, require


@dataclass(frozen=True)
class FieldLeaf:
    inputs: tuple[str, ...]
    write_bytes: int
    stop_lemma: str


def _terms(spec):
    bufs = sorted(active(spec), key=lambda b: b.reg)
    subst = {b.name: f"z.p{b.reg}" for b in bufs}
    subst.update({x.name: f"z.x{x.reg}" for x in spec.scalars})
    pre, post = (re.sub(r"\w+", lambda m: subst.get(m[0], m[0]), term)
                 for term in (spec.pre, spec.post))
    return subst, pre, post


def emit_field_leaf(plan, link):
    spec = plan.spec
    bufs = sorted(active(spec), key=lambda b: b.reg)
    require(not plan.calls and not plan.depth and len(plan.returns) == 1,
            "need one unframed leaf")
    require(all(b.reg is not None and b.size == 32 and b.align == 8 and b.active == "True"
                for b in bufs) and [b.reg for b in bufs if b.writable] == [0],
            "need a single 32-byte field result")
    require(link.write_bytes in (8, 16) and re.fullmatch(r"\w+", link.stop_lemma),
            "invalid field access")
    require(all(x.bits == 64 for x in spec.scalars), "expected word scalars")
    ptrs = {b.name: b for b in bufs}
    require(link.inputs and len(set(link.inputs)) == len(link.inputs)
            and all(n in ptrs and "r" in ptrs[n].mode for n in link.inputs),
            "invalid input operands")
    end, = plan.returns
    name = _camel_name(spec.symbol)
    ns = f"{program().card}.Standalone.{name}"
    vals = [n.removesuffix("Ptr") for n in link.inputs]
    write = "fieldWrite8" if link.write_bytes == 8 else "fieldWrite"
    subst, pre, post = _terms(spec)
    aliases = []
    for a, b, rule in pairs(spec):
        require(rule == "disjoint_or_same", "unsupported field alias rule")
        aliases.append(f"(fieldAlias h.alias{a.reg}_{b.reg})")
    args = [*subst.values(), *vals, "s₀", *aliases]
    imports = [f"{ns}Entry", f"{ns}Live", f"{program().card}.StoppedPlacement", f"{program().card}.RecordedReturn"]
    hdr = lean_header().replace(f"public import {program().card}.WindowFacts",
                         "\n".join("public import " + m for m in imports))
    code = hdr + f"""
namespace {ns}
open CertiFFI.Card.Entry CertiFFI.Math.Limbs4 FE OSWitness.Linux
open CertiFFI.Card.Rules.Release.Export KitMem IsaWitness.Std.Translate

variable {{E : Env}} {{P : VA → Prop}} {{z : Args}} {{s₀ : State}} {{plan : AccessPlan}}

theorem Ready.fieldInput (h : Ready E P z s₀) :
    ∃ {' '.join(vals)}, ({pre}) s₀ := by
"""
    for b in bufs:
        code += f"  have reg{b.reg} := h.reg{b.reg}\n  have read{b.reg} := h.memory.read h.span{b.reg}\n"
    code += f"  have wr := {write} h.span0 h.writeSlice0\n"
    for i, alias in enumerate(aliases):
        code += f"  have alias{i} := {alias}\n"
    for x in spec.scalars:
        code += f"  have word{x.reg} : s₀.regs.gpr[{x.reg}] = z.x{x.reg} := by simpa using h.scalar{x.reg}\n"
    for val, buf in zip(vals, link.inputs):
        code += f"  obtain ⟨{val},bytes{ptrs[buf].reg}⟩ := h.memory.value h.span{ptrs[buf].reg}\n"
    code += f"""  refine ⟨{','.join(vals)},?_⟩
  repeat' first | assumption | (intros; rfl) | constructor

theorem liveBody (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (h : Ready E P z s₀) (clear : Live.Clear z.lr) ({' '.join(vals)} : Limbs4) :
    Contract (stopAt E z.lr) (Live.loc 0) (Live.loc {end}) ({pre}) ({post}) := by
  refine Contract.conseq ?_ (FE.{spec.symbol}_contract (stopAt E z.lr)
    (stopAt_safe good _) (stopAt_det det _) (base {name}.listing)
    (clear.lookup code) {' '.join(args)}) ?_
  · intro t x
    simpa only [{link.stop_lemma}] using x{'.2' * len(aliases)}
  · intro t x
    simpa only [{link.stop_lemma}] using x

theorem liveReturn {{u : State}} {{imm : BitVec 26}} {{align : Nat}}
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (h : Ready E P z s₀) (clear : Live.Clear z.lr)
    (low : z.lr.toNat < 2^55) (cont : ∃ w, E.code z.lr w)
    (row : plan (Live.loc {end}) = some (.ret retX30Fields,align))
    (bl : BlPost u s₀ imm) (start : At E (Live.loc 0) s₀)
    (walk : RecordedContract (omitPC plan (Live.loc {end})) E P (Live.loc 0) (Live.loc {end})
      (Ready E P z) (fun t => Mapped P t ∧ t.regs.gpr[30] = z.lr)) :
    ∃ {' '.join(vals)} m b t, ({pre}) s₀ ∧ Run E m s₀ b ∧ At E (Live.loc {end}) b ∧
      ({post}) b ∧ Run E 1 b t ∧ At E z.lr t ∧
      Returns E P z.p0 z.stack 0 u t ∧ Recorded plan E P (m+1) s₀ t := by
  obtain ⟨{','.join(vals)},input⟩ := h.fieldInput
  have site : RetSite E (Live.loc {end}) z.lr := ⟨Live.lookup code {end} (by decide),cont,low⟩
  obtain ⟨m,b,t,run,cur,value,last,out,ret,log⟩ := fieldReturn
    (d := z.p0) (p := z.stack) (n := 0) k good det site (clear.here 0 (by decide))
    (clear.here {end} (by decide)) row bl start walk h
    (liveBody good det code h clear {' '.join(vals)}) input
    (fun _ q => q.1.sp) (fun _ q => q.1.callee) (by
      intro b q addr hq away _
      apply q.1.memFrame addr _ away
      rw [BitVec.getLsbD]
      simp [Nat.testBit_lt_two_pow (show addr.toNat < 2^55 from hq)])
  exact ⟨{','.join(vals)},m,b,t,input,run,cur,value,last,out,ret,log⟩

end {ns}
end
"""
    return code


def emit_internal_leaf(plan, link, *, isolated=False):
    """Discharge the body walk from the leaf builder and the placed body rows."""
    name = _camel_name(plan.spec.symbol)
    ns = f"{program().card}.Standalone.{name}"
    end, = plan.returns
    names = " ".join(n.removesuffix("Ptr") for n in link.inputs)
    vals = names.replace(" ", ",")
    _, pre, post = _terms(plan.spec)
    pre, post = (re.sub(r"\bs₀\b", "v", prop) for prop in (pre, post))
    params = f"""{{E : Env}} {{P : VA → Prop}} {{z : Args}} {{u v : State}}
    {{plan : AccessPlan}} {{imm : BitVec 26}}
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (h : Ready E P z v) (clear : Live.Clear z.lr) (low : z.lr.toNat < 2^55)
    (cont : ∃ w, E.code z.lr w) (rows : Placed plan)
    (bl : BlPost u v imm) (start : At E (Live.loc 0) v) :"""
    header = lean_header().replace(f"public import {program().card}.WindowFacts",
                            f"public import {ns}Field\npublic import {ns}Leaf\n"
                            "public import CertiFFI.Card.Entry.Consume")
    return header + f"""
namespace {ns}
open CertiFFI.Card.Entry OSWitness.Linux CertiFFI.Card.Rules.Release.Export CertiFFI.Math.Limbs4 FE

abbrev Placed (plan : AccessPlan) := ∀ i < {name}.count,
    plan (Live.loc i) = some ({name}.operands i,8)

theorem internalResult {params}
    ∃ {names} m b t, ({pre}) v ∧ Run E m v b ∧ At E (Live.loc {end}) b ∧
      ({post}) b ∧ Run E 1 b t ∧ At E z.lr t ∧
      Returns E P z.p0 z.stack 0 u t ∧ Recorded plan E P (m+1) v t := by
  have walk : RecordedContract (omitPC plan (Live.loc {end})) E P (Live.loc 0) (Live.loc {end})
      (Ready E P z) (fun t => Mapped P t ∧ t.regs.gpr[30] = z.lr) := by
    apply {'LiveLeaf.' if isolated else ''}leaf (base {name}.listing) good det (Live.code code)
    intro i hi
    have sep : Live.loc i ≠ Live.loc {end} :=
      (by decide +kernel : ∀ j : Fin {end}, Live.loc j.val ≠ Live.loc {end}) ⟨i,hi⟩
    exact (omitPC_away plan sep).trans (rows i (Nat.lt_trans hi (by decide)))
  exact liveReturn k good det code h clear low cont
      (show plan (Live.loc {end}) = some (.ret retX30Fields,8) from rows {end} (by decide))
      bl start walk

theorem {'LiveLeaf.' if isolated else ''}internalReturn {params}
    ∃ n t, Run E n v t ∧ At E z.lr t ∧ Returns E P z.p0 z.stack 0 u t ∧
      Recorded plan E P n v t := by
  obtain ⟨{vals},m,b,t,_,run,_,_,last,out,ret,log⟩ :=
    internalResult k good det code h clear low cont rows bl start
  exact ⟨m+1,t,run.append last,out,ret,log⟩

end {ns}
end
"""


def emit_placed_leaf(plan, suffix="Internal", *, deck="IndexedDeck"):
    """Specialize the checked deck to a leaf whose accesses all use alignment eight."""
    name = _camel_name(plan.spec.symbol)
    ns = f"{program().card}.Standalone.{name}"
    header = lean_header().replace(f"public import {program().card}.WindowFacts",
                            f"public import {ns}{suffix}\npublic import {program().card}.Standalone.{deck}")
    return header + f"""
namespace {ns}
open CT0Route

theorem placedIndexed {{c : Context}} (hc : c.base = Shared.base) :
    Placed (Indexed.access c) := by
  have bound := Indexed.bound hc (l := {name}.listing)
    (by repeat first | exact .head _ | apply List.Mem.tail)
  rw [Indexed.select{name}] at bound
  intro i hi
  have row := bound i hi
  rw [Context.pc,ite_eq_right (Nat.ne_of_lt (show i < {name}.listing.count from hi)),hc] at row
  exact row

end {ns}
end
"""
