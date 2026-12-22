# SPDX-License-Identifier: Apache-2.0
"""Place a two-store limb update at an eight-byte aligned destination."""
from .program import program
import re

from .encodings import require
from .function_entry import _camel_name
from .function_limb_test import attach_limb
from .function_spills import access


def half_shape(spec):
    return "HalfOutput " in spec.pre or ".InvHalf " in spec.pre


def emit_half_leaf(plan, rows, source, prelude, output, bounds):
    spec = plan.spec
    name = _camel_name(spec.symbol)
    end, = plan.returns
    module, decl = source
    require(module == f"Scalar.{name}" and decl == f"{module}.{spec.symbol}_contract",
            "expected the scalar contract from the adapter inventory")
    update = bool(spec.scalars)
    require(plan.depth == spec.frame == 0 and not plan.calls and not spec.loops
            and len(plan.blocks) == 1 and spec.result == ("rPtr",)
            and [(b.reg,b.size,b.align,b.mode,b.active) for b in spec.buffers] ==
            [(0,32,8,"rw" if update else "w","True"), (1,32,8,"r","True")]
            and [(s.reg,s.bits) for s in spec.scalars] == ([(2,64)] if update else [])
            and bounds == ([] if update else ["a"]), "expected a two-pair limb update")
    loads = [row for row in rows[:end] if row.tag.startswith("ld")]
    inputs = [0,1] if update else [1]
    require(all(row.tag == "ldp" for row in loads) and sorted(access(row)[:2] for row in loads)
            == [(reg,i) for reg in inputs for i in (0,16)], "expected complete limb reads")
    ns = f"{program().card}.Standalone.{name}"
    imports = [f"{ns}Leaf", f"{ns}Live", f"{program().card}.RecordedReturn",
               f"{program().kernel}.Scalar.InvFrame", f"{program().kernel}.{module}",
               "CertiFFI.Card.Entry.Consume", "CertiFFI.Card.Entry.ReachedAccess",
               "CertiFFI.Card.Walk.OpStepMem"]
    text, pre, post = prelude(spec, ns, imports, ["a"])
    if update:
        flag = r"\b" + re.escape(spec.scalars[0].name) + r"\b"
        pre, post = (re.sub(flag,"z.x2",p) for p in (pre,post))
    result_env = "(E : Env) " if update else ""
    args = "r a" if update else "a"
    binders = "" if update else """
    (a : Limbs4) (ra : CtScInv.Reads s₀ (el0ReadByte? (seeReset s₀)) z.p1 a)
    (ha : a.val < scN)"""
    vals = "r a " if update else ""
    result = "Result " + ("(stopAt E z.lr) " if update else "") + "z s₀ " + args
    text += f"""
def Input (E : Env) (z : Args) (s₀ : State) ({args} : Limbs4) : State → Prop :=
  let g := s₀.regs.gpr
  let sp := s₀.regs.SP_EL0
  {pre}

def Result {result_env}(z : Args) (s₀ : State) ({args} : Limbs4) : State → Prop :=
  let g := s₀.regs.gpr
  let sp := s₀.regs.SP_EL0
  {post}

abbrev Placed (plan : AccessPlan) := ∀ i < {name}.count,
    plan (Live.loc i) = some ({name}.operands i,8)

theorem liveReturn {{u : State}} {{imm : BitVec 26}}
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (h : Ready E P z s₀) (clear : Live.Clear z.lr)
    (low : z.lr.toNat < 2^55) (cont : ∃ w, E.code z.lr w) (rows : Placed plan){binders}
    (bl : BlPost u s₀ imm) (start : At E (Live.loc 0) s₀) :
    ∃ {vals}v t, Input (stopAt E z.lr) z s₀ {args} s₀ ∧
      Run E {end} s₀ v ∧ At E (Live.loc {end}) v ∧
      {result} v ∧ Run E 1 v t ∧ At E z.lr t ∧ RetPost v t retX30Fields ∧
      Returns E P z.p0 z.stack 0 u t ∧ Recorded plan E P ({end}+1) s₀ t := by
  have initial : atState s₀ s₀.regs.gpr s₀.regs.SP_EL0 none
      (el0ReadByte? (seeReset s₀)) s₀ := ⟨.refl _,rfl,rfl,trivial,fun _ _ => rfl⟩
  have cursor := (Scalar.at_cursor start (Live.lookup code 0 (by decide)) det).2
{output}  have dstHalf : HalfOutput (stopAt E z.lr) s₀ z.p0 :=
    ⟨dst.lo.access,dst.hi.access,dst.lo.normal,dst.hi.normal,
      dst.al,dst.ah,dst.lo.inW,dst.hi.inW⟩
"""
    if update:
        text += """  obtain ⟨r,rr⟩ := readPair h.memory h.span0
  obtain ⟨a,ra⟩ := readPair h.memory h.span1
  have before : HasLimbs4 s₀ z.p0 r :=
    ⟨ldpView_of_atState cursor initial rr.lo,ldpView_of_atState cursor initial rr.hi⟩
  have flag : s₀.regs.gpr[2] = z.x2 := by simpa using h.scalar2
"""
    evidence = ("before,src,dstHalf,h.span0.low,h.reg0,h.reg1,flag" if update else
                "ha,h.span0.low,src,dstHalf,h.reg0,h.reg1")
    operands = "z.x2 r a" if update else "a ha h.span0.low"
    half = decl.removesuffix("_contract") + "_half"
    text += f"""  have src : HasLimbs4 s₀ z.p1 a :=
    ⟨ldpView_of_atState cursor initial ra.lo,ldpView_of_atState cursor initial ra.hi⟩
  have input : Input (stopAt E z.lr) z s₀ {args} s₀ :=
    ⟨{evidence},rfl,fun _ _ _ => rfl⟩
  have body := {half} (stopAt E z.lr)
    (stopAt_safe good _) (stopAt_det det _) (base {name}.listing) (clear.lookup code)
    z.p0 z.p1 {operands} s₀.regs.gpr s₀.regs.SP_EL0
"""
    return text + attach_limb(ns, name, end, output=True, update=update)
