# SPDX-License-Identifier: Apache-2.0
"""Link read-only scalar comparisons to the reached BL and the recorded RET."""
from .program import program
import re

from .encodings import require
from .function_entry import lean_header, _camel_name
from .function_spills import access


def emit_limb_test(plan, rows, source):
    spec = plan.spec
    name = _camel_name(spec.symbol)
    end, = plan.returns
    module, decl = source
    require(module == f"Scalar.{name}" and decl == f"{module}.{spec.symbol}_contract",
            "expected the scalar contract from the adapter inventory")
    require(plan.depth == spec.frame == 0 and len(plan.blocks) == 1 and not plan.calls
            and not spec.loops and not spec.scalars and spec.result == ("x0",)
            and [(b.reg,b.size,b.align,b.mode,b.active) for b in spec.buffers]
            == [(0,32,8,"r","True")], "expected one read-only limb window")
    loads = [r for r in rows[:end] if r.tag.startswith(("ld","st"))]
    require(all(r.tag == "ldp" for r in loads) and
            sorted(access(r)[:2] for r in loads) == [(0,0),(0,16)],
            "expected exactly two read-only limb pairs")
    ptr = spec.buffers[0].name
    pre, post = (re.sub(r"\b" + re.escape(ptr) + r"\b", "z.p0", p)
                 for p in (spec.pre, spec.post))
    ns = f"{program().card}.Standalone.{name}"
    imports = [f"{ns}Leaf", f"{ns}Live", f"{program().card}.RecordedReturn",
               f"{program().kernel}.{module}", f"{program().kernel}.Scalar.Math",
               "CertiFFI.Card.Entry.Consume", "CertiFFI.Card.Entry.ReachedAccess",
               "CertiFFI.Card.Walk.OpStepMem"]
    header = lean_header().replace(f"public import {program().card}.WindowFacts",
                            "\n".join("public import " + m for m in imports))
    return header + f"""
namespace {ns}
open CertiFFI.Card.Entry CertiFFI.Math.Limbs4 Scalar Scalar.Math OSWitness.Linux
open CertiFFI.Card.Rules.Release.Export KitMem IsaWitness.Release.Export.KitMem SvebM1b IsaWitness.Std.Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
variable {{E : Env}} {{P : VA → Prop}} {{z : Args}} {{s₀ : State}} {{plan : AccessPlan}}

def Input (z : Args) (s₀ : State) (a : Limbs4) : State → Prop :=
  let g := s₀.regs.gpr
  let sp := s₀.regs.SP_EL0
  {pre}

def Result (z : Args) (s₀ : State) (a : Limbs4) : State → Prop :=
  let g := s₀.regs.gpr
  let sp := s₀.regs.SP_EL0
  {post}

abbrev Placed (plan : AccessPlan) := ∀ i < {name}.count,
    plan (Live.loc i) = some ({name}.operands i,8)

theorem liveReturn {{u : State}} {{imm : BitVec 26}}
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (h : Ready E P z s₀) (clear : Live.Clear z.lr)
    (low : z.lr.toNat < 2^55) (cont : ∃ w, E.code z.lr w) (rows : Placed plan)
    (bl : BlPost u s₀ imm) (start : At E (Live.loc 0) s₀) :
    ∃ a v t, Input z s₀ a s₀ ∧ Run E {end} s₀ v ∧ At E (Live.loc {end}) v ∧
      Result z s₀ a v ∧ Run E 1 v t ∧ At E z.lr t ∧ RetPost v t retX30Fields ∧
      Returns E P z.p0 z.stack 0 u t ∧
      (∀ q, Untagged q → el0ReadByte? t q = el0ReadByte? u q) ∧
      Recorded plan E P ({end}+1) s₀ t := by
  have initial : atState s₀ s₀.regs.gpr s₀.regs.SP_EL0 none
      (el0ReadByte? (seeReset s₀)) s₀ := ⟨.refl _,rfl,rfl,trivial,fun _ _ => rfl⟩
  have cursor := (Scalar.at_cursor start (Live.lookup code 0 (by decide)) det).2
  obtain ⟨x,y,l⟩ := h.memory.pair (h.span0.subspan 0 (m := 16) (d := 8)
    (by decide) rfl (by decide) (by decide))
  obtain ⟨w,d,r⟩ := h.memory.pair (h.span0.subspan 16 (m := 16) (d := 8)
    (by decide) rfl (by decide) (by decide))
  let a : Limbs4 := ⟨x,y,w,d⟩
  have read : HasLimbs4 s₀ z.p0 a := by
    exact ⟨by simpa [a] using ldpView_of_atState cursor initial l,
      ldpView_of_atState cursor initial r⟩
  have input : Input z s₀ a s₀ := ⟨read,h.reg0,rfl,fun _ _ _ => rfl⟩
  have body : Contract (stopAt E z.lr) (Live.loc 0) (Live.loc {end})
      (Input z s₀ a) (Result z s₀ a) :=
    {decl} (stopAt E z.lr) (stopAt_safe good _) (stopAt_det det _)
      (base {name}.listing) (clear.lookup code) z.p0 a s₀.regs.gpr s₀.regs.SP_EL0
""" + attach_limb(ns, name, end)


def attach_limb(ns, name, end, *, output=False, update=False):
    """Pin the functional predicate to the prefix endpoint before taking RET."""
    leaf = "leafFramed" if output else "leafReadOnly"
    proof = "input.2.2" if output and not update else "input"
    result = "Result " + ("(stopAt E z.lr) " if update else "") + "z s₀ " + ("r " if update else "") + "a"
    saved = "value.2" if output else "value.2.2"
    values = "r,a," if update else ("" if output else "a,")
    frame = "fun q h miss _ => unchanged q h miss" if output else "fun q h _ _ => unchanged q h"
    same_goal = "" if output else "?_,"
    text = f"""  have placed : ∀ i < {end}, omitPC plan (Live.loc {end}) (Live.loc i) =
      some ({name}.operands i,8) := by
    intro i hi
    have ne : Live.loc i ≠ Live.loc {end} :=
      (by by_distance : ∀ j : Fin {end}, Live.loc j.val ≠ Live.loc {end}) ⟨i,hi⟩
    exact (omitPC_away plan ne).trans (rows i (Nat.lt_trans hi (by decide)))
  obtain ⟨v,run,cur,⟨mem,link⟩,log,unchanged⟩ :=
    {leaf} (base {name}.listing) good det (Live.code code) placed s₀ start h
  have one : RecordedContract (omitPC plan (Live.loc {end})) E P (Live.loc 0) (Live.loc {end})
      (fun s => s = s₀) (fun s => s = v) := by
    rintro _ _ rfl
    exact ⟨{end},v,run,cur,rfl,log⟩
  have site : RetSite E (Live.loc {end}) z.lr :=
    ⟨Live.lookup code {end} (by decide),cont,low⟩
  have both := Attach.beforeRet (plan := plan) (attachContract body) k good det site.mem
    (clear.here 0 (by decide)) (clear.here {end} (by decide)) low one
    (by rintro _ rfl; exact {proof}) (by rintro _ rfl; exact link)
  obtain ⟨_,_,_,_,⟨eq,post⟩,_⟩ := both s₀ start rfl
  have value : {result} v := eq ▸ post
  have saved : FramePreserved s₀.regs.gpr s₀.regs.SP_EL0 v := {saved}
  have row : plan (Live.loc {end}) = some (.ret retX30Fields,8) := rows {end} (by decide)
  obtain ⟨t,last,out,rp,tail⟩ := Recorded.stepRet (P := P) good det site cur link row
  refine ⟨{values}v,t,input,run,cur,value,last,out,rp,
    Returns.ofRet bl rp last mem saved.1 saved.2 ({frame}),
    {same_goal}Recorded.append (log.extend ?_) tail⟩
"""
    if not output:
        text += """  · intro q lowQ
    rw [rp.frame,IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset,unchanged q lowQ,bl.frame,
      IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset]
"""
    text += """  · intro x y hit
    unfold omitPC at hit
    split at hit
    · cases hit
    exact hit
"""
    if output:
        return text + f"""
end {ns}
end
"""
    return text + f"""
theorem internalReturn {{u : State}} {{imm : BitVec 26}}
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (h : Ready E P z s₀) (clear : Live.Clear z.lr)
    (low : z.lr.toNat < 2^55) (cont : ∃ w, E.code z.lr w) (rows : Placed plan)
    (bl : BlPost u s₀ imm) (start : At E (Live.loc 0) s₀) :
    ∃ t, Run E ({end}+1) s₀ t ∧ At E z.lr t ∧ Returns E P z.p0 z.stack 0 u t ∧
      (∀ q, Untagged q → el0ReadByte? t q = el0ReadByte? u q) ∧
      Recorded plan E P ({end}+1) s₀ t := by
  obtain ⟨_,v,t,_,run,_,_,last,out,_,ret,same,log⟩ :=
    liveReturn k good det code h clear low cont rows bl start
  exact ⟨t,run.append last,out,ret,same,log⟩

end {ns}
end
"""
