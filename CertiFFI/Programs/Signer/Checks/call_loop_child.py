# SPDX-License-Identifier: Apache-2.0
"""Discharge the typed call at a reached loop iteration."""
from textwrap import indent

from generate import PROGRAM, require
from call_binding import bind_child
from call_start import projections
from walk_gen.ct0 import _camel_name
from walk_gen.function_chain import chain_children
from walk_gen.function_entry import field_terms
from walk_gen.function_field_chain import descent, _cost

NS = PROGRAM.kernel + ".CallSafety.Gen"


def _fixed(plan, plans):
    chain = descent(plan, plans)
    total = _cost(chain)
    spec = plan.spec
    bufs, _, vals, _, _, expand = field_terms(spec, plan.depth, env="env")
    require(not spec.scalars and len(vals) == 1 and len(bufs) == 2 and
            all(b.size == 32 and b.align == 8 for b in bufs), "unregistered unary chain")
    return total, vals[0], expand(spec.pre), expand(spec.post)


def _move(plan):
    spec = plan.spec
    require([(b.reg, b.size, b.mode, b.align) for b in spec.buffers] ==
            [(0, 72, "rw", 8), (1, 72, "r", 8)] and plan.depth == 48
            and [(a.reg, a.bits) for a in spec.scalars] == [(2, 64)],
            "unregistered indexed move")
    return f"""private theorem moveValue{_camel_name(spec.symbol)} {{P : VA → Prop}} {{v : State}} {{p : VA}}
    (h : Mapped P v) (span : SpanAt P p 72 8) : ∃ a, EC.GeMemAt v p a := by
  obtain ⟨x,hx⟩ := h.value (p := p) (span.subspan 0 (by decide) (by simp) (by decide) (by decide))
  obtain ⟨y,hy⟩ := h.value (span.subspan 32 (by decide) rfl (by decide) (by decide))
  obtain ⟨b,hb⟩ := h.word (span.subspan 64 (by decide) rfl (by decide) (by decide))
  exact ⟨⟨x,y,b⟩,hx,hy,hb⟩

private theorem aligned{_camel_name(spec.symbol)} {{P : VA → Prop}} {{p : VA}}
    (h : SpanAt P p 8 8) : Mem.Store.isAligned p 8 = true := by
  unfold Mem.Store.isAligned
  have := h.aligned
  simp <;> omega

"""


def _input(child, owner, w, following, placed):
    require(following.tag == "addImm" and following.fields[1] < 31,
            "requires a checked single-step continuation")
    fields = ", ".join(map(str, following.fields))
    return f"""  have code := Standalone.linkedCode Shared.args
  have stk : v.regs.SP_EL0 - 48#64 = a.stack := by rw [input.sp,BitVec.add_sub_cancel]
  have r : SpanAt P (a.p0 + 64#64) 8 8 :=
    input.span0.subspan 64 (by decide) rfl (by decide) (by decide)
  have q : SpanAt P (a.p1 + 64#64) 8 8 :=
    input.span1.subspan 64 (by decide) rfl (by decide) (by decide)
  have pre : EC.GeCmovPre env 0 (EC.CmovAccess env) a.p0 a.p1 v := by
    apply EC.geCmovBudget
    · rw [stk]; exact input.budget
    · exact input.memory.moveBuffers input.span0 input.span1 input.alias0_1 input.writeSlice0
    · rw [stk]; exact input.apart0.flip.disjoint input.span0 input.frame
    · rw [stk]; exact input.apart1.flip.disjoint input.span1 input.frame
    · exact input.writeSlice0 64 8 (by decide)
    · exact aligned{child} r
    · exact aligned{child} q
    · exact fun j hj => input.memory.normal _ (q.covers j hj)
    · rw [EC.gprAt_eq_getElem (i := 30) (by decide),input.lr]
      exact fetch
  obtain ⟨x,hx⟩ := moveValue{child} input.memory input.span0
  obtain ⟨y,hy⟩ := moveValue{child} input.memory input.span1
  have entry : Standalone.{child}.Input env a v x y := ⟨pre,hx,hy⟩
  have resume := code _ _ (Standalone.{owner}.textCode {w+1} (by decide))
  have after := code _ _ (Standalone.{owner}.textCode {w+2} (by decide))
  have step := Timed.addGpr Standalone.safe Standalone.det ⟨{fields}⟩ resume after
    (continues_of_ok (by decide +kernel)) (by decide +kernel)
    (by rw [BitVec.add_assoc] <;> rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have cont : a.lr = Standalone.{owner}.Live.loc {w+1} := lr.trans next
  have away := Standalone.{owner}.Live.childClear_{child} {w+2} (by decide)
  obtain ⟨m,d,path,back,⟨mapped,answer⟩,record⟩ :=
    Standalone.{child}.sameRun (plan := mask) Shared.k Standalone.safe Standalone.det code
      clear away (by rw [cont]; decide +kernel) low fetch
      {placed}
      (by rw [cont]; exact step) input entry atV
  have ret : ReturnsN env P a.p0 a.stack 72 48 u d :=
    ReturnsN.ofEC bp mapped input.sp answer.2.1 answer.2.2
  rw [lr] at back
  exact ⟨m,d,path,back,⟨ret,x,y,entry,answer⟩,record⟩"""


def emit(row, plans, specs):
    c, w, target = (row[f] for f in ("caller", "word", "target"))
    caller, spec = specs[c], specs[target]
    parent, child_plan = plans[caller.symbol], plans[spec.symbol]
    owner, child = _camel_name(caller.symbol), _camel_name(spec.symbol)
    key = f"{c}_{w}"
    require((w, spec.symbol) in parent.calls and row["depth"] == child_plan.depth,
            "stale loop call")
    dynamic = row["count"] is None
    indexed = any(a["stride"] for a in row["args"])
    require(dynamic != indexed and len(caller.scalars) == 1, "unsupported iteration context")
    zterm, bind = bind_child(row, child_plan, projections(caller, parent.depth))
    ids = {s.symbol: j for j, s in enumerate(specs)}
    names = (spec.symbol, *chain_children(child_plan, plans))
    placed = "\n      ".join(f"(omit{key}_{ids[name]} hc Shared.args).planAt" for name in names)
    ready = f"(row{key} n)" if dynamic else f"row{key}"
    count = "n" if dynamic else str(row["count"])
    ctx = f"loopCtx{c}" if dynamic else f"(loopCtx{c} z.x{caller.scalars[0].reg} i)"
    params = " (i : Nat) (u : State)" if indexed else ""
    args = f"childArgs{c} z" + (" i u" if indexed else "")
    if indexed:
        component = "Move"
        helpers = _move(child_plan)
        steps, out, length = "m", "m ", "m+1"
        relation = f"""ReturnsN env P a.p0 a.stack 72 48 u d ∧
    ∃ x y, Standalone.{child}.Input env a s₀ x y ∧ Standalone.{child}.Result a s₀ x y d"""
        body = _input(child, owner, w, parent.rows[w+1], placed)
        join = f"""  exact Assembly.visitCounted (A := Pre{c} P z i u) (R := Rel{c} P z i u)
    Shared.k Standalone.safe Standalone.det edge.1 ready enter applyChild"""
    else:
        total, x, pre, post = _fixed(child_plan, plans)
        component, helpers = "Chain", ""
        steps, out, length = str(total), "", str(total+1)
        relation = f"""Returns env P a.p0 a.stack {child_plan.depth} u d ∧
    ∃ {x} mid, ({pre}) s₀ ∧ Run env (Standalone.{child}.bodyCost z) s₀ mid ∧
      At env (Standalone.{child}.Live.loc {child_plan.returns[0]}) mid ∧ ({post}) mid ∧ Run env 1 mid d"""
        body = f"""  obtain ⟨x,mid,d,entry,path,atMid,post,last,back,ret,record⟩ :=
    Standalone.{child}.chainResult (plan := mask)
      Shared.k Standalone.safe Standalone.det (Standalone.linkedCode Shared.args) input clear low fetch
      {placed}
      bp atV
  rw [lr] at back
  exact ⟨d,path.append last,back,⟨ret,x,mid,entry,path,atMid,post,last⟩,record⟩"""
        join = f"""  exact Assembly.visitReturned (A := Pre{c} P z i u) (n := {steps})
    Shared.k Standalone.safe Standalone.det edge.1 ready enter
    (Assembly.returnedBody (R := Rel{c} P z i u {steps}) applyChild)"""
    extra = "(n : Nat) " if dynamic else ""
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Counted
public import CertiFFI.Card.Walk.Continuation
public import {NS}.Ready{c}
public import {NS}.Omit{c}
public import {PROGRAM.card}.Standalone.{child}{component}
public import {PROGRAM.card}.PointReturn
public import {PROGRAM.card}.PlacementFacts

@[expose] public noncomputable section
namespace {NS}
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export KitMem
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open {PROGRAM.card} {PROGRAM.kernel}
open Shared.FunctionEntry Standalone
open CertiFFI.Math.Limbs4 FE OSWitness.Machine
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
attribute [local instance] SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

{helpers}abbrev callPC{key} := locate {c} + BitVec.ofNat 64 (4 * {w})

abbrev childArgs{c} (z : Standalone.{owner}.Args){params} : Standalone.{child}.Args :=
  let pc := callPC{key}
  {zterm}

def Pre{c} (P : VA → Prop) (z : Standalone.{owner}.Args) (i : Nat) (u v : State) :=
  Standalone.{child}.Ready env P ({args}) v ∧ ∃ imm : BitVec 26, BlPost u v imm

def Rel{c} (P : VA → Prop) (z : Standalone.{owner}.Args) (i : Nat) (u : State)
    (_m : Nat) (s₀ d : State) :=
  let a := {args}
{"  let z := a" if not indexed else ""}
  {relation}

variable {{c : CT0Route.Context}} {{P : VA → Prop}} {{s u : State}} {{k : Nat}} {{t : StateSnap}}

private theorem apply{key} (hc : c.base = Shared.base) (z : Standalone.{owner}.Args)
    (i : Nat) (u : State) :
    ∀ v, Pre{c} P z i u v → At env (locate {target}) v →
      ∃ {out}d, Run env {steps} v d ∧ At env (callPC{key}+4#64) d ∧ Rel{c} P z i u {steps} v d ∧
        Recorded (omitPC (EnvelopePlan.access c) (callPC{key}+4#64)) env P {steps} v d := by
  intro v hv atV
  obtain ⟨input,imm,bp⟩ := hv
  let a := {args}
  change Standalone.{child}.Ready env P a v at input
  let mask := omitPC (EnvelopePlan.access c) (callPC{key}+4#64)
  have lr : a.lr = callPC{key}+4#64 := rfl
  have next : callPC{key}+4#64 = Standalone.{owner}.Live.loc {w+1} := by
    unfold callPC{key}
    rw [BitVec.add_assoc]
    rfl
  have clear : Standalone.{child}.Live.Clear a.lr := by
    rw [lr,next]
    exact Standalone.{owner}.Live.childClear_{child} {w+1} (by decide)
  have fetch : ∃ word, env.code a.lr word := by
    rw [lr]
    exact (call{key} hc Shared.args Standalone.safe).2
  have low : a.lr.toNat < 2^55 := by
    obtain ⟨word,hword⟩ := fetch
    have bound := Standalone.safe.low _ _ hword
    omega
{body}

theorem visit{key} (hc : c.base = Shared.base) {{z : Standalone.{owner}.Args}}
    (h : Standalone.{owner}.Ready env P z s) {extra}(i : Nat) (_hi : i < {count})
    (p : Return.Prefix env k callPC{key} s t u)
    (_log : Recorded (EnvelopePlan.access c) env P k s u)
    (mem : Standalone.Mapped P u) (ready : Assembly.Ready {ctx} {ready} i p) :
    ∃ {out}src dst out, Assembly.Visit {ctx} {ready} i p (EnvelopePlan.access c) P ({length})
      (Pre{c} P z i u) (Assembly.Outcome env {steps} (Rel{c} P z i u {steps})) src dst out := by
  have edge := call{key} hc Shared.args Standalone.safe
  have applyChild := apply{key} (P := P) hc z i u
  have enter : ∀ v, Return.Entered (omitPC (EnvelopePlan.access c) (callPC{key}+4#64))
      env P callPC{key} (locate {target}) s t u v → Pre{c} P z i u v := by
    intro v e
    obtain ⟨imm,_,bp⟩ := e.bl
    refine ⟨?_,imm,bp⟩
    have path := p.snap.1.trans e.run.walk
    dsimp only [childArgs{c}]
{indent(bind, "  ")}
{join}

end {NS}
end
"""
