# SPDX-License-Identifier: Apache-2.0
"""Discharge the typed call at a reached loop iteration."""
from dataclasses import dataclass
from textwrap import indent

from ..encodings import require
from ..program import Program
from ..ct0 import _camel_name
from ..function_chain import chain_children
from ..function_entry import field_terms
from ..function_field_chain import descent, _cost


@dataclass(frozen=True)
class LoopInterface:
    """Program names shared by a call loop, its child and the entry bridge."""
    program: Program
    context: str
    access: str
    child_imports: tuple[str, ...] = ()
    child_opens: tuple[str, ...] = ()


@dataclass(frozen=True)
class CountedChild:
    """Typed child proof for an indexed call whose duration is existential."""
    component: str
    helpers: str
    relation: str
    proof: str


def fixed_chain(plan, plans):
    """Duration and assertions for one fixed-cost unary field chain."""
    chain = descent(plan, plans)
    total = _cost(chain)
    spec = plan.spec
    bufs, _, vals, _, _, expand = field_terms(spec, plan.depth, env="env")
    require(not spec.scalars and len(vals) == 1 and len(bufs) == 2 and
            all(b.size == 32 and b.align == 8 for b in bufs), "unregistered unary chain")
    return total, vals[0], expand(spec.pre), expand(spec.post)


def emit(interface, row, plans, specs, *, bind, counted):
    """The binder projects actual arguments, the counted callback supplies the typed result."""
    ns = interface.program.kernel + ".CallSafety.Gen"
    imports = "".join(f"public import {name}\n" for name in interface.child_imports)
    opens = "".join(f"open {names}\n" for names in interface.child_opens)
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
    zterm, binding = bind(row, child_plan, parent)
    ids = {s.symbol: j for j, s in enumerate(specs)}
    names = (spec.symbol, *chain_children(child_plan, plans))
    placed = "\n      ".join(f"(omit{key}_{ids[name]} hc Shared.args).planAt" for name in names)
    ready = f"(row{key} n)" if dynamic else f"row{key}"
    count = "n" if dynamic else str(row["count"])
    ctx = f"loopCtx{c}" if dynamic else f"(loopCtx{c} z.x{caller.scalars[0].reg} i)"
    params = " (i : Nat) (u : State)" if indexed else ""
    args = f"childArgs{c} z" + (" i u" if indexed else "")
    if indexed:
        result = counted(child_plan, child, owner, w, parent.rows[w+1], placed)
        component, helpers = result.component, result.helpers
        relation, body = result.relation, result.proof
        steps, out, length = "m", "m ", "m+1"
        join = f"""  exact Assembly.visitCounted (A := Pre{c} P z i u) (R := Rel{c} P z i u)
    Shared.k Standalone.safe Standalone.det edge.1 ready enter applyChild"""
    else:
        total, x, pre, post = fixed_chain(child_plan, plans)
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
public import {ns}.Ready{c}
public import {ns}.Omit{c}
public import {interface.program.card}.Standalone.{child}{component}
{imports}
@[expose] public noncomputable section
namespace {ns}
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export KitMem
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open {interface.program.card} {interface.program.kernel}
open Shared.FunctionEntry Standalone
{opens}open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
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

variable {{c : {interface.context}}} {{P : VA → Prop}} {{s u : State}} {{k : Nat}} {{t : StateSnap}}

private theorem apply{key} (hc : c.base = Shared.base) (z : Standalone.{owner}.Args)
    (i : Nat) (u : State) :
    ∀ v, Pre{c} P z i u v → At env (locate {target}) v →
      ∃ {out}d, Run env {steps} v d ∧ At env (callPC{key}+4#64) d ∧ Rel{c} P z i u {steps} v d ∧
        Recorded (omitPC ({interface.access} c) (callPC{key}+4#64)) env P {steps} v d := by
  intro v hv atV
  obtain ⟨input,imm,bp⟩ := hv
  let a := {args}
  change Standalone.{child}.Ready env P a v at input
  let mask := omitPC ({interface.access} c) (callPC{key}+4#64)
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
    (_log : Recorded ({interface.access} c) env P k s u)
    (mem : Standalone.Mapped P u) (ready : Assembly.Ready {ctx} {ready} i p) :
    ∃ {out}src dst out, Assembly.Visit {ctx} {ready} i p ({interface.access} c) P ({length})
      (Pre{c} P z i u) (Assembly.Outcome env {steps} (Rel{c} P z i u {steps})) src dst out := by
  have edge := call{key} hc Shared.args Standalone.safe
  have applyChild := apply{key} (P := P) hc z i u
  have enter : ∀ v, Return.Entered (omitPC ({interface.access} c) (callPC{key}+4#64))
      env P callPC{key} (locate {target}) s t u v → Pre{c} P z i u v := by
    intro v e
    obtain ⟨imm,_,bp⟩ := e.bl
    refine ⟨?_,imm,bp⟩
    have path := p.snap.1.trans e.run.walk
    dsimp only [childArgs{c}]
{indent(binding, "  ")}
{join}

end {ns}
end
"""
