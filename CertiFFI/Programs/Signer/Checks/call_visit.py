# SPDX-License-Identifier: Apache-2.0
"""Specialize registered chain contracts to proved call prefixes."""
from generate import PROGRAM, require
from walk_gen.ct0 import _camel_name
from walk_gen.function_entry import field_terms, pairs
from field_descriptions import FIELD_CHAINS
from scalar_descriptions import SCALAR_LEAVES
from walk_gen.function_chain import chain_children
from walk_gen.function_field_chain import descent
from walk_gen.function_field_groups import _shape as grouped_shape
from walk_gen.safety.visit import returned
from call_start import projections

NS = PROGRAM.kernel + ".CallSafety.Gen"


def _child(row, callee, roots):
    """Static allocation projections for unconditional pointer arguments."""
    require(row["guard"] == 0 and row["count"] == 1, "requires an indexed binding")
    spec, depth = callee.spec, callee.depth
    require(not spec.scalars and not list(pairs(spec)), "additional child predicates")
    require(len(row["args"]) == len(row["windows"]) == len(spec.buffers), "pointer count")
    stack = roots[0]
    top = stack["size"] + row["sp"]
    bot = top - depth
    require(0 <= bot <= top <= stack["size"] and bot % 16 == 0, "child frame")
    data = [f"z.stack + {bot}#64", "pc + 4#64"]
    fields = ["by rw [bp.sp,stackEq,BitVec.add_assoc] <;> rfl",
              "Standalone.link bp p.cursor.1",
              f"(h.budget.carry path).slice {bot//16} {depth} (by decide)",
              f"h.frame.subspan {bot} (by decide) rfl (by decide) (by decide)",
              "mem.jump bp e.run"]
    steps = [f"  have stackEq := Assembly.atOffset {stack['size']} {top} ({row['sp']}) h.sp ready.args.2.2.1 (by decide)"]
    for b, window in zip(spec.buffers, row["windows"], strict=True):
        pos, = [j for j, a in enumerate(row["args"]) if a["reg"] == b.reg]
        a = row["args"][pos]
        origin = a["root"]
        require(a["source"] == "root" and a["width"] == 64 and not a["stride"]
                and origin in roots and origin < 32 and window["root"] == origin
                and b.active == "True" and isinstance(b.size, int)
                and window["span"] == dict(off=a["off"], stride=0, size=b.size),
                "requires a static register or frame root")
        src = roots[origin]
        bias = src["size"] if not origin else 0
        off = bias + a["off"]
        require(0 <= off and off + b.size <= src["size"], "outside caller allocation")
        reg = src["reg"] if not origin else f"({src['reg']}.trans (BitVec.add_zero _).symm)"
        root = "s.regs.SP_EL0" if not origin else f"s.regs.gpr[{origin-1}]"
        data.append(f"{src['base']} + {off}#64")
        steps.extend([
            f"  have raw{pos} : u.regs.gpr[{b.reg}] = {root} + BitVec.ofInt 64 ({a['off']}) := by",
            f"    obtain ⟨_,bind⟩ := ready.args.2.2.2 (row{row['caller']}_{row['word']}.args[{pos}]'(by decide)) (by decide)",
            "    exact bind",
            f"  have reg{pos} := Assembly.atOffset {bias} {off} ({a['off']}) {reg} raw{pos} (by decide)"])
        fit = f"(by decide : {off} + {b.size} ≤ {src['size']})"
        apart = (f"Apart.localSlots h.frame {bot} {off} (u := {depth}) (v := {b.size}) (by decide) {fit} (by decide)"
                 if not origin else
                 f"{src['apart']}.subwindows h.frame {src['span']} {bot} {off} (u := {depth}) (v := {b.size}) (by decide) {fit}")
        fields.extend([f"Standalone.arg bp {b.reg} (by decide) reg{pos}",
                       f"{src['span']}.subspan {off} {fit} rfl (by decide) (by decide)", apart])
        if b.writable:
            require(src["write"], "no write grant")
            fields.append((f"Standalone.slices (h.budget.carry path) {off} {fit}" if not origin
                           else f"Standalone.forwardWrite {src['write']} path {off} {fit}"))
    steps.append("  exact ⟨" + ",\n    ".join(fields) + "⟩")
    return "⟨" + ", ".join(data) + "⟩", "\n".join(steps)


def leaf_mode(plan):
    """Registered frame-free scalar leaves, classified by buffer layout."""
    spec = plan.spec
    if spec.symbol not in SCALAR_LEAVES:
        return ""
    require(not (plan.depth or plan.calls or spec.scalars or spec.loops)
            and len(plan.returns) == 1, "unsupported scalar schedule")
    shape = [(b.reg, b.mode, b.size, b.align, b.active) for b in spec.buffers]
    if shape == [(0, "w", 32, 8, "True"), (1, "r", 32, 1, "True")]:
        return "bytes"
    if shape == [(0, "r", 32, 8, "True")]:
        return "read"
    raise ValueError("unsupported scalar leaf layout")


def emit(row, plans, specs, *, interior=False):
    """A prefix from entry followed by a typed child which already counts RET."""
    c, w, t = (row[k] for k in ("caller", "word", "target"))
    caller, target = specs[c], specs[t]
    owner, child = (_camel_name(s.symbol) for s in (caller, target))
    parent, callee = (plans[s.symbol] for s in (caller, target))
    require(not caller.scalars, "requires scalar caller projections")
    require((w, target.symbol) in parent.calls, "stale call target")
    require(interior == (parent.calls[0][0] != w), "wrong prefix kind")
    require(any(b.end == w and b.kind == "fall" and (interior or b.start == 0)
                for b in parent.blocks), "missing straight-line arrival")
    require(row["depth"] == callee.depth, "stale child depth")
    group = FIELD_CHAINS.get(target.symbol)
    if group:
        grouped_shape(callee, plans, group)
        chain = [callee, *(plans[s] for s in chain_children(callee, plans))]
    else:
        chain = descent(callee, plans)
    ids = {s.symbol: j for j, s in enumerate(specs)}
    key = f"{c}_{w}"
    if interior:
        source, count, snap = f"To{key}", "k", "t"
        params = " {k : Nat} {t : StateSnap}"
        witness = f"∃ k t u, {source}.Reached c P a s k t u ∧"
        reach = f"""  obtain ⟨k,t,u,prior⟩ := {source}.reach hc h initial
  have copy := prior
  obtain ⟨p,log,mem,ready,_⟩ := copy
  let z := childArgs a"""
        intro = "k,t,u,prior"
    else:
        source, count, snap = f"Ready{c}", str(w), f"(snapshot{c} s)"
        params, witness, intro = "", "∃ u,", "u"
        reach = f"""  obtain ⟨u,p,log,mem⟩ := prefix{c} hc h Standalone.safe Standalone.det
    (Standalone.linkedCode Shared.args) initial
  let z := childArgs a
  have ready := ready{key} h p mem"""
    zterm, bind = _child(row, callee, projections(caller, parent.depth))
    leaf = leaf_mode(callee)
    loc = callee.returns[0]
    finish = "Run env 1 mid d"
    if leaf:
        bufs, vals, dest = target.buffers, ["x"], "z.p0"
        pre = (f"Standalone.{child}.Input env z s₀ x" if leaf == "bytes"
               else f"Standalone.{child}.Input z s₀ x s₀")
        post = f"Standalone.{child}.Result z s₀ x mid"
        same = (" ∧ (∀ q, CertiFFI.Card.Rules.Release.Export.KitMem.Untagged q → el0ReadByte? d q = el0ReadByte? u q)"
                if leaf == "read" else "")
        finish = f"({finish} ∧ RetPost mid d CalleeFrame.retX30Fields{same})"
    else:
        bufs, _, vals, _, _, expand = field_terms(target, callee.depth, env="env")
        require(vals and all(b.size == 32 and b.align == 8 for b in bufs),
                "unregistered return relation")
        dest = "z.stack" if len(bufs) == 1 and bufs[0].mode == "r" else "z.p0"
        pre, post = f"({expand(target.pre)}) s₀", f"({expand(target.post)}) mid"
    places = [f"(omit{key}_{ids[item.spec.symbol]} hc Shared.args).planAt"
              for item in chain]
    placed = "\n      ".join(places)
    # Same two-stage, link-save-only frame supported by emit_field_chain.
    # Its exact return contract records the frame only. Independently recover
    # the typed relation on that same run, including in-place output aliases.
    raw = (len(chain) == 2 and chain[1].depth == 0 and not target.loops
           and callee.depth == target.frame == 16 and len(bufs) == 3)
    imports = "public import CertiFFI.Card.Entry.CallSafety.Outcome"
    if leaf:
        extra = ",same" if leaf == "read" else ""
        apply = f"""  obtain ⟨x,mid,d,entry,body,atMid,post,last,back,rp,ret{extra},record⟩ :=
    Standalone.{child}.liveReturn (plan := omitPC (EnvelopePlan.access c) (pc+4#64))
      Shared.k Standalone.safe Standalone.det (Standalone.linkedCode Shared.args) input clear low fetch
      {placed}
      bp atV
  rw [lr] at back
  exact ⟨d,body.append last,back,⟨x,mid,entry,body,atMid,post,⟨last,rp{extra}⟩,ret⟩,record⟩"""
    elif group:
        require(len(vals) == 1, "unregistered group input")
        imports = "public import CertiFFI.Card.Entry.CallSafety.Counted"
        apply = f"""  obtain ⟨a,bytes⟩ := input.memory.value input.span1
  have entry := Standalone.{child}.groupInput input a bytes
  obtain ⟨m,mid,d,run,atMid,post,last,back,ret,record⟩ :=
    Standalone.{child}.internalResult (plan := omitPC (EnvelopePlan.access c) (pc+4#64))
      Shared.k Standalone.safe Standalone.det (Standalone.linkedCode Shared.args)
      input bytes clear low fetch
      {placed}
      bp atV
  rw [lr] at back
  exact ⟨m+1,d,run.append last,back,⟨a,mid,m,rfl,entry,run,atMid,post,last,ret⟩,record⟩"""
    elif raw:
        require(len(vals) == 2, "unregistered raw frame relation")
        nested = _camel_name(chain[1].spec.symbol)
        imports = ("public import CertiFFI.Card.Entry.CallSafety.Recover\n"
                   f"public import {PROGRAM.card}.Standalone.{child}Joint")
        apply = f"""  obtain ⟨d,actual,back,ret,record⟩ :=
    Standalone.{child}.chainReturn (plan := omitPC (EnvelopePlan.access c) (pc+4#64))
      Shared.k Standalone.safe Standalone.det (Standalone.linkedCode Shared.args) input clear low fetch
      {placed}
      bp atV
  have outside : Standalone.{child}.Outside z.lr := ⟨clear.here,⟨clear.in{nested}.here⟩⟩
  have rows : Standalone.{child}.Rows (omitPC (EnvelopePlan.access c) (pc+4#64)) :=
    ⟨{places[0]},⟨{places[1]}⟩⟩
  obtain ⟨a,b,entry⟩ := input.input
  obtain ⟨m,mid,front,atMid,⟨⟨_,lrMid⟩,post⟩,partialLog⟩ :=
    Standalone.{child}.recover Shared.k input outside low rows a b entry v atV rfl
  have away : Standalone.{child}.Live.loc {loc} ≠ pc+4#64 := by
    rw [← lr]
    exact clear.here {loc} (by decide)
  have retRow := (ret{t}_{loc} hc Shared.args).omit away
  rw [lr] at back fetch lrMid
  obtain ⟨run,last⟩ := Return.recover Shared.k Standalone.safe Standalone.det
    retRow fetch actual back record front atMid lrMid partialLog
  exact ⟨d,actual,back,⟨a,b,mid,entry,run,atMid,post,last,ret⟩,record⟩"""
    else:
        apply = f"""  obtain ⟨{','.join(vals)},mid,d,entry,run,atMid,post,last,back,ret,record⟩ :=
    Standalone.{child}.chainResult (plan := omitPC (EnvelopePlan.access c) (pc+4#64))
      Shared.k Standalone.safe Standalone.det (Standalone.linkedCode Shared.args) input clear low fetch
      {placed}
      bp atV
  rw [lr] at back
  exact ⟨d,run.append last,back,⟨{','.join(vals)},mid,entry,run,atMid,post,last,ret⟩,record⟩"""
    proof = returned(pre="admitted P z u", relation="result P z u", cost="cost z",
                     entry="enterChild h p mem ready", result="applyChild hc u z rfl",
                     kernel="Shared.k", good="Standalone.safe", det="Standalone.det",
                     call="edge.1", counted=bool(group))
    component = "Internal" if group else "Chain"
    cost_decl = "" if group else (
        f"abbrev cost (z : Standalone.{child}.Args) := Standalone.{child}.bodyCost z + 1\n\n")
    steps = "n" if group else "cost z"
    quantified = "n " if group else ""
    params_result = "(u : State) (n : Nat) (s₀ d : State)" if group else "(u s₀ d : State)"
    bind_steps = " m, n = m+1 ∧" if group else ","
    body_steps = "m" if group else f"(Standalone.{child}.bodyCost z)"
    if leaf:
        component = "Scalar"
        body_steps = str(loc)
        cost_decl = f"abbrev cost (_z : Standalone.{child}.Args) := {loc} + 1\n\n"
    rel = "result P z u n" if group else "result P z u"
    intro_result = "n,src,dst,out" if group else "src,dst,out"
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
{imports}
public import {NS}.{source}
public import {NS}.Omit{c}
public import {PROGRAM.card}.Standalone.{child}{component}
public import {PROGRAM.card}.PlacementFacts

@[expose] public noncomputable section
namespace {NS}.Visit{key}
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open {PROGRAM.card} {PROGRAM.kernel}
open Shared.FunctionEntry
open Standalone
open CertiFFI.Math.Limbs4 FE OSWitness.Machine
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

abbrev pc := locate {c} + BitVec.ofNat 64 (4 * {w})
abbrev ctx := context (fun _ => 0) (fun _ => False)
abbrev childArgs (z : Standalone.{owner}.Args) : Standalone.{child}.Args :=
  {zterm}

{cost_decl}def admitted (P : VA → Prop) (z : Standalone.{child}.Args) (u v : State) :=
  Standalone.{child}.Ready env P z v ∧ ∃ imm : BitVec 26, BlPost u v imm

def result (P : VA → Prop) (z : Standalone.{child}.Args) {params_result} :=
  ∃ {' '.join(vals)} mid{bind_steps} {pre} ∧
    Run env {body_steps} s₀ mid ∧ At env (Standalone.{child}.Live.loc {loc}) mid ∧
    {post} ∧ {finish} ∧ Standalone.Returns env P {dest} z.stack {callee.depth} u d

variable {{c : CT0Route.Context}} {{P : VA → Prop}} {{s u : State}}

theorem enterChild{params} {{a : Standalone.{owner}.Args}} (h : Standalone.{owner}.Ready env P a s)
    (p : Return.Prefix env {count} pc s {snap} u) (mem : Standalone.Mapped P u)
    (ready : Assembly.Ready ctx row{key} 0 p) :
    ∀ v, Return.Entered (omitPC (EnvelopePlan.access c) (pc+4#64)) env P pc (locate {t})
      s {snap} u v → admitted P (childArgs a) u v := by
  intro v e
  obtain ⟨imm,_,bp⟩ := e.bl
  refine ⟨?_,imm,bp⟩
  have path := p.snap.1.trans e.run.walk
  unfold childArgs
{bind}

theorem applyChild (hc : c.base = Shared.base) (u : State) (z : Standalone.{child}.Args)
    (lr : z.lr = pc+4#64) :
    ∀ v, admitted P z u v → At env (locate {t}) v →
      ∃ {quantified}d, Run env ({steps}) v d ∧ At env (pc+4#64) d ∧ {rel} v d ∧
        Recorded (omitPC (EnvelopePlan.access c) (pc+4#64)) env P ({steps}) v d := by
  intro v hv atV
  obtain ⟨input,imm,bp⟩ := hv
  have clear : Standalone.{child}.Live.Clear z.lr := by
    rw [lr]
    have next : pc + 4#64 = Standalone.{owner}.Live.loc {w+1} := by
      unfold pc
      rw [BitVec.add_assoc]
      rfl
    rw [next]
    exact Standalone.{owner}.Live.childClear_{child} {w+1} (by decide)
  have fetch : ∃ word, env.code z.lr word := by
    rw [lr]
    exact (call{key} hc Shared.args Standalone.safe).2
  have low : z.lr.toNat < 2^55 := by
    obtain ⟨word,hword⟩ := fetch
    exact Standalone.safe.low _ _ hword
{apply}

def Checked (c : CT0Route.Context) (P : VA → Prop) (a : Standalone.{owner}.Args) (s : State) :=
  let z := childArgs a
  {witness} ∃ p : Return.Prefix env {count} pc s {snap} u,
    Recorded (EnvelopePlan.access c) env P {count} s u ∧ ∃ {quantified}src dst out,
    Assembly.Visit ctx row{key} 0 p (EnvelopePlan.access c) P ({steps}+1)
      (admitted P z u) (Assembly.Outcome env ({steps}) ({rel})) src dst out ∧
    {rel} src dst ∧ out = Assembly.returnedSnap dst ∧
    Return.Prefix env ({count}+({steps}+1)) (pc+4#64) s out dst ∧
    Recorded (EnvelopePlan.access c) env P ({count}+({steps}+1)) s dst

theorem check (hc : c.base = Shared.base) {{a : Standalone.{owner}.Args}}
    (h : Standalone.{owner}.Ready env P a s)
    (initial : Return.Prefix env 0 (locate {c} + BitVec.ofNat 64 (4 * 0)) s (Entries.initialSnap s) s) :
    Checked c P a s := by
{reach}
  have edge := call{key} hc Shared.args Standalone.safe
{proof}  exact ⟨{intro},p,log,{intro_result},visit,post,view,resumed,complete⟩

theorem inhabitedVisit (i : Fin 2) :
    Checked ((Entries.{caller.symbol}).site.context i) scope
      (Standalone.{owner}.fixture Shared.args.ret) ((Entries.{caller.symbol}).site.start i) := by
  obtain ⟨h,initial,_⟩ := start{c} i
  exact check rfl h initial

end {NS}.Visit{key}
end
"""
