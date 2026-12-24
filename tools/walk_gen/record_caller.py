# SPDX-License-Identifier: Apache-2.0
"""Context shared by the source lift and the recorded subcalls of a framed caller."""
from .program import program
import re
from dataclasses import dataclass

from .function_entry import _camel_name, require
from .record_source import cursors
from .record_compose import composition


def world(name, owner, child, frame, child_frame, calls, buffers):
    total = frame + child_frame
    incoming = f"{name}.Incoming.{child}"
    imports = [f"{program().card}.LivePlacement", f"{program().card}.LoadInner", f"{program().card}.Standalone.{name}Scope",
               f"{program().card}.Standalone.{child}PlacedRegion",
               f"{program().card}.Standalone.{name}To{child}Windows",
               f"{program().card}.Standalone.{name}To{child}",
               "CertiFFI.Card.Entry.RecordedSnapshotCall"]
    t = "".join(f"public import {m}\n" for m in imports)
    t += f"""
@[expose] public noncomputable section
namespace {program().kernel}.{owner}
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt CertiFFI.Card.Walk.OpStep
open {program().card} {program().card}.Standalone {program().card}.Standalone.Indexed
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle
open Gen.{name}Blocks
open Gen.{name}RecordedBlocks (Scope)
set_option autoImplicit false
set_option maxRecDepth 40000

structure World (plan : AccessPlan) (E : Env) (P : BitVec 64 → Prop)
    (s₀ : State) (base : BitVec 64) (init : StateSnap) where
  scope : Scope plan E P s₀ base
  linkedBase : base = Shared.base Gen.{name}.listing
  code : LinkedCode E
  childRows : ∀ i < Gen.{child}.count, plan (Gen.{child}Blocks.pcAt base i) =
    some (Gen.{child}.operands i,width{child} i)
  args : {name}.Args
  parent : State
  ready : {name}.Ready E P args parent
  snap : atSnap s₀ init parent
  budget : ByteBudget E s₀ (stack init - {child_frame}#64) {child_frame}

variable {{plan : AccessPlan}} {{E : Env}} {{P : BitVec 64 → Prop}} {{s₀ : State}}
  {{base : BitVec 64}} {{init : StateSnap}} (ctx : World plan E P s₀ base init)

theorem World.sp : init.sp = ctx.args.stack + {total}#64 :=
  ctx.snap.2.2.1.symm.trans ctx.ready.sp

include ctx in
theorem World.frame : SpanAt P (stack init) {frame} 16 :=
  ctx.ready.frame.subspan {child_frame} (by decide) (by rw [stack,ctx.sp]; bv_omega) (by decide) (by decide)
"""
    for reg, size, align in buffers:
        t += f"""
include ctx in
theorem World.span{reg} : SpanAt P init.g[{reg}] {size} {align} := by
  have h := ctx.ready.reg{reg}
  rw [ctx.snap.2.1] at h
  rw [h]
  exact ctx.ready.span{reg}
"""
    t += f"""
def RecordedSite (plan : AccessPlan) (E : Env) (base : BitVec 64) (i : Nat) : Prop :=
  ∃ w imm d, BlSite E (pcAt base i) (Gen.{child}Blocks.pcAt base 0) w imm ∧
    plan (pcAt base i) = some (.bl imm,d) ∧ w.extractLsb' 12 20 ≠ 0xD69F0#20
"""
    for i in calls:
        t += f"""
include ctx in
theorem World.site{i} : RecordedSite plan E base {i} := by
  have row := ctx.scope.rows {i} (by decide)
  have link := ctx.code.bl {incoming}.bl_{i}
  rw [ctx.linkedBase] at row ⊢
  rw [show Shared.base Gen.{child}.listing = Shared.base Gen.{name}.listing by same_base] at link
  exact ⟨_,_,width{name} {i},link,row,by decide +kernel⟩
"""
    return t + f"end {program().kernel}.{owner}\nend\n"

@dataclass(frozen=True)
class Caller:
    owner: str
    child: str
    cursors: dict
    sources: dict
    extras: tuple
    facts: str
    invoke: str
    window: str
    calls: dict
    bypass: tuple[int, ...]
    stack: str
    restore: str


def _windows(plan, spec):
    """Bind a window at its reached loop head, child, or named helper."""
    bound = plan.bindings
    blocks = {b.start: b.idx for b in plan.blocks}
    calls, loops, masks = dict(spec.calls), {}, {}
    for region in bound.regions:
        loop = region.loop
        require(loop.window.strip(), "missing loop window")
        sites = [s for s in bound.sites if s.head == loop.head]
        if sites:
            require(not loop.helper and len(sites) == 1 and sites[0].pc not in calls,
                    "ambiguous loop child window")
            calls[sites[0].pc] = loop.window
        elif loop.helper:
            require(loop.helper not in masks, "duplicate loop helper")
            masks[loop.helper] = loop.window
        else:
            require(loop.head in blocks, "missing copy block")
            loops[blocks[loop.head]] = loop.window
    reached = bound.select(calls, spec.bypass)
    return {s.pc: calls[s.pc] for s in reached}, loops, masks


def tracked(root, modules):
    sources = {}
    for m in modules:
        require(re.fullmatch(r"[A-Za-z]\w*(?:\.[A-Za-z]\w*)*", m) and m not in sources,
                "invalid or duplicate module")
        file = root.joinpath(*m.split(".")).with_suffix(".lean")
        require(file.is_file() and file == file.resolve(), "missing caller source")
        sources[m] = file.read_text()
    return sources


def emit_caller(p, spec, *, deck=None):
    """Consume an indexed caller and a single recorded leaf, including its RET."""
    require(p.spec.frame > 0 and p.depth > p.spec.frame and len(p.returns) == 1,
            "expected framed caller with one return")
    require(spec.calls and spec.calls.keys() <= dict(p.calls).keys() and
            {s for _, s in p.calls} == {spec.child}, "unexpected recorded child")
    calls, loops, masks = _windows(p, spec)
    require(all(re.fullmatch(r"[A-Za-z]\w*(?:\.[A-Za-z]\w*)*", m)
                for m in (spec.owner, *spec.sources, *spec.extras)), "invalid caller module")
    name, child = _camel_name(p.spec.symbol), _camel_name(spec.child)
    buffers = [(b.reg, b.size, b.align) for b in p.spec.buffers
               if b.reg is not None and b.mode == "r" and isinstance(b.size, int)]
    head = "/- SPDX-License-Identifier: Apache-2.0 -/\nmodule\n"
    imports = "".join(f"public import {program().kernel}.{m}\n" for m in (*spec.sources, *spec.extras))
    body = world(name, spec.owner, child, p.spec.frame, p.depth - p.spec.frame,
                 list(calls), buffers)
    end = f"end {program().kernel}.{spec.owner}\nend\n"
    require(body.endswith(end), "unexpected caller namespace")
    context = head + imports + body[:-len(end)] + spec.facts + end
    proof = composition(name, spec.sources.values(), child, spec.invoke, spec.window,
                        calls, loops, masks, p.frame_reads(spec.stack, spec.restore), p.returns[0])
    link = head + f"""public import {program().card}.Standalone.{name}Cursors
public import {program().card}.Standalone.{name}World
@[expose] public noncomputable section
open {program().card}.Standalone
open CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.Region
{proof}end
"""
    result = {"Cursors": cursors(name, spec.cursors), "World": context, "Link": link}
    if deck is not None:
        from .region_link import emit_placed_region
        result["PlacedRegion"] = emit_placed_region(p, program().kernel + "." + spec.owner, deck=deck, child=spec.child)
    return result
