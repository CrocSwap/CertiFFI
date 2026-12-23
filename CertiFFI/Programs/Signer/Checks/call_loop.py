# SPDX-License-Identifier: Apache-2.0
"""Close a single-call loop from the reached prefix and typed child visit."""
from generate import PROGRAM, require
from walk_gen.ct0 import _camel_name
from walk_gen.safety.equations import projections
from walk_gen.safety.loop_tail import resume_registers, tail
from walk_gen.safety.loop_visit import emit_join, costs
from call_loop_child import _fixed


def emit(data, row, keeps, schedules, specs):
    c, w = row["caller"], row["word"]
    key = f"{c}_{w}"
    plan = data.plan
    loop, = [l for l in data.loops if w in l.calls]
    block, = [b for b in plan.blocks if b.start == w+1]
    require(loop.calls == (w,) and row["count"] == loop.count and
            block.end == loop.exit and not any(data.fields[block.idx]),
            "expected a single returned register segment")
    name = _camel_name(plan.spec.symbol)
    ns = PROGRAM.kernel + ".CallSafety.Gen"
    listing = f"{PROGRAM.gen}.{name}.listing"
    dyn = loop.count is None
    api = "LoopVisit" if dyn else "LoopCounted"
    record = "LiveRecord" if dyn else "Record"
    child = schedules[specs[row["target"]].symbol]
    require((w, child.spec.symbol) in plan.calls and len(plan.spec.scalars) == 1,
            "stale loop call or scalar")
    scalar = f"z.x{plan.spec.scalars[0].reg}"
    count = f"{scalar}.toNat" if dyn else str(loop.count)
    given = f"{count} " if dyn else ""
    ctx = f"loopCtx{c}" if dyn else f"(loopCtx{c} {scalar} i)"
    header = f"LoopRegs{c} s " + (count if dyn else scalar)
    row_ref = f"(row{key} {count})" if dyn else f"row{key}"
    args = f"ready{key} hc h {given}"
    child_steps = {}
    post = f"Rel{c} P z"
    if dyn:
        total = _fixed(child, schedules)[0]
        child_steps[w] = total+1
        post = f"fun i u => Assembly.Outcome env {total} (Rel{c} P z i u {total})"
    cost = costs(plan.rows, loop, child_steps=child_steps, counted=not dyn)
    rel = f"Rel{c} P z i u " + (str(cost.length-1) if dyn else "n")
    goal = f"Guarded {cost.skip}" if dyn else "Done"
    sched = f"schedule{key} c P z s"
    facts = f"""fun i t u => Standalone.Mapped P u ∧ {header} i t ∧
      ∃ k, ∃ p : Return.Prefix env k callPC{key} s t u, Assembly.Ready {ctx} {row_ref} i p"""
    invoke = f"""  obtain ⟨mapped,_,_,_,ready⟩ := hLoop.facts
  exact visit{key} hc h {given}i hi p log mapped (ready.reindex p)"""
    setup = ""
    skip = None
    if dyn:
        setup = f"""  obtain ⟨trips,binding,paths⟩ := prefix{c} hc h initial
  subst trips
"""
        skip = f"""  change {count} = 0 at hZero
  rcases paths with ⟨_,v,t,p,log,mem,path⟩ | ⟨pos,_⟩
  · exact ⟨v,path,p.cursor,mem,log⟩
  · exact False.elim ((Nat.ne_of_gt pos) hZero)"""
        start = f"""  change 0 < {count} at hPositive
  obtain ⟨_,v,t₀,head,log0,mem0,seed,path⟩ := paths.resolve_left
    (fun zero => (Nat.ne_of_gt hPositive) zero.1)
"""
        pos = "hPositive"
    else:
        start = f"""  obtain ⟨v,head,log0,mem0,path⟩ :=
    prefix{c} hc h Standalone.safe Standalone.det (Standalone.linkedCode Shared.args) initial
  have seed := seed{c} h
"""
        pos = "(by decide)"
    start += f"""  obtain ⟨t,u,p,log,mem,ready,regs,_,_,segment⟩ :=
    {args}0 {pos} head log0 mem0 seed
  exact ⟨u,path.append segment,p.cursor,⟨t,p.snap,mem,regs,_,p,ready⟩,log⟩"""
    steps = data.snapshots[block.idx]
    eq = projections(plan.rows, data.steps, steps)
    body = data.block(block.idx, address=eq.address, sp=eq.sp, source="dst", env="env")
    carries = resume_registers(data.steps, loop, keeps[w])
    common = f"""  intro x _ same
  subst x
  let prior := p
  obtain ⟨_,regs,_⟩ := hLoop.facts
  unfold {api}.Schedule.Here.call at visit
  obtain ⟨post,view⟩ := Assembly.Visit.endpoint (R := {rel}) visit Shared.k
  subst out
  have ret := post.1
  have res := visit.resumed
  let base := Shared.base {listing}
  let g := dst.regs.gpr
  let sp := dst.regs.SP_EL0
  let fl : Option (BitVec 4) := none
  let V := el0ReadByte? (seeReset dst)
  let plan := EnvelopePlan.access c
  have placement := placed{c} hc Shared.args
  have code := Standalone.{name}.Live.codeOfLookup (E := env) placement.code
  have good := Standalone.safe
  have det := Standalone.det
  have atPC : At env (pcAt base {block.start}) dst := by
    have step : callPC{key} + 4#64 = pcAt base {block.start} := by
      unfold callPC{key}
      rw [BitVec.add_assoc]
      rfl
    rw [← step]
    exact res.next.cursor
  have init : atState s g sp fl V dst := res.next.snap
{carries}{body}"""

    def branch(taken):
        return common + tail(plan.rows, data.steps, steps, loop, taken=taken,
                             count=count, header=header) + """  have mapped := h.memory.atSnapshot moved ret.mem.present
  have path := run.append edge
  have segment := record.append event
"""

    again = branch(True) + f"""  have history := (res.record log).append segment
  have head : Return.Prefix env _ (locate {c} + BitVec.ofNat 64 (4 * {loop.head})) s t v :=
    ⟨history.run,after,moved⟩
  obtain ⟨next,u',p',_,mem,ready,regs',_,backLog,backRun⟩ :=
    {args}(i+1) direction head history mapped nextRegs
  exact ⟨u',path.append backRun,p'.cursor,⟨next,p'.snap,mem,regs',_,p',ready⟩,
    segment.append backLog⟩"""
    leave = branch(False) + "  exact ⟨v,path,after,mapped,segment⟩"
    declaration, proof = emit_join(
        plan.rows, loop, child_steps=child_steps, preserves=keeps, name="joined",
        facts=facts, row=row_ref, context=ctx if dyn else f"loopCtx{c} {scalar} 0",
        values=f"fun i => {ctx}.values", active=f"fun i => {ctx}.active",
        pre=f"Pre{c} P z", post=post, result="Standalone.Mapped P",
        start=start, invoke=invoke, again=again, leave=leave, counted=not dyn,
        count=count if dyn else None, skip=skip, env="env", plan="EnvelopePlan.access c",
        schedule=sched)
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {ns}.LoopChild{key}
public import {PROGRAM.gen}.{name}{record}{block.idx}
public import CertiFFI.Card.Entry.CallSafety.{api}
public import CertiFFI.Card.Entry.CallSafety.LoopReady
public import CertiFFI.Card.Entry.CallSafety.LoopBranch
public import CertiFFI.Card.Entry.CallSafety.LoopControl

@[expose] public noncomputable section
namespace {ns}
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Rules.Release.Export KitMem
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open {PROGRAM.card} Shared.FunctionEntry
open {PROGRAM.gen}.{name}Blocks {PROGRAM.gen}.{name}Records
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def schedule{key} (c : CT0Route.Context) (P : VA → Prop) (z : Standalone.{name}.Args)
    (s : State) : {api}.Schedule := {declaration}

theorem loop{key} {{c : CT0Route.Context}} {{P : VA → Prop}} {{z : Standalone.{name}.Args}} {{s : State}}
    (hc : c.base = Shared.base) (h : Standalone.{name}.Ready env P z s)
    (initial : Return.Prefix env 0 (locate {c} + BitVec.ofNat 64 (4*0)) s (Entries.initialSnap s) s) :
    ({sched}).{goal} := by
{setup}{proof}  exact joined

end {ns}
end
"""
