# SPDX-License-Identifier: Apache-2.0
"""Resume an ordinary block from the first checked child and carry its live register roots."""
from generate import PROGRAM, require
from walk_gen.ct0 import _camel_name
from walk_gen.function_entry import field_terms
from walk_gen.safety.equations import projections
from walk_gen.safety.transfer import trace
from call_ready import equation


def origin(root):
    require(0 <= root <= 31, "non-register origin")
    return "s.regs.SP_EL0" if not root else f"s.regs.gpr[{root-1}]"


def residuals(data, rows, c):
    """Find entry registers read by later blocks after a child return."""
    wanted = set()
    for block in data.plan.blocks[1:]:
        row = rows.get((c, block.end))
        if not row:
            continue
        local = trace(data.plan.rows[block.start:block.end])
        used = [local[-1].after.regs[a["reg"]] for a in row["args"]]
        used.extend(step.access.ea for step in local if step.access)
        for expr in used:
            if expr and expr.source == "root" and 20 <= expr.root <= 30:
                wanted.add(expr.root - 1)
    return sorted(wanted)


def hold(data, block, eq, regs):
    if not regs:
        return "def Held (_s _u : State) := True", "  have held : Held s u := True.intro\n"
    fields = ["structure Held (s u : State) : Prop where"]
    proof = ["  have held : Held s u := by", "    constructor"]
    for r in regs:
        expr = data.steps[block.end].before.regs[r]
        require(expr and expr.source == "root" and expr.width == 64 and not expr.stride and
                eq.local(block.end, r) == f"g[{r}]", "changed residual register")
        fields.append(f"  r{r} : u.regs.gpr[{r}] = {origin(expr.root)} + BitVec.ofInt 64 ({expr.off})")
        proof.extend(["    · rw [snap.2.1]", f"      exact ({eq.local_eq(block.end, r)}).trans after{r}"])
    return "\n".join(fields), "\n".join(proof)+"\n"


def carry(data, block, word, row, regs):
    """Only pass roots that this segment actually consumes from its predecessor."""
    code = data.plan.rows
    steps = trace(code[block.start:block.end])
    local = steps[-1].after
    shared = {local.regs[a["reg"]].root for a in row["args"] if a["source"] == "root"}
    for step in steps:
        if step.access:
            require(step.access.write and step.access.ea and step.access.ea.source == "root",
                    "expected a fixed store in the interior block")
            shared.add(step.access.ea.root)
    shared.update(r+1 for r in regs)
    before = projections(code, data.steps, data.snapshots[0])
    terms = ""
    if block.idx == 1 and shared - {0}:
        terms += """  let g := s.regs.gpr
  let sp := s.regs.SP_EL0
  let fl : Option (BitVec 4) := none
  let V := el0ReadByte? (seeReset s)
"""
    for root in sorted(shared - {0}):
        r = root - 1
        require(19 <= r < 30, "argument needs a volatile register across the call")
        if block.idx > 1:
            terms += f"  have after{r} := (ret.callee {r} (by decide) (by decide)).trans priorHeld.r{r}\n"
            continue
        expr = data.steps[word].before.regs[r]
        require(expr.source == "root" and not expr.stride and expr.width == 64, "non-static root")
        terms += equation(f"before{r}", f"(snapshot{row['caller']} s).g[{r}]",
                          origin(expr.root), expr.off, before.arg(word, r))
        terms += f"""  have after{r} := (ret.callee {r} (by decide) (by decide)).trans
    (show prior.regs.gpr[{r}] = {origin(expr.root)} + BitVec.ofInt 64 ({expr.off}) from by rw [prev.snap.2.1]; exact before{r})
"""
    return terms, steps


def static_arguments(row):
    allowed = {("root", 64), ("constant", 32), ("constant", 64)}
    return all((a["source"], a["width"]) in allowed and not a["stride"] for a in row["args"])


def emit(c, data, row, child, *, regs, index, counted):
    plan = data.plan
    first, block = plan.blocks[index-1:index+1]
    name = _camel_name(plan.spec.symbol)
    w, end = first.end, block.end
    require(block.start == w + 1 and block.kind == "fall" and block.start < end and
            row["word"] == end and row["caller"] == c and row["count"] == 1 and
            not row["guard"] and all(not x["guard"] for x in row["windows"]),
            "expected a straight unconditional successor")
    require(static_arguments(row), "expected static arguments")
    prior = f"Visit{c}_{w}"
    ns = PROGRAM.kernel + ".CallSafety.Gen"
    here = f"{ns}.To{c}_{end}"
    listing = f"{PROGRAM.gen}.{name}.listing"
    args = f"Standalone.{name}.Args"
    steps = end - block.start
    values = field_terms(child.spec, child.depth)[2]
    unpack = ",".join(["_"] * (len(values) + (8 if counted else 6)) + ["ret"])
    old, steps_local = carry(data, block, w, row, regs)
    local = steps_local[-1].after
    eq = projections(plan.rows, data.steps[:block.start] + steps_local, data.snapshots[block.idx])

    def lifted(term, root):
        proof = "afterSP" if not root else f"after{root-1}"
        return f"by refine ({term}).trans ?_; dsimp only [g, sp]; rw [{proof}] <;> bv_omega"

    def address(i):
        return lifted(eq.address(i), steps_local[i-block.start].access.ea.root)

    body = data.block(block.idx, address=address, sp=lambda i: lifted(eq.sp(i), 0),
                      source="dst", env="env")
    patches = sum(step.access is not None for step in steps_local)
    fill = "  have filled : Standalone.Filled P t.V := by\n"
    fill += "    apply Standalone.Filled.patchAt\n" * patches
    fill += "    exact ret.mem.present\n"
    derived = ""
    for a in row["args"]:
        j = a["reg"]
        if a["source"] == "constant":
            bits = a["width"]
            suffix = ".extractLsb' 0 32" if bits == 32 else ""
            value = a["off"] % (1 << bits)
            term = eq.immediate(end, j, bits)
            derived += f"  have x{j} : t.g[{j}]{suffix} = {value}#{bits} := {term}\n"
            continue
        src = local.regs[j].root
        proof = "afterSP" if not src else f"after{src-1}"
        derived += f"""  have x{j} : t.g[{j}] = {origin(a['root'])} + BitVec.ofInt 64 ({a['off']}) := by
    refine ({eq.local_eq(end, j)}).trans ?_
    dsimp only [g, sp]
    rw [{proof}] <;> bv_omega
"""
    ready = data.ready(row, sp="afterSP", reg=lambda j, width: f"x{j}")
    held, preserve = hold(data, block, eq, regs)
    priorK, priorT, extra, bind, use, recover = str(w), f"(snapshot{c} s)", "", "prior,", "", ""
    if index > 1:
        priorK, priorT = "k₀", "t₀"
        extra = f"∃ k₀ t₀, To{c}_{w}.Reached c P a s k₀ t₀ prior ∧ "
        bind, use = "k₀,t₀,prior,history,", "k₀,t₀,history,"
        recover = "  have historyCopy := history\n  obtain ⟨_,_,_,_,priorHeld,_⟩ := historyCopy\n"
    length = "n" if counted else f"{prior}.cost ({prior}.childArgs a)"
    param, bind_n, use_n = (" n", "n,", " n") if counted else ("", "", "")
    cost = f"({priorK} + ({length} + 1))"
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {ns}.{prior}
public import {PROGRAM.gen}.{name}Record{block.idx}
public import CertiFFI.Card.Entry.RecordedLift

@[expose] public noncomputable section
namespace {here}
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Rules.Release.Export KitMem
open CertiFFI.Card.Interrupt IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open {PROGRAM.card} Shared.FunctionEntry
open {PROGRAM.gen}.{name}Blocks {PROGRAM.gen}.{name}Records
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

abbrev pc := locate {c} + BitVec.ofNat 64 (4 * {end})
abbrev ctx := {prior}.ctx

{held}

def Reached (c : CT0Route.Context) (P : BitVec 64 → Prop) (a : {args})
    (s : State) (k : Nat) (t : StateSnap) (u : State) : Prop :=
  ∃ p : Return.Prefix env k pc s t u,
    Recorded (EnvelopePlan.access c) env P k s u ∧
    Standalone.Mapped P u ∧ Assembly.Ready ctx row{c}_{end} 0 p ∧
    Held s u ∧ {prior}.Checked c P a s ∧
    ∃ prior{param} src dst, {extra}k = {cost} + {steps} ∧
    ∃ prev : Return.Prefix env {priorK} {prior}.pc s {priorT} prior,
      Recorded (EnvelopePlan.access c) env P {priorK} s prior ∧
      Assembly.Visit {prior}.ctx row{c}_{w} 0 prev (EnvelopePlan.access c) P
        ({length} + 1) ({prior}.admitted P ({prior}.childArgs a) prior)
        (Assembly.Outcome env ({length})
          ({prior}.result P ({prior}.childArgs a) prior{use_n})) src dst (Assembly.returnedSnap dst) ∧
      {prior}.result P ({prior}.childArgs a) prior{use_n} src dst ∧
      Return.Prefix env {cost} ({prior}.pc + 4#64) s (Assembly.returnedSnap dst) dst ∧
      Recorded (EnvelopePlan.access c) env P {cost} s dst ∧
      Recorded (EnvelopePlan.access c) env P {steps} dst u

theorem reach {{c : CT0Route.Context}} {{P : BitVec 64 → Prop}} {{a : {args}}} {{s : State}}
    (hc : c.base = Shared.base) (h : Standalone.{name}.Ready env P a s)
    (initial : Return.Prefix env 0 (locate {c} + BitVec.ofNat 64 (4 * 0)) s (Entries.initialSnap s) s) :
    ∃ k t u, Reached c P a s k t u := by
  have checked := {prior}.check hc h initial
  have copy := checked
  obtain ⟨{bind}prev,prevLog,{bind_n}src,dst,out,visit,result,view,resumed,complete⟩ := copy
{recover}  subst out
  have typed := result
  obtain ⟨{unpack}⟩ := typed
  let base := Shared.base {listing}
  have afterSP : dst.regs.SP_EL0 = s.regs.SP_EL0 + BitVec.ofInt 64 ({row['sp']}) :=
    ret.sp.trans visit.ready.args.2.2.1
{old}  let g := dst.regs.gpr
  let sp := dst.regs.SP_EL0
  let fl : Option (BitVec 4) := none
  let V := el0ReadByte? (seeReset dst)
  let plan := EnvelopePlan.access c
  have placement := placed{c} hc Shared.args
  have code := Standalone.{name}.Live.codeOfLookup (E := env) placement.code
  have good := Standalone.safe
  have det := Standalone.det
  have atPC : At env (pcAt base {block.start}) dst := by
    have step : {prior}.pc + 4#64 = pcAt base {block.start} := by
      unfold {prior}.pc
      rw [BitVec.add_assoc]
      rfl
    exact step ▸ resumed.cursor
  have init : atState s g sp fl V dst := resumed.snap
{body}  have log := complete.append record
  have p : Return.Prefix env ({cost} + {steps}) pc s t u := ⟨log.run,cur,snap⟩
{fill}  have mem := h.memory.atSnapshot snap filled
{derived}{ready}{preserve}  exact ⟨_,_,_,p,log,mem,ready,held,checked,prior,{bind_n}src,dst,{use}rfl,prev,prevLog,visit,
    result,resumed,complete,record⟩

end {here}
end
"""
