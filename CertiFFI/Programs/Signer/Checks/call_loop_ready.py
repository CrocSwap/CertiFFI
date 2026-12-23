# SPDX-License-Identifier: Apache-2.0
"""Project live loop headers through one call-free segment to an indexed BL."""
from generate import PROGRAM, require
from walk_gen.ct0 import _camel_name
from walk_gen.safety.equations import projections
from walk_gen.safety.loop_progress import stack_arg
from walk_gen.safety.loop_scalar import emit_value


def guarded_seed(c, data, loop, carried, name):
    plan = data.plan
    guard = loop.guard
    begin = guard+1
    end = loop.head
    b, = [b for b in plan.blocks if b.start == begin and b.end == end]
    reg = loop.counter.reg
    src = loop.guard_source
    out, = [j for j in carried if j != reg]
    require(carried[out].root == 1 and not any(data.fields[b.idx]), "expected one output")
    eq = projections(plan.rows, data.steps, data.snapshots[b.idx])
    require(eq.local(end, out) == f"g[{out}]" and eq.local(end,31) == "sp",
            "frame changed entering loop")
    word, = loop.calls
    ns = f"Guard{c}_{word}"
    body = data.block(b.idx, address=eq.address, sp=eq.sp, env="env", source="v",
                      at_pc="cursor", initial="moved.snap")
    copy = eq.copy32(end, reg, src)
    return f"""theorem prefix{c} {{c : CT0Route.Context}} {{P : BitVec 64 → Prop}}
    {{z : Standalone.{name}.Args}} {{s : State}}
    (hc : c.base = Shared.base) (h : Standalone.{name}.Ready env P z s)
    (initial : Return.Prefix env 0 (locate {c} + BitVec.ofNat 64 (4*0)) s (Entries.initialSnap s) s) :
    ∃ n, n = z.x{src}.toNat ∧
      ((n = 0 ∧ ∃ v t, Return.Prefix env {begin} (locate {c} + BitVec.ofNat 64 (4*{loop.exit})) s t v ∧
        Recorded (EnvelopePlan.access c) env P {begin} s v ∧ Standalone.Mapped P v ∧ Run env {begin} s v) ∨
       (0 < n ∧ ∃ v t, Return.Prefix env {end} (locate {c} + BitVec.ofNat 64 (4*{end})) s t v ∧
        Recorded (EnvelopePlan.access c) env P {end} s v ∧ Standalone.Mapped P v ∧
        LoopRegs{c} s n 0 t ∧ Run env {end} s v)) := by
  let base := Shared.base {PROGRAM.gen}.{name}.listing
  let plan := EnvelopePlan.access c
  have placement := placed{c} hc Shared.args
  have code := Standalone.{name}.Live.codeOfLookup (E := env) placement.code
  have good := Standalone.safe
  have det := Standalone.det
  obtain ⟨t₀,_,v,_,_,_,_,moved,total,run0,fill,frame,output,binding⟩ :=
    {ns}.branch placement good det h initial.cursor
  let n := ({ns}.candidate t₀).count
  refine ⟨n,binding,?_⟩
  by_cases hz : n = 0
  · have exitPC : {ns}.nextPC t₀ = locate {c} + BitVec.ofNat 64 (4*{loop.exit}) := by
      unfold {ns}.nextPC
      rw [show ({ns}.candidate t₀).count = 0 from hz] <;> rfl
    exact Or.inl ⟨hz,v,{{t₀ with fl := none}},exitPC ▸ moved,total,h.memory.atSnapshot moved.snap fill,run0⟩
  have next : {ns}.nextPC t₀ = pcAt base {begin} := by
    unfold {ns}.nextPC
    rw [if_neg (fun e => hz (beq_iff_eq.mp e))] <;> rfl
  have cursor : At env (pcAt base {begin}) v := next ▸ moved.cursor
  let g := t₀.g
  let sp := t₀.sp
  let fl : Option (BitVec 4) := none
  let V := t₀.V
{body}  have log := total.append record
  have count : (BitVec.setWidth 32 t.g[{reg}]).toNat = n - 0 := by
    rw [Nat.sub_zero, show BitVec.setWidth 32 t.g[{reg}] = BitVec.setWidth 32 g[{src}] from {copy}] <;> rfl
  have regs : LoopRegs{c} s n 0 t :=
    ⟨frame,{eq.local_eq(end, out)}.trans output,count⟩
  exact Or.inr ⟨Nat.pos_of_ne_zero hz,u,t,⟨log.run,cur,snap⟩,log,
    h.memory.atSnapshot snap (show Standalone.Filled P t.V from fill),regs,run0.append run⟩

"""


def fixed_seed(c, data, loop, carried, name):
    plan = data.plan
    end = loop.head
    eq = projections(plan.rows, data.steps, data.snapshots[0])
    proofs = [eq.sp(end)]
    for j, e in carried.items():
        if j == loop.counter.reg:
            proofs.append(eq.immediate(end, j, 64))
        elif e.root > 31:
            pair = next(i for i in reversed(range(end)) if plan.rows[i].tag == "adrp"
                        and plan.rows[i].fields[-1] == j)
            page = eq.page(end, j, f"page{c}_{pair}", data.roots[e.root]["base"])
            proofs.append(f"by rw [show BitVec.ofNat 64 ({next(a.step for a in loop.updates if a.reg == j)}*0) = 0#64 by rfl, BitVec.add_zero]; exact {page}")
        elif e.root == 2:
            proofs.append(f"{eq.reg(end,1,j)}.trans (by simpa using h.scalar1)")
        else:
            proofs.append(eq.reg(end,e.root-1,j))
    body = ",\n    ".join(proofs)
    return f"""theorem seed{c} {{P : BitVec 64 → Prop}} {{z : Standalone.{name}.Args}} {{s : State}}
    (h : Standalone.{name}.Ready env P z s) :
    LoopRegs{c} s z.x1 0 (snapshot{c} s) := by
  let base := Shared.base {PROGRAM.gen}.{name}.listing
  let g := s.regs.gpr
  let sp := s.regs.SP_EL0
  let fl : Option (BitVec 4) := none
  let V := el0ReadByte? (seeReset s)
  exact ⟨{body}⟩

"""


def emit(c, data, row):
    plan = data.plan
    word = row["word"]
    loop, = [l for l in data.loops if word in l.calls]
    b, = [b for b in plan.blocks if b.start == loop.head and b.end == word]
    dynamic = row["count"] is None
    require(row["caller"] == c and loop.count == row["count"] and row["guard"] == 0
            and not any(data.fields[b.idx]), "expected unguarded register segment")
    eq = projections(plan.rows, data.steps, data.snapshots[b.idx])
    name = _camel_name(plan.spec.symbol)
    ns = PROGRAM.kernel + ".CallSafety.Gen"
    dep = f"Guard{c}_{word}" if dynamic else f"Prefix{c}"
    record = "LiveRecord" if dynamic else "Record"
    count = "n" if dynamic else str(loop.count)
    row_term = f"(row{c}_{word} n)" if dynamic else f"row{c}_{word}"
    ctx = f"loopCtx{c}" if dynamic else f"(loopCtx{c} z.x1 i)"
    param = "(n i : Nat)" if dynamic else "(i : Nat)"
    args = "n i" if dynamic else "z.x1 i"
    arg_decl = "(n i : Nat)" if dynamic else "(idx : BitVec 64) (i : Nat)"
    pre = data.steps[loop.head-1].after.regs
    carried = {j: e for j, e in enumerate(pre) if 19 <= j < 29 and e is not None
               and (e.root != j+1 or e.source != "root")}
    counter = loop.counter
    fields = [f"  sp : t.sp = s.regs.SP_EL0 + BitVec.ofInt 64 ({row['sp']})"]
    preserve = [f"{eq.local_eq(word, 31)}.trans regs.sp"]
    inputs = {}
    for j, e in carried.items():
        require(eq.local(word, j) == f"g[{j}]", "loop carrier overwritten before BL")
        if j == counter.reg and dynamic:
            require(counter.width == 32 and counter.step == -1, "expected W countdown")
            fields.append(f"  r{j} : (BitVec.setWidth 32 t.g[{j}]).toNat = n - i")
            preserve.append(f"by rw [show t.g[{j}] = g[{j}] from {eq.local_eq(word,j)}]; exact regs.r{j}")
            continue
        if j == counter.reg:
            require((counter.width, counter.start, counter.step) == (64,1,1), "expected unit count-up")
            value = "BitVec.ofNat 64 (i+1)"
            inputs[j] = (value, f"regs.r{j}")
        elif e.root in data.roots and e.root > 31:
            a, = [a for a in row["args"] if a["root"] == e.root]
            require(e.off == a["off"] == 0 and a["stride"] > 0, "expected indexed base")
            value = f"{data.roots[e.root]['base']} + BitVec.ofNat 64 ({a['stride']} * i)"
        else:
            require(e.source == "root" and e.width == 64 and e.root in (1,2) and not e.off,
                    "unsupported preserved root")
            value = f"s.regs.gpr[{e.root-1}]"
            if e.root == 2:
                require(not dynamic, "unexpected index")
                value = "idx"
                inputs[j] = ("z.x1", f"regs.r{j}")
        fields.append(f"  r{j} : t.g[{j}] = {value}")
        preserve.append(f"{eq.local_eq(word,j)}.trans regs.r{j}")
    values = "0"
    ctx_decl = ""
    terms = ""
    for a in row["args"]:
        j = a["reg"]
        require(a["width"] == 64, "expected full-width argument")
        if a["source"] == "value":
            require(not dynamic and not ctx_decl and not a["stride"] and not a["off"],
                    "expected one computed bit")
            ctx_decl = " (idx : BitVec 64) (i : Nat)"
            values = "if BitVec.ofNat 64 (i+1) == idx then 1#64 else 0#64"
            proof, _ = emit_value(plan.rows, data.snapshots[b.idx], j, inputs=inputs)
            terms += proof + f"""
  have eqX{j} : t.g[{j}] = ({values.replace('idx','z.x1')}) + BitVec.ofInt 64 (0 + 0 * (i : Int)) := by
    rw [Int.zero_mul, Int.zero_add, show BitVec.ofInt 64 0 = 0#64 by rfl, BitVec.add_zero]
    have bound := h.domain1
    exact scalar.trans (Scalar.equalityBit (BitVec.ofNat 64 (i+1)) z.x1 (by rw [BitVec.toNat_ofNat]; omega) (by omega))
"""
        elif a["source"] == "root" and a["root"] == 0:
            require(not a["stride"], "expected stationary stack")
            terms += f"""  have eqX{j} : t.g[{j}] = s.regs.SP_EL0 + BitVec.ofInt 64 ({a['off']} + 0 * (i : Int)) := by
    rw [Int.zero_mul, Int.add_zero]
    exact {stack_arg(eq, word, j, 'regs.sp')}
"""
        else:
            src, = [r for r, e in carried.items() if e.root == a["root"]]
            require(a["source"] == "root" and a["root"] > 31 and eq.local(word,j) == f"g[{src}]",
                    "expected cursor copy")
            terms += f"""  have eqX{j} : t.g[{j}] = {data.roots[a['root']]['base']} + BitVec.ofInt 64 (0 + {a['stride']} * (i : Int)) := by
    rw [Int.zero_add]
    change t.g[{j}] = firstRow + BitVec.ofInt 64 (({a['stride']} * i : Nat) : Int)
    rw [BitVec.ofInt_natCast]
    exact {eq.local_eq(word,j)}.trans regs.r{src}
"""
    require(bool(ctx_decl) != dynamic, "unexpected scalar context")
    body = data.block(b.idx, address=eq.address, sp=eq.sp, env="env", source="v",
                      at_pc="head.cursor", initial="head.snap")
    terms += data.ready(row, sp=preserve[0], reg=lambda j, _: f"eqX{j}", context=ctx,
                        index="i", bound="hi", dynamic_count="n" if dynamic else None)
    fields = "\n".join(fields)
    preserved = ",\n    ".join(preserve)
    seed = (guarded_seed if dynamic else fixed_seed)(c, data, loop, carried, name)
    imports = (f"public import {PROGRAM.kernel}.CallSafety.Entries\n"
               f"public import {PROGRAM.gen}.{name}LiveRecord1\n") if dynamic else ""
    size = word - b.start
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
{imports}public import {ns}.{dep}
public import {ns}.Rows{c}
public import {PROGRAM.card}.StoppedPlacement
public import {ns}.Edge{c}
public import {PROGRAM.gen}.{name}{record}{b.idx}
public import CertiFFI.Card.Entry.CallSafety.LayoutMachine
public import CertiFFI.Card.Entry.RecordedLift
public import CertiFFI.Card.Entry.CallSafety.LoopProgress
public import CertiFFI.Card.Entry.CallSafety.LoopScalar
public import CertiFFI.Card.Entry.CallSafety.Prepare
public import CertiFFI.Card.Entry.CallSafety.TransferOps

@[expose] public noncomputable section
namespace {ns}
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Rules.Release.Export KitMem
open CertiFFI.Card.Interrupt IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open {PROGRAM.card} Shared.FunctionEntry
open {PROGRAM.gen}.{name}Blocks {PROGRAM.gen}.{name}Records
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

abbrev loopCtx{c}{ctx_decl} := context (fun _ => {values}) (fun _ => False)

structure LoopRegs{c} (s : State) {arg_decl} (t : StateSnap) : Prop where
{fields}

{seed}theorem ready{c}_{word} {{c : CT0Route.Context}} {{P : BitVec 64 → Prop}}
    {{z : Standalone.{name}.Args}} {{s v : State}} {{k : Nat}} {{t₀ : StateSnap}}
    (hc : c.base = Shared.base) (h : Standalone.{name}.Ready env P z s)
    {param} (hi : i < {count})
    (head : Return.Prefix env k (locate {c} + BitVec.ofNat 64 (4 * {b.start})) s t₀ v)
    (log0 : Recorded (EnvelopePlan.access c) env P k s v)
    (mem0 : Standalone.Mapped P v) (regs : LoopRegs{c} s {args} t₀) :
    ∃ t u, ∃ p : Return.Prefix env (k+{size}) (locate {c} + BitVec.ofNat 64 (4 * {word})) s t u,
      Recorded (EnvelopePlan.access c) env P (k+{size}) s u ∧ Standalone.Mapped P u ∧
      Assembly.Ready {ctx} {row_term} i p ∧ LoopRegs{c} s {args} t ∧ t.V = t₀.V ∧
      Recorded (EnvelopePlan.access c) env P {size} v u ∧ Run env {size} v u := by
  let base := Shared.base {PROGRAM.gen}.{name}.listing
  let g := t₀.g
  let sp := t₀.sp
  let fl := t₀.fl
  let V := t₀.V
  let plan := EnvelopePlan.access c
  have placement := placed{c} hc Shared.args
  have code := Standalone.{name}.Live.codeOfLookup (E := env) placement.code
  have good := Standalone.safe
  have det := Standalone.det
{body}  have log := log0.append record
  have p : Return.Prefix env (k+{size}) (locate {c} + BitVec.ofNat 64 (4 * {word})) s t u :=
    ⟨log.run,cur,snap⟩
  have fill : Standalone.Filled P t₀.V := by
    intro q hq
    rw [← head.snap.2.2.2.2 q (mem0.low q hq)]
    exact mem0.present q hq
  have mem := h.memory.atSnapshot snap (show Standalone.Filled P t.V from fill)
{terms}  exact ⟨t,u,p,log,mem,ready,⟨{preserved}⟩,rfl,record,run⟩

end {ns}
end
"""
