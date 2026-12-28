# SPDX-License-Identifier: Apache-2.0
"""Loop exits and recorded countdown joins from decoded instructions."""
from .program import program
from dataclasses import dataclass
from .loop_slots import frame_code, path, pieces
from .loop_context import ResolvedLoop, resolve_loop
from .function_spec import Loop
from .function_entry import lean_header, require, _camel_name


@dataclass(frozen=True)
class LoopEdges:
    head: int
    latch: int
    exhausted: int
    guard: int | None
    success: int | None
    success_target: int | None


def bind_loop(rows, loop):
    """Only intraprocedural edges count. A backward BL is not a latch."""
    h = loop.head
    require(0 <= h < len(rows), "loop outside listing")
    backs = [i for i, r in enumerate(rows) if r.flow == "branch" and
             i >= h and r.targets[0] == h]
    require(len(backs) == 1, "need a unique conditional latch")
    end, = backs
    require(rows[end].targets[1] == end + 1 < len(rows), "invalid exhaustion")
    exits, guards = [], []
    for i, row in enumerate(rows):
        targets = row.targets[1:] if row.flow == "call" else row.targets
        if i < h and row.flow == "branch" and end < row.targets[0] < len(rows):
            guards.append(i)
        if h <= i < end:
            require(row.flow in ("next", "call", "branch"), "unsupported loop edge")
            for j in targets:
                require(i < j < len(rows), "nested or invalid edge")
                if j > end:
                    require(row.flow == "branch" and j == row.targets[0], "indirect exit")
                    exits.append((i, j))
        elif not h <= i <= end:
            require(not any(h < j <= end for j in targets), "entry inside loop")
    # The nearest forward bypass may skip other setup and teardown blocks.
    # A bypass of the entire retry region is not a zero-count test.
    guards = [] if exits else guards[-1:]
    require(len(exits) <= 1, "ambiguous exits")
    require(bool(exits) == bool(loop.exit_relation), "early exit needs an exit relation")
    return LoopEdges(h, end, end+1, guards[0] if guards else None,
                     *(exits[0] if exits else (None, None)))


@dataclass(frozen=True)
class Region:
    loop: Loop
    context: ResolvedLoop
    edges: LoopEdges
    parts: tuple[tuple[int, int, bool], ...]


@dataclass(frozen=True)
class Site:
    pc: int
    child: str
    resume: int
    head: int | None


@dataclass(frozen=True)
class Bindings:
    regions: tuple[Region, ...]
    sites: tuple[Site, ...]

    def select(self, calls, other):
        """Select a group only after accounting for every static site once."""
        require(sorted([*calls, *other]) == [s.pc for s in self.sites],
                "incomplete or overlapping call bindings")
        return tuple(s for s in self.sites if s.pc in calls)


def bind_regions(plan, rows):
    """Resolve the actual body cuts once for loop joins and reached children."""
    regions, owners = [], {}
    heads = set()
    for loop in plan.spec.loops:
        require(loop.head not in heads, "duplicate loop head")
        heads.add(loop.head)
        e = bind_loop(rows, loop)
        stop = e.latch if e.success is None else e.success
        parts = tuple(pieces(rows, e.head, stop))
        for start, _, call in parts:
            if call:
                require(start not in owners, "overlapping child sites")
                owners[start] = e.head
        require(not any(row.flow == "call" for row in rows[stop:e.latch]),
                "call after loop exit test")
        regions.append(Region(loop, resolve_loop(plan, loop), e, parts))
    require([i for i, _ in plan.calls] == [i for i, r in enumerate(rows) if r.flow == "call"],
            "call schedule mismatch")
    sites = []
    for pc, child in plan.calls:
        row = rows[pc]
        require(row.tag == "bl" and row.targets[1:] == (pc+1,) and pc+1 < len(rows),
                "invalid BL continuation")
        sites.append(Site(pc, child, row.targets[1], owners.get(pc)))
    return Bindings(tuple(regions), tuple(sites))


@dataclass(frozen=True)
class _Timing:
    """Keep pilot text stable while retaining fixed lengths on live calls."""
    child: int | None
    arity: int
    stop: int

    @property
    def live(self):
        return self.child is not None

    @property
    def args(self):
        return " (safe : env.Safe) (det : CodeDet env.code) (linked : LinkedCode env)" if self.live else ""

    @property
    def use(self):
        return " safe det linked" if self.live else ""

    @property
    def code(self):
        return "(Live.code linked)" if self.live else "code"

    @property
    def placed(self):
        return "Live.lookup linked" if self.live else "placed"

    @property
    def skip(self):
        return "" if self.live else "_,"

    @property
    def duration(self):
        return self.arity + 1 + (self.child or 0) + 2

    def contract(self, steps):
        if self.live:
            return f"RecordedContractN plan env P {steps}"
        return "RecordedContract plan env P"

    def limit(self, name):
        return str(self.stop) if self.live else f"{name}.count"


def _branch(name, rows, i, taken, timing):
    r = rows[i]
    target = r.targets[0 if taken else 1]
    cb = r.tag == "cbz"
    require(cb or r.tag == "condBranch", "unsupported branch guard")
    kind = "Cbz" if cb else "Bcond"
    fields = "⟨" + ",".join(map(str, r.fields)) + "⟩"
    flags = "none" if cb else "(some fl)"
    test = (f"cbzIsZero ({fields} : Branch.CBZ.Fields).sf ({fields} : Branch.CBZ.Fields).Rt g"
            if cb else f"condHolds ({fields} : Branch.BCond.Fields).cond fl")
    tag = f"edge{i}_{target}"
    return f"""
private theorem {tag} {{u a : State}} {{g : Vector VA 31}} {{sp : VA}}
    {{V : CertiFFI.Card.Walk.Bytes}} {'' if cb else '{fl : BitVec 4}'}
    {timing.args.lstrip() + " " if timing.live else ""}(rows : Rows plan) (cur : At env (loc {i}) u)
    (snap : atState a g sp {flags} V u) (test : {test} = {str(taken).lower()}) :
    ∃ t, Run env 1 u t ∧ At env (loc {target}) t ∧ atState a g sp {flags} V t ∧
      Recorded plan env P 1 u t := by
  obtain ⟨t,_,run,pos,out⟩ := step{kind}Timed safe det (g := g) (fl := {"none" if cb else "fl"})
    {fields} ({timing.placed} {i} (by decide)) ({timing.placed} {target} (by decide))
    (continues_of_ok (by decide +kernel)) (by decide +kernel)
    (by by_address) (by by_address) (by by_address)
    (by simp only [test, ↓reduceIte{"" if taken else ", Bool.false_eq_true"}]; by_address) u cur snap
  exact ⟨t,run,pos,out,Recorded.noData (op := {name}.operands {i}) run det cur
    ({timing.placed} {i} (by decide)) (rows {i} (by decide)) (by decide +kernel) (by decide +kernel) rfl⟩
"""


def _segment(block, state, cur, timing, start):
    seg = f"seg{block}Body env safe det {state}" if timing.live else f"seg{block} env safe det"
    placed = f"(fun j hj => rows ({start}+j) (by omega))" if timing.live else "rows"
    return f"""{seg} {state} origin {state}.regs.gpr {state}.regs.SP_EL0
    none (el0ReadByte? (seeReset {state})) {timing.code} {{}} {cur}
    ⟨.refl _,rfl,rfl,True.intro,fun _ _ => rfl⟩ plan (fun _ => 8) {placed}
    (fun _ _ => by decide) P"""


def _replay(plan, rows, count_term, *, child_steps=None):
    """Lower a guarded scalar countdown around one in-place child call."""
    spec = plan.spec
    loop, = spec.loops
    e = bind_loop(rows, loop)
    guard, head, latch, done = e.guard, e.head, e.latch, e.exhausted
    (call, _), = plan.calls
    scalar, = spec.scalars
    arity = call - head
    stop, = plan.returns
    timing = _Timing(child_steps, arity, stop)
    require(child_steps is None or type(child_steps) is int and child_steps > 0, "need positive child cost")
    require(guard is not None and e.success is None and head == guard + 2
            and arity in ((2,3) if timing.live else (2,)) and latch == call + 2, "need guarded call countdown")
    require(loop.count == scalar.name and scalar.bits == 32 and rows[guard].tag == "cbz"
            and rows[guard].fields[::2] == (0, scalar.reg), "guard does not test count")
    destinations = {r.fields[3] for r in rows[done:] if r.tag == "stp" and r.fields[3] != 31}
    require(len(destinations) == 1, "need a preserved output pointer")
    dst, = destinations
    reg = rows[head-1].fields[-1]
    require(rows[head-1].tag == "orr" and rows[head-1].fields == (0,0,scalar.reg,0,31,reg)
            and 19 <= reg < 30 and 19 <= dst < 30 and dst != reg, "need distinct preserved registers")
    require(rows[latch-1].tag == "subsImm" and rows[latch-1].fields == (0,reg,reg,1,0)
            and rows[latch].tag == "condBranch" and rows[latch].fields[1] == 1,
            "need decrement followed by NE")
    require(all(rows[head+i].tag == "addImm" and rows[head+i].fields == (1,i,31,0,0)
                for i in range(arity)), "need in-place stack arguments")
    name = _camel_name(spec.symbol)
    ns = f"{program().card}.Standalone.{name}"
    own = plan.depth - spec.frame
    save, = [r.fields[1]*8 for r in rows[:guard] if r.tag == "stp" and r.fields[2:] == (30,31,29)]
    require(save >= 32 and save+16 <= spec.frame, "child destination overlaps save")
    slot = own + save
    src = scalar.reg
    if timing.live:
        require(rows[guard].targets == (done,guard+1), "guard must skip directly to tail")
        require(len(plan.blocks) == 5 and plan.blocks[-1].start == done and stop == len(rows)-1,
                "expected one final block up to RET")
    setup = ",".join(f"b2_g_{i}" for i in range(call, head, -1))
    eqs = [f"u.regs.gpr[{i}] = u.regs.SP_EL0" for i in range(arity)]
    args_pre = " → ".join(eqs)
    args_post = " ∧ ".join(eqs)
    projections = "args.1 args.2" if arity == 2 else "args.1 args.2.1 args.2.2"
    cost = str(1+child_steps) if timing.live else "n"
    quant = "" if timing.live else "n "
    cycle = f"(if {count_term} = 0 then 1 else 2 + {count_term} * {timing.duration})"
    total = f"({guard} + {cycle})" if timing.live else "n"
    limit = timing.limit(name)
    prefix_rows = "(fun i hi => rows i (by omega))" if timing.live else "rows"
    if timing.live:
        guard_rule = f"""RecordedContractN.guarded (mid := loc {head}) (skipCost := 1) (entryCost := 2)
    (Inv P z s₀) {count_term} {timing.duration} ?_ ?_ ?_ ?_"""
        bypass = "intro zero s pos f"
        init = "intro nz s pos f"
    else:
        guard_rule = f"""RecordedContract.guarded (fun _ => {count_term} = 0)
    (Inv P z s₀) ({count_term}-1) (target := loc {head}) ?_ ?_ ?_ ?_"""
        bypass = "rintro s pos ⟨f,zero⟩"
        init = "rintro s pos ⟨f,nz⟩"
    hdr = lean_header().replace(f"public import {program().card}.WindowFacts", "\n".join(
        "public import " + n for n in [
            ns+"Prefix", ns+("Live" if timing.live else "Placement"), ns+"Tail", program().card+".RecordedReturn",
            *(["CertiFFI.Card.Entry.RecordedCount"] if timing.live else []),
            "CertiFFI.Card.Entry.RecordedJoin", "CertiFFI.Card.Walk.Compare",
            *(f"{program().gen}.{name}Record{b}" for b in (1,2,3))]))
    text = hdr + f"""
namespace {ns}
open {name}Blocks {name}Records EC IsaWitness.Std.Translate
open CertiFFI.Card.Entry CertiFFI.Card.Rules.Release.Export KitMem SvebM1b
open IsaWitness.Forms.Impl.Forms FunctionEntry
{"open Live (loc)" if timing.live else "open FunctionEntry (env)"}
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

private abbrev origin := Shared.base {name}.listing
private abbrev Rows (plan : AccessPlan) :=
  ∀ i < {limit}, plan (loc i) = some ({name}.operands i,8)

variable {"{env : Env} " if timing.live else ""}{{P : VA → Prop}} {{z : Args}} {{s₀ : State}} {{plan : AccessPlan}}

private theorem carry {{u t : State}} {{g : Vector VA 31}} {{fl : Option (BitVec 4)}}
    (h : Ready env P z s₀) (pre : Tail P z s₀ u)
    (snap : atState u g u.regs.SP_EL0 fl (el0ReadByte? (seeReset u)) t)
    (dst : g[{dst}] = u.regs.gpr[{dst}]) : Tail P z s₀ t := by
  have sv : SpanAt P (z.stack + {slot}#64) 16 8 :=
    h.frame.subspan {slot} (by decide) rfl (by decide) (by decide)
  refine ⟨pre.mem.atSnapshot (snap := ⟨g,_,fl,_⟩) snap pre.mem.present,
    snap.2.2.1.trans pre.sp,pre.saved.transport ?_,?_⟩
  · exact fun j hj => snap.2.2.2.2 _ (pre.mem.low _ (sv.covers j hj))
  · rw [snap.2.1,dst,pre.dst]
"""
    for i in (guard, latch):
        for taken in (True, False):
            text += _branch(name, rows, i, taken, timing)
    text += f"""
private def Inv (P : VA → Prop) (z : Args) (s₀ : State) (k : Nat) (t : State) :=
  Tail P z s₀ t ∧ Walks (seeReset s₀) (seeReset t) ∧
  k < {count_term} ∧ t.regs.gpr[{reg}] = BitVec.ofNat 64 (k+1)

private def CallStep {"(env : Env) " if timing.live else ""}(P : VA → Prop) (z : Args) (s₀ : State) (plan : AccessPlan) :=
  ∀ u, At env (loc {call}) u → Tail P z s₀ u → Walks (seeReset s₀) (seeReset u) →
    {args_pre} →
    ∃ {quant}t, Run env {cost} u t ∧ At env (loc {call+1}) t ∧
      Returns env P (z.stack + {own}#64) z.stack {own} u t ∧ Recorded plan env P {cost} u t

private theorem body{timing.args} (h : Ready env P z s₀) (rows : Rows plan)
    (child : CallStep {"env " if timing.live else ""}P z s₀ plan) (k : Nat) :
    {timing.contract(arity + 1 + (child_steps or 0))} (loc {head}) (loc {call+1}) (Inv P z s₀ k) (Inv P z s₀ k) := by
  rintro s atH ⟨tail,walk,bound,count⟩
  obtain ⟨u,run,atCall,snap,rec1⟩ := {_segment(2,"s","atH",timing,head)}
  change atSnap s (block2_out origin s.regs.gpr s.regs.SP_EL0 none
    (el0ReadByte? (seeReset s))) u at snap
  have tu := carry (g := b2_g_{call} origin s.regs.gpr s.regs.SP_EL0 none
    (el0ReadByte? (seeReset s))) (fl := none) h tail snap (by simp [{setup},Vector.setIfInBounds])
  have wu := walk.trans run.walk
  have args : {args_post} := by
    rw [snap.2.1,snap.2.2.1]
    simp [block2_out,{setup},Vector.setIfInBounds,
      IsaWitness.Release.Export.KitL1.addSubImmU_val64,IsaWitness.Release.Export.KitL1.op64U,snapRegs,AddSubImm.immOf] <;> decide
  obtain ⟨{"n," if not timing.live else ""}t,r,pos,res,rec2⟩ := child u atCall tu wu {projections}
  have sv : SpanAt P (z.stack + {slot}#64) 16 8 :=
    h.frame.subspan {slot} (by decide) rfl (by decide) (by decide)
  have saved : SavedPair (el0ReadByte? (seeReset t)) (z.stack + {slot}#64) s₀.regs.gpr[29] z.lr := by
    apply tu.saved.transport
    intro j hj
    rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset,IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset]
    apply res.frame _ (tu.mem.low _ (sv.covers j hj))
    · have st : SpanAt P (z.stack + {own}#64) 32 8 :=
        h.frame.subspan {own} (by decide) rfl (by decide) (by decide)
      have sep : Apart (z.stack + {own}#64) 32 (z.stack + {slot}#64) 16 := by
        left
        have := h.frame.low
        simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
        omega
      exact sep.excludes st sv j hj
    · have st : SpanAt P z.stack {own} 16 := by
        simpa using (h.frame.subspan (m := {own}) (d := 16) (q := z.stack + 0#64) 0 (by decide) rfl (by decide) (by decide))
      exact (Apart.slot (m := 16) (b := {own}) h.frame {slot} (by decide) (by decide)).excludes st sv j hj
  refine ⟨{timing.skip}t,run.append r,pos,⟨⟨res.mem,res.sp.trans tu.sp,saved,
    (res.callee {dst} (by decide) (by decide)).trans tu.dst⟩,wu.trans r.walk,bound,?_⟩,rec1.append rec2⟩
  rw [res.callee {reg} (by decide) (by decide),snap.2.1]
  simpa [block2_out,{setup},Vector.setIfInBounds] using count
"""
    text += f"""
private theorem latchStep{timing.args} (h : Ready env P z s₀) (rows : Rows plan) (k : Nat) :
    {timing.contract(2)} (loc {call+1}) (loc (if k = 0 then {done} else {head}))
      (Inv P z s₀ k) (if k = 0 then Tail P z s₀ else Inv P z s₀ (k-1)) := by
  rintro s cur ⟨tail,walk,bound,count⟩
  obtain ⟨u,r,atB,snap,log⟩ := {_segment(3,"s","cur",timing,call+1)}
  let V := el0ReadByte? (seeReset s)
  let g := b3_g_{latch} origin s.regs.gpr s.regs.SP_EL0 none V
  let fl := b3_fl_{latch} origin s.regs.gpr s.regs.SP_EL0 none V
  change atState s g s.regs.SP_EL0 (some fl) V u at snap
  have dst : g[{dst}] = s.regs.gpr[{dst}] := by simp [g,b3_g_{latch},Vector.setIfInBounds]
  have lo := z.x{src}.isLt
  obtain ⟨dec,bit⟩ := IsaWitness.Release.Export.Walk.Counter.countdown ⟨0,{reg},{reg},1,0⟩
    (snapRegs (pcAt origin {latch-1}) s.regs.gpr s.regs.SP_EL0 0#4) k (by decide) (by decide) (by
      change (s.regs.gpr[{reg}].setWidth 32).toNat = _
      rw [count,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
      omega)
  have flag : condHolds 1#4 fl = (k != 0) := by
    apply IsaWitness.Release.Export.Walk.Counter.branch_ne
    exact bit
  have val : g[{reg}] = BitVec.ofNat 64 k := by
    simp only [g,b3_g_{latch},Vector.setIfInBounds]
    simpa [Vector.setIfInBounds] using dec
  by_cases zero : k = 0
  · obtain ⟨t,r',pos,out,log'⟩ := edge{latch}_{done} (P := P){timing.use} rows atB snap (by simpa [zero] using flag)
    rw [ite_eq_left zero,ite_eq_left zero]
    exact ⟨{timing.skip}t,r.append r',pos,carry h tail out dst,log.append log'⟩
  · obtain ⟨t,r',pos,out,log'⟩ := edge{latch}_{head} (P := P){timing.use} rows atB snap (by exact flag.trans (bne_iff_ne.mpr zero))
    rw [ite_eq_right zero,ite_eq_right zero]
    refine ⟨{timing.skip}t,r.append r',pos,⟨carry h tail out dst,walk.trans (r.append r').walk,
      by omega,?_⟩,log.append log'⟩
    rw [out.2.1,val,show k-1+1 = k by omega]
"""
    text += f"""
private def Front (P : VA → Prop) (z : Args) (s₀ t : State) :=
  Tail P z s₀ t ∧ Walks (seeReset s₀) (seeReset t) ∧
  t.regs.gpr[{src}].extractLsb' 0 32 = z.x{src}

private theorem skipTest {{s : State}} (front : Front P z s₀ s) :
    cbzIsZero 0#1 {src}#5 s.regs.gpr = ({count_term} == 0) := by
  rw [← front.2.2]
  simp [cbzIsZero,Branch.Compare.operand,Branch.Compare.gprValue,
    IsaWitness.Release.Export.KitL1.onGpr,ArmFull.Functions.IsZero,BitVec.extractLsb']
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,beq_iff_eq,← BitVec.toNat_inj]
  change (s.regs.gpr[{src}].setWidth 32).toNat = 0 ↔ _
  simp

private theorem join{timing.args} (h : Ready env P z s₀) (rows : Rows plan)
    (child : CallStep {"env " if timing.live else ""}P z s₀ plan) :
    {timing.contract(cycle)} (loc {guard}) (loc {done}) (Front P z s₀) (Tail P z s₀) := by
  refine {guard_rule}
  · {bypass}
    obtain ⟨t,r,p,out,log⟩ := edge{guard}_{done} (P := P){timing.use} (a := s) (g := s.regs.gpr)
      (sp := s.regs.SP_EL0) (V := el0ReadByte? (seeReset s)) rows pos
      ⟨.refl _,rfl,rfl,trivial,fun _ _ => rfl⟩ (by exact (skipTest f).trans (beq_iff_eq.mpr zero))
    exact ⟨{timing.skip}t,r,p,carry h f.1 out rfl,log⟩
  · {init}
    obtain ⟨u,r,p,out,log⟩ := edge{guard}_{guard+1} (P := P){timing.use} (a := s) (g := s.regs.gpr)
      (sp := s.regs.SP_EL0) (V := el0ReadByte? (seeReset s)) rows pos
      ⟨.refl _,rfl,rfl,trivial,fun _ _ => rfl⟩ (by exact (skipTest f).trans (beq_eq_false_iff_ne.mpr nz))
    have tu := carry h f.1 out rfl
    obtain ⟨t,r',atH,snap,log'⟩ := {_segment(1,"u","p",timing,guard+1).replace(chr(10),chr(10)+"  ")}
    let g := b1_g_{head} origin u.regs.gpr u.regs.SP_EL0 none (el0ReadByte? (seeReset u))
    change atState u g u.regs.SP_EL0 none (el0ReadByte? (seeReset u)) t at snap
    have dst : g[{dst}] = u.regs.gpr[{dst}] := by
      simp [g,b1_g_{head},LogicalShift.Orr.operands,Vector.setIfInBounds]
    refine ⟨{timing.skip}t,r.append r',atH,⟨carry h tu snap dst,f.2.1.trans (r.append r').walk,
      by omega,?_⟩,log.append log'⟩
    rw [snap.2.1,show {count_term}-1+1 = {count_term} by omega]
    simp [g,b1_g_{head},LogicalShift.Orr.operands,Vector.setIfInBounds]
    rw [out.2.1,← f.2.2]
    change ((0#32 ||| (s.regs.gpr[{src}].setWidth 32 <<< (0 : Nat))).setWidth 64) = _
    rw [BitVec.shiftLeft_zero,BitVec.zero_or]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb']
  · intro k _
    exact (body{timing.use} h rows child (k+1)).seq {"(m := 2) " if timing.live else ""}(by simpa using latchStep{timing.use} h rows (k+1))
  · {"intro _; " if timing.live else ""}exact (body{timing.use} h rows child 0).seq {"(m := 2) " if timing.live else ""}(by simpa using latchStep{timing.use} h rows 0)
"""
    loads = [i for i,r in enumerate(rows[:guard]) if r.tag == "ldp"]
    params = " ".join(f"lo{i} hi{i}" for i in loads)
    regs = [f"b0_g_{i+1}" for i,r in enumerate(rows[:guard])
            if r.tag in ("ldp", "orr", "addImm") and (r.tag == "ldp" or r.fields[1] != 31)]
    require(rows[0].tag == "subImm" and rows[0].fields[:3] == (1,31,31)
            and rows[0].fields[3:] == (spec.frame,0), "unexpected allocation")
    require(all(r.tag in ("subImm","stp","ldp","orr","addImm") for r in rows[:guard]),
            "unsupported prefix operation")
    count = spec.frame
    text += f"""
theorem loop{timing.args} (h : Ready env P z s₀)
    (rows : ∀ i < {limit}, plan (loc i) = some ({name}.operands i,8))
    (child : ∀ u, At env (loc {call}) u → Tail P z s₀ u → Walks (seeReset s₀) (seeReset u) →
      {args_pre} →
      ∃ {quant}t, Run env {cost} u t ∧ At env (loc {call+1}) t ∧
        Returns env P (z.stack + {own}#64) z.stack {own} u t ∧ Recorded plan env P {cost} u t)
    (at0 : At env (loc 0) s₀) :
    ∃ {quant}t, Run env {total} s₀ t ∧ At env (loc {done}) t ∧
      Recorded plan env P {total} s₀ t ∧ Tail P z s₀ t := by
  obtain ⟨{params.replace(" ",",")},u,r,cur,snap,log,fill,save⟩ :=
    prefix0 h origin safe det {timing.code} at0 {prefix_rows}
  have sv : SpanAt P (z.stack + {slot}#64) 16 8 :=
    h.frame.subspan {slot} (by decide) rfl (by decide) (by decide)
  have mem := h.memory.atSnapshot snap fill
  have t : Tail P z s₀ u := by
    refine ⟨mem,?_,save.transport ?_,?_⟩
    · rw [snap.2.2.1]
      simp only [block0_out,b0_sp_1,subImm_sp_val,h.sp]
      change z.stack + {plan.depth}#64 - {count}#64 = _
      bv_omega
    · exact fun j hj => snap.2.2.2.2 _ (mem.low _ (sv.covers j hj))
    · rw [snap.2.1]
      simp only [block0_out,{','.join(regs)}]
      repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      rw [getElem_setIfInBounds_eq' _ (by decide) (by decide),mov_orr_val _ _ _ (by decide)]
      repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact h.reg0
  have front : Front P z s₀ u := by
    refine ⟨t,r.walk,?_⟩
    rw [snap.2.1]
    simpa [block0_out,{','.join(regs)},Vector.setIfInBounds,LogicalShift.Orr.operands] using h.scalar{src}
  obtain ⟨{"" if timing.live else "n,"}v,run,pos,tail,rec1⟩ := join{timing.use} h rows child u cur front
  exact ⟨{timing.skip}v,r.append run,pos,log.append rec1,tail⟩

end {ns}
end
"""
    return "\n".join(line.rstrip() for line in text.splitlines()) + "\n"



def _counted(plan, rows, child_steps):
    """From one exact child return, build the guarded caller up to its RET."""
    name = _camel_name(plan.spec.symbol)
    (pc, child), = plan.calls
    c = _camel_name(child)
    end, = plan.returns
    edge = bind_loop(rows, plan.spec.loops[0])
    arity = pc - edge.head
    depth = plan.depth - plan.spec.frame
    require(depth % 16 == 0 and depth > 0, "expected aligned child scratch")
    count = f"z.x{plan.spec.scalars[0].reg}.toNat"
    args = " ".join(f"x{i}" for i in range(arity))
    called = " ".join(f"(x{i}.trans front.sp)" for i in range(arity))
    ns = f"{program().card}.Standalone.{name}"
    header = lean_header().replace(f"public import {program().card}.WindowFacts", "\n".join(
        "public import " + m for m in [ns+"Loop", ns+"Frame", ns+"Calls",
                                          "CertiFFI.Card.Entry.Consume"]))
    return header + f"""
namespace {ns}
open CertiFFI.Card.Entry IsaWitness.Std.Translate OSWitness.Linux
open CertiFFI.Card.Rules.Release.Export KitMem SvebM1b
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
variable {{E : Env}} {{P : VA → Prop}} {{z : Args}} {{s₀ : State}} {{plan : AccessPlan}}

abbrev Placed (plan : AccessPlan) := ∀ i < {name}.count,
  plan (Live.loc i) = some ({name}.operands i,8)

def bodyCost (z : Args) := ({edge.guard} +
  (if {count} = 0 then 1 else 2 + {count} * {arity+child_steps+3})) + {end-edge.exhausted}

theorem counted (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (h : Ready E P z s₀) (rows : ∀ i < {end}, plan (Live.loc i) = some ({name}.operands i,8))
    (child : ∀ u v, Standalone.{c}.Ready E P (child_{pc} z pc_{pc}) v →
      BlPost u v {rows[pc].fields[0]}#26 → At E (Standalone.{c}.Live.loc 0) v →
      ∃ t, Run E {child_steps} v t ∧ At E (pc_{pc} + 4#64) t ∧
        Returns E P (z.stack + {depth}#64) z.stack {depth} u t ∧
        Recorded plan E P {child_steps} v t)
    (start : At E (Live.loc 0) s₀) :
    ∃ t, Run E (bodyCost z) s₀ t ∧ At E (Live.loc {end}) t ∧
      (Mapped P t ∧ t.regs.gpr[30] = z.lr) ∧ Recorded plan E P (bodyCost z) s₀ t := by
  have first := loop good det code h rows (by
    intro u cur front walk {args}
    obtain ⟨v,jump,atV,bp,link⟩ := Recorded.stepBl (P := P) good det
      (code.bl bl_{pc}) cur (rows {pc} (by decide)) (by decide)
    let snap : StateSnap := ⟨u.regs.gpr,u.regs.SP_EL0,none,el0ReadByte? (seeReset u)⟩
    have here : atSnap s₀ snap u := ⟨walk,rfl,rfl,trivial,fun _ _ => rfl⟩
    have ready := bind_{pc} (pc := pc_{pc}) (snap := snap) h front.mem.present front.sp
      {called} u v cur here bp jump
    obtain ⟨t,r,out,ret,log⟩ := child u v ready bp atV
    have resume : pc_{pc} + 4#64 = Live.loc {pc+1} := by
      unfold pc_{pc} Live.loc Live.origin
      rw [BitVec.add_assoc]
      rfl
    rw [resume] at out
    exact ⟨t,jump.append r,out,ret,link.append log⟩) start
  obtain ⟨u,r,cur,log,front⟩ := first
  obtain ⟨t,last,out,post,finalLog⟩ :=
    tail good det code h rows u cur ⟨front,r.walk⟩
  exact ⟨t,r.append last,out,post,log.append finalLog⟩

end {ns}
end
"""


def emit_counted_caller(plan, rows, fields, child_steps):
    """The live form uses exact segment bounds and never requires a row for RET."""
    from .function_sequence import emit_prologue
    from .function_tail import emit_tail
    from .function_frame import emit_frame
    require(len(plan.calls) == len(plan.spec.loops) == len(plan.spec.scalars) == 1,
            "expected one counted call")
    (pc, _), = plan.calls
    require(rows[pc].tag == "bl" and len(rows[pc].fields) == 1, "expected direct call")
    count = f"z.x{plan.spec.scalars[0].reg}.toNat"
    loop = _replay(plan, rows, count, child_steps=child_steps)
    return {
        "Prefix": emit_prologue(plan, rows, fields),
        "Tail": emit_tail(plan, rows, live=True),
        "Loop": loop,
        "Frame": emit_frame(plan, rows, fields, live=True),
        "Counted": _counted(plan, rows, child_steps),
    }


def guard_term(row, state="s"):
    """The decoded taken test on the actual pre-branch state."""
    require(row.flow == "branch", "expected a conditional transfer")
    if row.tag == "condBranch":
        return (f"IsaWitness.Forms.Impl.Forms.Conditional.holds {row.fields[1]}#4 "
                f"{state}.regs.PSTATE = true")
    require(row.tag in ("cbz", "cbnz"), "unsupported conditional transfer")
    sf, _, reg = row.fields
    return f"cbzIsZero {sf}#1 {reg}#5 {state}.regs.gpr = {str(row.tag == 'cbz').lower()}"


def _bindings(loop):
    return f"(({loop.count}) : Nat)", f"(({loop.invariant}) : Nat → State → Prop)"


def _ranked(pred, frame):
    return f"(fun (k : Nat) (s : State) => {pred} k s ∧ Saves P {frame} s)"


def _body_path(region, inv, post, size):
    loop = region.loop
    has_start = any(n == "s₀" for n, _ in loop.scope.binders)
    frame = "z.stack s₀" if has_start else "z.stack orig"
    edges, chain = path(region.parts, f"{inv} k", f"{post} k", size, frame)
    if not has_start:
        edges = "    (orig : State)\n" + edges
    return frame, edges, chain


def emit_bounded(rows, loop, *, region=None):
    """Emit in a fresh section with names in the description already bound.

    A final attempt still runs. On failure its latch goes to exhaustion
    directly, never to a fictitious extra visit at the loop head.
    """
    context = region.context if region else None
    e = region.edges if region else bind_loop(rows, loop)
    require(e.success is not None and e.success+1 < e.latch, "missing early exit")
    require(loop.count != 0, "bounded body requires positive fuel")
    hit = guard_term(rows[e.success])
    back = guard_term(rows[e.latch])
    h, test, latch = e.head, e.success, e.latch
    ok, end = e.success_target, e.exhausted
    size, inv = _bindings(context or loop)
    post = f"(({(context or loop).exit_relation}) : Nat → Nat → State → Prop)"
    params = "{E : Env} " + ("" if context else "(loc : Nat → VA) ")
    pending, tested = "pending", "tested"
    setup = ""
    if context is None:
        edges = f"""    (attempt : ∀ k < {size}, RecordedContract plan E P (loc {h}) (loc {test})
      ({inv} k) (tested k))"""
    else:
        frame, edges, chain = _body_path(region, inv, "tested", size)
        inv, tested, pending = (_ranked(pred, frame) for pred in (inv, tested, pending))
        post = f"(fun (k i : Nat) (s : State) => {post} k i s ∧ Saves P {frame} s)"
        setup = f"""  have attempt : ∀ k < {size}, RecordedContract plan E P (loc {h}) (loc {test})
      ({inv} k) ({tested} k) := by
    intro k hk
    exact {chain}
"""
    return f"""

theorem boundedJoin {{plan : AccessPlan}} {{P : VA → Prop}}
    {params}(next : VA) (Q : State → Prop)
    (tested pending : Nat → State → Prop) (positive : 0 < {size})
{edges}
    (success : ∀ k < {size}, RecordedContract plan E P (loc {test}) (loc {ok})
      (fun s => {tested} k s ∧ {hit}) ({post} k {ok}))
    (resume : ∀ k < {size}, RecordedContract plan E P (loc {ok}) next ({post} k {ok}) Q)
    (failed : ∀ k < {size}, RecordedContract plan E P (loc {test}) (loc {latch})
      (fun s => {tested} k s ∧ ¬ ({hit})) ({pending} k))
    (counter : ∀ k < {size}, ∀ s, {pending} k s → (({back}) ↔ k ≠ 0))
    (again : ∀ k, k+1 < {size} → RecordedContract plan E P (loc {latch}) (loc {h})
      (fun s => {pending} (k+1) s ∧ {back}) ({inv} k))
    (last : RecordedContract plan E P (loc {latch}) (loc {end})
      (fun s => {pending} 0 s ∧ ¬ ({back})) ({post} 0 {end}))
    (finish : RecordedContract plan E P (loc {end}) next ({post} 0 {end}) Q) :
    RecordedContract plan E P (loc {h}) next ({inv} ({size}-1)) Q := by
{setup}  have win := fun k hk => (success k hk).seq (resume k hk)
  refine RecordedContract.bounded {inv} (fun i => {tested} (i+1))
    (fun _ s => {hit}) ({size}-1) (target := loc {test}) ?_ ?_ ?_ ?_
  · refine (attempt 0 positive).seq (RecordedContract.branch (fun s => {hit})
      (win 0 positive) ((failed 0 positive).seq ?_))
    exact RecordedContract.conseq
      (fun s p => ⟨p,fun yes => (counter 0 positive s p).mp yes rfl⟩)
      (last.seq finish) (fun _ q => q)
  · exact fun i hi => attempt (i+1) (by omega)
  · exact fun i hi => win (i+1) (by omega)
  · intro i hi
    have fit : i+1 < {size} := by omega
    exact (failed (i+1) fit).seq (RecordedContract.conseq
      (fun s p => ⟨p,(counter (i+1) fit s p).mpr (Nat.succ_ne_zero _)⟩)
      (again i fit) (fun _ q => q))
"""


def emit_counted(rows, loop, *, region=None):
    """The count is evaluated only on the entering arm. In particular an
    optional copy can be skipped even though its local count is constant.
    The enclosing region supplies its common continuation after either arm.
    """
    context = region.context if region else None
    e = region.edges if region else bind_loop(rows, loop)
    require(e.success is None, "need single exit")
    require(e.guard is not None or loop.count != 0, "unguarded body requires positive fuel")
    h = e.head
    back = guard_term(rows[e.latch])
    size, inv = _bindings(context or loop)
    params = "{E : Env} " + ("" if context else "(loc : Nat → VA) ")
    pending = "pending"
    setup = ""
    if context is None:
        edges = f"""    (step : ∀ k < {size}, RecordedContract plan E P (loc {h}) (loc {e.latch})
      ({inv} k) (pending k))"""
    else:
        frame, edges, chain = _body_path(region, inv, pending, size)
        inv, pending = _ranked(inv, frame), _ranked(pending, frame)
        setup = f"""  have step : ∀ k < {size}, RecordedContract plan E P (loc {h}) (loc {e.latch})
      ({inv} k) ({pending} k) := by
    intro k hk
    exact {chain}
"""
    if e.guard is None:
        start = f"""{edges}
    (pos : 0 < {size})"""
        statement = f"(loc {h}) next ({inv} ({size}-1)) Q"
        begin = f"  refine RecordedContract.dowhile {inv} ({size}-1) ?_ ?_"
        args = ""
    else:
        skip = guard_term(rows[e.guard])
        args = "A B "
        start = f"""    (skip : RecordedContract plan E P (loc {e.guard}) (loc {rows[e.guard].targets[0]})
      (fun s => A s ∧ {skip}) B)
    (bypass : RecordedContract plan E P (loc {rows[e.guard].targets[0]}) next B Q)
    (positive : ∀ s, A s → ¬ ({skip}) → 0 < {size})
{edges}
    (enter : RecordedContract plan E P (loc {e.guard}) (loc {h})
      (fun s => A s ∧ ¬ ({skip})) ({inv} ({size}-1)))"""
        statement = f"(loc {e.guard}) next A Q"
        begin = f"""  refine RecordedContract.branch (fun s => {skip}) (skip.seq bypass) ?_
  intro s start pre
  have pos := positive s pre.1 pre.2
  refine (enter.seq (RecordedContract.dowhile {inv} ({size}-1) ?_ ?_)) s start pre"""
    return f"""
theorem countedJoin {{plan : AccessPlan}} {{P : VA → Prop}}
    {params}(next : VA) ({args}C Q : State → Prop) (pending : Nat → State → Prop)
{start}
    (counter : ∀ k < {size}, ∀ s, {pending} k s → (({back}) ↔ k ≠ 0))
    (again : ∀ k < {size}-1, RecordedContract plan E P (loc {e.latch}) (loc {h})
      (fun s => {pending} (k+1) s ∧ {back}) ({inv} k))
    (last : 0 < {size} → RecordedContract plan E P (loc {e.latch}) (loc {e.exhausted})
      (fun s => {pending} 0 s ∧ ¬ ({back})) C)
    (finish : RecordedContract plan E P (loc {e.exhausted}) next C Q) :
    RecordedContract plan E P {statement} := by
{setup}{begin}
  · intro k hk
    have fit : k+1 < {size} := by omega
    exact (step (k+1) fit).seq (RecordedContract.conseq
      (fun t p => ⟨p,(counter (k+1) fit t p).mpr (Nat.succ_ne_zero _)⟩)
      (again k hk) (fun _ q => q))
  · exact (step 0 pos).seq (RecordedContract.conseq
      (fun t p => ⟨p,fun yes => (counter 0 pos t p).mp yes rfl⟩)
      ((last pos).seq finish) (fun _ q => q))
"""


def _region(plan, rows, body, suffix, imports=(), opens=(), *, bundled=True, shared_spills=False):
    """Compile each region against the same entry, footprint and record."""
    name = _camel_name(plan.spec.symbol)
    ns = f"{program().card}.Standalone.{name}.{suffix}"
    prefix = f"{program().card}.Standalone.{name}"
    calls = ([prefix+"Calls"] if bundled and plan.calls else
             [prefix+f"Call{i}" for i, _ in plan.calls])
    frame = prefix+"Spills" if shared_spills else f"{program().card}.SavedPair"
    full_frame = (prefix+"Persistent",) if shared_spills and plan.spec.loops and plan.calls else ()
    dependencies = (prefix+"Entry", *calls, frame, *full_frame, f"{program().card}.StoppedPlacement",
                    "CertiFFI.Card.Entry.RecordedJoin", *imports)
    header = lean_header().replace(f"public import {program().card}.WindowFacts",
                            "\n".join("public import " + m for m in dict.fromkeys(dependencies)))
    scopes = " ".join(("CertiFFI.Card.Entry", "IsaWitness.Std.Translate", "FunctionEntry",
                       "CertiFFI.Card.Rules.Release.Export", "KitMem", "SvebM1b", *opens))
    return header + f"""
namespace {ns}
open {scopes}
open FunctionEntry (env)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

def loc (i : Nat) : VA := Shared.base {name}.listing + {name}.entry + BitVec.ofNat 64 (4 * i)

section
{frame_code(plan, rows, shared_spills)}
end

{body.rstrip()}

end {ns}
end
"""


def _named_region(plan, rows, region, *, bundled, shared_spills):
    loop, context, edges = region.loop, region.context, region.edges
    if edges.success is None:
        join = emit_counted(rows, loop, region=region)
    else:
        join = emit_bounded(rows, loop, region=region)
    binders = "variable " + context.binders if context.binders else ""
    return _region(plan, rows, binders + "\n" + join, f"Loop{loop.head}",
                   context.imports, context.opens, bundled=bundled, shared_spills=shared_spills)


def emit_call_edges(plan, rows, *, bundled=True, shared_spills=False):
    """For a straight caller, check the transitions from the first BL through
    the last continuation. No entry or final return is manufactured here.
    """
    sites = [pc for pc, _ in plan.calls]
    require(sites and not plan.spec.loops, "need a straight-line caller")
    require(sites == [i for i, r in enumerate(rows) if r.flow == "call"], "call schedule mismatch")
    bodies = []
    # Split long lists to keep elaboration local. Adjacent groups have the
    # same endpoint, so a consumer can use seq with identical state predicates.
    for index in range(0, len(sites), 6):
        start = sites[index]
        end = sites[index+6] if index+6 < len(sites) else sites[-1]+1
        edges, term = path(pieces(rows, start, end), "A", "B")
        bodies.append(f"""
theorem calls{start} {{E : Env}} {{plan : AccessPlan}} {{P : VA → Prop}}
    (stackBase : VA) (orig : State) (A B : State → Prop)
{edges} :
    RecordedContract plan E P (loc {start}) (loc {end})
      (fun s => A s ∧ Saves P stackBase orig s)
      (fun s => B s ∧ Saves P stackBase orig s) := by
  exact {term}
""")
    return _region(plan, rows, "".join(bodies), "CallEdges", bundled=bundled,
                   shared_spills=shared_spills)


def emit_loop(plan, rows):
    """Keep the single-child replay projection used by render_pilot stable.

    This proof only carries the machine state needed to replay the trace.
    Use emit_named_loop for the functional invariant and child obligations.
    """
    loop, = plan.spec.loops
    scalar = next((a for a in plan.spec.scalars if a.name == loop.count), None)
    require(scalar is not None, "missing replay count")
    return _replay(plan, rows, f"z.x{scalar.reg}.toNat")


def emit_named_loop(plan, rows, *, bundled=True, shared_spills=False):
    """Render the declared invariants with an edge for each decoded BL.

    Replay alone cannot establish a functional predicate at a loop head.
    Require initialization and preservation over the very same record.
    """
    require(plan.spec.loops, "missing loop")
    sections = [_named_region(plan, rows, region, bundled=bundled, shared_spills=shared_spills)
                for region in plan.bind(rows).regions]
    if len(sections) == 1:
        return sections[0]
    # Lean requires every import before the first section.
    imports = {}
    parts = []
    for section in sections:
        header, code = section.split("@[expose]", 1)
        imports.update(dict.fromkeys(line for line in header.splitlines() if line.startswith("public import ")))
        parts.append("@[expose]" + code.rstrip())
    return "/- SPDX-License-Identifier: Apache-2.0 -/\nmodule\n" + "\n".join(imports) + "\n\n" + "\n\n".join(parts) + "\n"
