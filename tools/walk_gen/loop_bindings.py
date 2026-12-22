# SPDX-License-Identifier: Apache-2.0
"""Loop exits and recorded countdown joins from decoded instructions."""
from dataclasses import dataclass
from .function_entry import HEADER, ROOT, CARD, require, _camel_name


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
        if i < h and row.flow == "branch" and row.targets[0] == end + 1:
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
    require(len(guards) <= 1 and len(exits) <= 1, "ambiguous exits")
    require(bool(exits) == bool(loop.exit_relation), "early exit needs an exit relation")
    return LoopEdges(h, end, end+1, guards[0] if guards else None,
                     *(exits[0] if exits else (None, None)))


def _branch(name, rows, i, taken):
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
    (rows : Rows plan) (cur : At env (loc {i}) u)
    (snap : atState a g sp {flags} V u) (test : {test} = {str(taken).lower()}) :
    ∃ t, Run env 1 u t ∧ At env (loc {target}) t ∧ atState a g sp {flags} V t ∧
      Recorded plan env P 1 u t := by
  obtain ⟨t,_,run,pos,out⟩ := step{kind}Timed safe det (g := g) (fl := {"none" if cb else "fl"})
    {fields} (placed {i} (by decide)) (placed {target} (by decide))
    (continues_of_ok (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simp only [test, ↓reduceIte{"" if taken else ", Bool.false_eq_true"}]; decide +kernel) u cur snap
  exact ⟨t,run,pos,out,Recorded.noData (op := {name}.operands {i}) run det cur
    (placed {i} (by decide)) (rows {i} (by decide)) (by decide +kernel) (by decide +kernel) rfl⟩
"""


def _segment(block, state, cur):
    return f"""seg{block} env safe det {state} origin {state}.regs.gpr {state}.regs.SP_EL0
    none (el0ReadByte? (seeReset {state})) code {{}} {cur}
    ⟨.refl _,rfl,rfl,True.intro,fun _ _ => rfl⟩ plan (fun _ => 8) rows
    (fun _ _ => by decide) P"""


def emit_loop(plan, rows):
    """Lower a guarded scalar countdown around one in-place child call."""
    spec = plan.spec
    loop, = spec.loops
    e = bind_loop(rows, loop)
    guard, head, latch, done = e.guard, e.head, e.latch, e.exhausted
    (call, _), = plan.calls
    scalar, = spec.scalars
    require(guard is not None and e.success is None and head == guard + 2
            and call == head + 2 and latch == call + 2, "need guarded call countdown")
    require(loop.count == scalar.name and scalar.bits == 32 and rows[guard].tag == "cbz"
            and rows[guard].fields[::2] == (0, scalar.reg), "guard does not test count")
    reg = rows[head-1].fields[-1]
    require(rows[head-1].tag == "orr" and rows[head-1].fields == (0,0,scalar.reg,0,31,reg)
            and 19 < reg < 30, "need preserved low-word counter")
    require(rows[latch-1].tag == "subsImm" and rows[latch-1].fields == (0,reg,reg,1,0)
            and rows[latch].tag == "condBranch" and rows[latch].fields[1] == 1,
            "need decrement followed by NE")
    require(all(rows[head+i].tag == "addImm" and rows[head+i].fields == (1,i,31,0,0)
                for i in range(2)), "need in-place stack arguments")
    name = _camel_name(spec.symbol)
    ns = f"{CARD}.Standalone.{name}"
    own = plan.depth - spec.frame
    save, = [r.fields[1]*8 for r in rows[:guard] if r.tag == "stp" and r.fields[2:] == (30,31,29)]
    require(save >= 32 and save+16 <= spec.frame, "child destination overlaps save")
    slot = own + save
    src = scalar.reg
    hdr = HEADER.replace(f"public import {CARD}.WindowFacts", "\n".join(
        "public import " + n for n in [
            ns+"Prefix", ns+"Placement", ns+"Tail", CARD+".RecordedReturn",
            "CertiFFI.Card.Entry.RecordedJoin", "CertiFFI.Card.Walk.Counter",
            *(f"{ROOT}.CTKernel.Gen.{name}Record{b}" for b in (1,2,3))]))
    text = hdr + f"""
namespace {ns}
open {name}Blocks {name}Records EC IsaWitness.Std.Translate
open CertiFFI.Card.Entry CertiFFI.Card.Rules.Release.Export KitMem SvebM1b
open IsaWitness.Forms.Impl.Forms FunctionEntry
open FunctionEntry (env)
attribute [local instance] SveV1Closed.step_StepFacts

private abbrev origin := Shared.base {name}.listing
private abbrev Rows (plan : AccessPlan) :=
  ∀ i < {name}.count, plan (loc i) = some ({name}.operands i,8)

variable {{P : VA → Prop}} {{z : Args}} {{s₀ : State}} {{plan : AccessPlan}}

private theorem carry {{u t : State}} {{g : Vector VA 31}} {{fl : Option (BitVec 4)}}
    (h : Ready env P z s₀) (pre : Tail P z s₀ u)
    (snap : atState u g u.regs.SP_EL0 fl (el0ReadByte? (seeReset u)) t)
    (dst : g[19] = u.regs.gpr[19]) : Tail P z s₀ t := by
  have sv : SpanAt P (z.stack + {slot}#64) 16 8 :=
    h.frame.subspan {slot} (by decide) rfl (by decide) (by decide)
  refine ⟨pre.mem.atSnapshot (snap := ⟨g,_,fl,_⟩) snap pre.mem.present,
    snap.2.2.1.trans pre.sp,pre.saved.transport ?_,?_⟩
  · exact fun j hj => snap.2.2.2.2 _ (pre.mem.low _ (sv.covers j hj))
  · rw [snap.2.1,dst,pre.dst]
"""
    for i in (guard, latch):
        for taken in (True, False):
            text += _branch(name, rows, i, taken)
    text += f"""
private def Inv (P : VA → Prop) (z : Args) (s₀ : State) (k : Nat) (t : State) :=
  Tail P z s₀ t ∧ Walks (seeReset s₀) (seeReset t) ∧
  k < z.x{src}.toNat ∧ t.regs.gpr[{reg}] = BitVec.ofNat 64 (k+1)

private def CallStep (P : VA → Prop) (z : Args) (s₀ : State) (plan : AccessPlan) :=
  ∀ u, At env (loc {call}) u → Tail P z s₀ u → Walks (seeReset s₀) (seeReset u) →
    u.regs.gpr[0] = u.regs.SP_EL0 → u.regs.gpr[1] = u.regs.SP_EL0 →
    ∃ n t, Run env n u t ∧ At env (loc {call+1}) t ∧
      Returns env P (z.stack + {own}#64) z.stack {own} u t ∧ Recorded plan env P n u t

private theorem body (h : Ready env P z s₀) (rows : Rows plan)
    (child : CallStep P z s₀ plan) (k : Nat) :
    RecordedContract plan env P (loc {head}) (loc {call+1}) (Inv P z s₀ k) (Inv P z s₀ k) := by
  rintro s atH ⟨tail,walk,bound,count⟩
  obtain ⟨u,run,atCall,snap,rec1⟩ := {_segment(2,"s","atH")}
  change atSnap s (block2_out origin s.regs.gpr s.regs.SP_EL0 none
    (el0ReadByte? (seeReset s))) u at snap
  have tu := carry (g := b2_g_{call} origin s.regs.gpr s.regs.SP_EL0 none
    (el0ReadByte? (seeReset s))) (fl := none) h tail snap (by simp [b2_g_{call},b2_g_{head+1},Vector.setIfInBounds])
  have wu := walk.trans run.walk
  have args : u.regs.gpr[0] = u.regs.SP_EL0 ∧ u.regs.gpr[1] = u.regs.SP_EL0 := by
    rw [snap.2.1,snap.2.2.1]
    simp [block2_out,b2_g_{call},b2_g_{head+1},Vector.setIfInBounds,
      KitL1.addSubImmU_val64,KitL1.op64U,snapRegs,AddSubImm.immOf] <;> decide
  obtain ⟨n,t,r,pos,res,rec2⟩ := child u atCall tu wu args.1 args.2
  have sv : SpanAt P (z.stack + {slot}#64) 16 8 :=
    h.frame.subspan {slot} (by decide) rfl (by decide) (by decide)
  have saved : SavedPair (el0ReadByte? (seeReset t)) (z.stack + {slot}#64) s₀.regs.gpr[29] z.lr := by
    apply tu.saved.transport
    intro j hj
    rw [SeeResetView.el0ReadByte?_seeReset,SeeResetView.el0ReadByte?_seeReset]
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
  refine ⟨_,t,run.append r,pos,⟨⟨res.mem,res.sp.trans tu.sp,saved,
    (res.callee 19 (by decide) (by decide)).trans tu.dst⟩,wu.trans r.walk,bound,?_⟩,rec1.append rec2⟩
  rw [res.callee {reg} (by decide) (by decide),snap.2.1]
  simpa [block2_out,b2_g_{call},b2_g_{head+1},Vector.setIfInBounds] using count
"""
    text += f"""
private theorem latchStep (h : Ready env P z s₀) (rows : Rows plan) (k : Nat) :
    RecordedContract plan env P (loc {call+1}) (loc (if k = 0 then {done} else {head}))
      (Inv P z s₀ k) (if k = 0 then Tail P z s₀ else Inv P z s₀ (k-1)) := by
  rintro s cur ⟨tail,walk,bound,count⟩
  obtain ⟨u,r,atB,snap,log⟩ := {_segment(3,"s","cur")}
  let V := el0ReadByte? (seeReset s)
  let g := b3_g_{latch} origin s.regs.gpr s.regs.SP_EL0 none V
  let fl := b3_fl_{latch} origin s.regs.gpr s.regs.SP_EL0 none V
  change atState s g s.regs.SP_EL0 (some fl) V u at snap
  have dst : g[19] = s.regs.gpr[19] := by simp [g,b3_g_{latch},Vector.setIfInBounds]
  have lo := z.x{src}.isLt
  obtain ⟨dec,bit⟩ := Counter.countdown ⟨0,{reg},{reg},1,0⟩
    (snapRegs (pcAt origin {latch-1}) s.regs.gpr s.regs.SP_EL0 0#4) k (by decide) (by decide) (by
      change (s.regs.gpr[{reg}].setWidth 32).toNat = _
      rw [count,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
      omega)
  have flag : condHolds 1#4 fl = (k != 0) := by
    apply Counter.branch_ne
    exact bit
  have val : g[{reg}] = BitVec.ofNat 64 k := by
    simp only [g,b3_g_{latch},Vector.setIfInBounds]
    simpa [Vector.setIfInBounds] using dec
  by_cases zero : k = 0
  · obtain ⟨t,r',pos,out,log'⟩ := edge{latch}_{done} (P := P) rows atB snap (by simpa [zero] using flag)
    rw [ite_eq_left zero,ite_eq_left zero]
    exact ⟨_,t,r.append r',pos,carry h tail out dst,log.append log'⟩
  · obtain ⟨t,r',pos,out,log'⟩ := edge{latch}_{head} (P := P) rows atB snap (by exact flag.trans (bne_iff_ne.mpr zero))
    rw [ite_eq_right zero,ite_eq_right zero]
    refine ⟨_,t,r.append r',pos,⟨carry h tail out dst,walk.trans (r.append r').walk,
      by omega,?_⟩,log.append log'⟩
    rw [out.2.1,val,show k-1+1 = k by omega]
"""
    text += f"""
private def Front (P : VA → Prop) (z : Args) (s₀ t : State) :=
  Tail P z s₀ t ∧ Walks (seeReset s₀) (seeReset t) ∧
  t.regs.gpr[{src}].extractLsb' 0 32 = z.x{src}

private theorem skipTest {{s : State}} (front : Front P z s₀ s) :
    cbzIsZero 0#1 {src}#5 s.regs.gpr = (z.x{src}.toNat == 0) := by
  rw [← front.2.2]
  simp [cbzIsZero,Branch.Compare.operand,Branch.Compare.gprValue,
    KitL1.onGpr,ArmFull.Functions.IsZero,BitVec.extractLsb']
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,beq_iff_eq,← BitVec.toNat_inj]
  change (s.regs.gpr[{src}].setWidth 32).toNat = 0 ↔ _
  simp

private theorem join (h : Ready env P z s₀) (rows : Rows plan)
    (child : CallStep P z s₀ plan) :
    RecordedContract plan env P (loc {guard}) (loc {done}) (Front P z s₀) (Tail P z s₀) := by
  refine RecordedContract.guarded (fun _ => z.x{src}.toNat = 0)
    (Inv P z s₀) (z.x{src}.toNat-1) (target := loc {head}) ?_ ?_ ?_ ?_
  · rintro s pos ⟨f,zero⟩
    obtain ⟨t,r,p,out,log⟩ := edge{guard}_{done} (P := P) (a := s) (g := s.regs.gpr)
      (sp := s.regs.SP_EL0) (V := el0ReadByte? (seeReset s)) rows pos
      ⟨.refl _,rfl,rfl,trivial,fun _ _ => rfl⟩ (by exact (skipTest f).trans (beq_iff_eq.mpr zero))
    exact ⟨_,t,r,p,carry h f.1 out rfl,log⟩
  · rintro s pos ⟨f,nz⟩
    obtain ⟨u,r,p,out,log⟩ := edge{guard}_{guard+1} (P := P) (a := s) (g := s.regs.gpr)
      (sp := s.regs.SP_EL0) (V := el0ReadByte? (seeReset s)) rows pos
      ⟨.refl _,rfl,rfl,trivial,fun _ _ => rfl⟩ (by exact (skipTest f).trans (beq_eq_false_iff_ne.mpr nz))
    have tu := carry h f.1 out rfl
    obtain ⟨t,r',atH,snap,log'⟩ := {_segment(1,"u","p").replace(chr(10),chr(10)+"  ")}
    let g := b1_g_{head} origin u.regs.gpr u.regs.SP_EL0 none (el0ReadByte? (seeReset u))
    change atState u g u.regs.SP_EL0 none (el0ReadByte? (seeReset u)) t at snap
    have dst : g[19] = u.regs.gpr[19] := by
      simp [g,b1_g_{head},LogicalShift.Orr.operands,Vector.setIfInBounds]
    refine ⟨_,t,r.append r',atH,⟨carry h tu snap dst,f.2.1.trans (r.append r').walk,
      by omega,?_⟩,log.append log'⟩
    rw [snap.2.1,show z.x{src}.toNat-1+1 = z.x{src}.toNat by omega]
    simp [g,b1_g_{head},LogicalShift.Orr.operands,Vector.setIfInBounds]
    rw [out.2.1,← f.2.2]
    change ((0#32 ||| (s.regs.gpr[{src}].setWidth 32 <<< (0 : Nat))).setWidth 64) = _
    rw [BitVec.shiftLeft_zero,BitVec.zero_or]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb']
  · intro k _
    exact (body h rows child (k+1)).seq (by simpa using latchStep h rows (k+1))
  · exact (body h rows child 0).seq (by simpa using latchStep h rows 0)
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
theorem loop (h : Ready env P z s₀)
    (rows : ∀ i < {name}.count, plan (loc i) = some ({name}.operands i,8))
    (child : ∀ u, At env (loc {call}) u → Tail P z s₀ u → Walks (seeReset s₀) (seeReset u) →
      u.regs.gpr[0] = u.regs.SP_EL0 → u.regs.gpr[1] = u.regs.SP_EL0 →
      ∃ n t, Run env n u t ∧ At env (loc {call+1}) t ∧
        Returns env P (z.stack + {own}#64) z.stack {own} u t ∧ Recorded plan env P n u t)
    (at0 : At env (loc 0) s₀) :
    ∃ n t, Run env n s₀ t ∧ At env (loc {done}) t ∧
      Recorded plan env P n s₀ t ∧ Tail P z s₀ t := by
  obtain ⟨{params.replace(" ",",")},u,r,cur,snap,log,fill,save⟩ :=
    prefix0 h origin safe det code at0 rows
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
  obtain ⟨n,v,run,pos,tail,rec1⟩ := join h rows child u cur front
  exact ⟨_,v,r.append run,pos,log.append rec1,tail⟩

end {ns}
end
"""
    return "\n".join(line.rstrip() for line in text.splitlines()) + "\n"
