# SPDX-License-Identifier: Apache-2.0
"""Generate a single recorded body, functional post and internal continuation."""
from .program import program
import re

from .function_entry import lean_header, _camel_name, active, require
from .function_tail import saved_offset


def _leaf(plan, rows, name, end):
    loads = [f"{x}_{i}" for i, row in enumerate(rows[:end]) if row.tag == "ldp"
             for x in ("lo", "hi")]
    text = f"""    obtain ⟨{','.join(loads)},t,run,cur,snap,log,fill⟩ := prefix0 h (base {name}.listing)
      Standalone.safe Standalone.det code start localRows.here
    refine ⟨{end},t,run,cur,⟨h.memory.atSnapshot snap fill,?_⟩,log⟩
    rw [snap.2.1]
    simp only [{name}Blocks.block0_out]
"""
    for i in reversed(range(end)):
        if rows[i].tag == "stp":
            continue
        text += f"    unfold {name}Blocks.b0_g_{i+1}\n"
        text += "    rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]\n" * (
            2 if rows[i].tag == "ldp" else 1)
    return text + "    exact h.lr\n"


def _terms(plan):
    spec = plan.spec
    buffers = list(active(spec))
    vals = [b.name.removesuffix("Ptr") for b in buffers if b.mode == "r" or len(buffers) == 1]
    delta = plan.depth - spec.frame
    subst = {"E":"env", "sp1":f"(z.stack + {delta}#64)" if delta else "z.stack"}
    subst.update({b.name:f"z.p{b.reg}" for b in buffers})
    subst.update({x.name:f"z.x{x.reg}.toNat" for x in spec.scalars})
    def resolve(term):
        return re.sub(r"\w+", lambda m: subst.get(m[0],m[0]), term)
    return vals, resolve(spec.pre), resolve(spec.post)


def emit_joint(plan, plans, rows, *, internal, front_only=False):
    spec = plan.spec
    name = _camel_name(spec.symbol)
    end, = plan.returns
    ns = f"{program().card}.Standalone.{name}"
    imports = [f"{program().card}.RecordedReturn", f"{program().card}.Standalone.{name}Placement",
               f"{program().card}.Standalone.{name}Prefix", f"{program().kernel}.EC.BlockGlue"]
    children = [f"Standalone.{_camel_name(child)}" for _, child in plan.calls]
    require(len(children) <= 1, "multiple call edges need a schedule")
    child_fields, cascade = "", ""
    if children:
        pc, child = plan.calls[0]
        imports += [f"{program().card}.Standalone.{_camel_name(child)}Joint",
                    f"{program().card}.Standalone.{name}Bind{pc}", f"{program().card}.Standalone.{name}Tail"]
        if not front_only:
            imports.append(f"{program().card}.Standalone.{name}Frame")
        if spec.loops:
            imports.append(f"{program().card}.Standalone.{name}Loop")
        child_fields = f"  child : {children[0]}.Rows plan\n"
        cascade = "  · exact rows.child.restrict clear.child\n"
    h = lean_header().replace(f"public import {program().card}.WindowFacts",
                       "\n".join("public import " + i for i in imports))
    vals, pre, post = _terms(plan)
    delta = plan.depth - spec.frame
    limb = " ".join(vals)
    text = h + f"""
namespace {ns}
open FunctionEntry CertiFFI.Card.Entry CertiFFI.Math.Limbs4 FE
open CertiFFI.Card.Rules.Release.Export.KitMem
open OSWitness.Linux EC IsaWitness.Std.Translate
set_option linter.unusedVariables false

structure Rows (plan : AccessPlan) : Prop where
  here : ∀ i < {name}.count, plan (loc i) = some ({name}.operands i,8)
{child_fields}
variable {{P : VA → Prop}} {{z : Args}} {{s₀ : State}} {{plan : AccessPlan}}

theorem Rows.restrict {{lr : VA}} (rows : Rows plan) (clear : Outside lr) :
    Rows (fun p => if p = lr then none else plan p) := by
  constructor
  · intro i hi
    simpa only [ite_eq_right (clear.here i hi)] using rows.here i hi
{cascade}
"""
    if children:
        text += _front(plan, plans, rows, name)
        if front_only:
            return text + f"end {ns}\nend\n"
    text += f"""theorem recover (k : LinuxK) (h : Ready env P z s₀) (clear : Outside z.lr)
    (low : z.lr.toNat < 2^55) (rows : Rows plan)
    ({limb} : Limbs4) (input : ({pre}) s₀) :
    RecordedContract plan env P (loc 0) (loc {end}) (fun u => u = s₀)
      (fun t => (Mapped P t ∧ t.regs.gpr[30] = z.lr) ∧ ({post}) t) := by
  let body : AccessPlan := fun pc => if pc = z.lr then none else plan pc
  have localRows : Rows body := rows.restrict clear
  have walk : RecordedContract body env P (loc 0) (loc {end}) (fun u => u = s₀)
      (fun t => Mapped P t ∧ t.regs.gpr[30] = z.lr) := by
    rintro s start eq
    subst s
"""
    if not children:
        text += _leaf(plan, rows, name, end)
    else:
        tail_input = "⟨readyTail,run.walk⟩" if spec.loops else "readyTail"
        text += f"""    obtain ⟨n,t,run,cur,log,readyTail⟩ := beforeTail k h localRows start
    obtain ⟨m,v,r,exit,out,last⟩ := tail h localRows.here t cur {tail_input}
    exact ⟨n+m,v,run.append r,exit,out,log.append last⟩
"""
    text += f"""  have embed : ∀ addr row, body addr = some row → plan addr = some row := by
    intro addr row hit
    unfold body at hit
    split at hit
    · contradiction
    exact hit
  exact RecordedContract.withFunctional k Standalone.safe Standalone.det (placed {end} (by decide))
    (clear.here 0 (by decide)) (clear.here {end} (by decide)) low (by simp [body]) embed walk
    (functional h clear {limb}) (by rintro _ rfl; exact input) (fun _ x => x.2) (restored h {limb})
"""
    if internal:
        text += f"""
theorem internalReturn {{u : State}} {{imm : BitVec 26}} (k : LinuxK)
    (h : Ready env P z s₀) (clear : Outside z.lr) (low : z.lr.toNat < 2^55)
    (cont : ∃ w, env.code z.lr w) (rows : Rows plan)
    (bl : BlPost u s₀ imm) (start : At env (loc 0) s₀) :
    ∃ n t, Run env n s₀ t ∧ At env z.lr t ∧ Returns env P z.p0 z.stack {plan.depth} u t ∧
      Recorded plan env P n s₀ t := by
  obtain ⟨{','.join(vals)},input⟩ := h.input
  obtain ⟨n,b,run,cur,⟨⟨mem,lr⟩,post⟩,log⟩ := recover k h clear low rows {limb} input s₀ start rfl
  obtain ⟨t,last,out,rp,row⟩ := Recorded.stepRet (P := P) Standalone.safe Standalone.det
    (show RetSite env (loc {end}) z.lr from ⟨placed {end} (by decide),cont,low⟩)
    cur lr (rows.here {end} (by decide))
  refine ⟨n+1,t,run.append last,out,Returns.ofRet bl rp last mem ?_ ?_ ?_,log.append row⟩
"""
        if not children:
            text += """  · exact post.1.sp
  · exact post.1.callee
  · intro q low outside _
    apply post.1.memFrame q _ outside
    rw [BitVec.getLsbD]
    simp [Nat.testBit_lt_two_pow (show q.toNat < 2^55 from low)]
"""
        elif not delta:
            text += """  · exact post.sp.trans h.sp.symm
  · exact post.callee
  · exact post.memFrame
"""
        else:
            text += f"""  · rw [post.1,h.sp,BitVec.add_assoc]; rfl
  · exact post.2.1
  · intro q hq away stack
    apply post.2.2.2.2.2.2 q hq away
    rwa [BitVec.add_sub_cancel]
"""
    return text + f"end {ns}\nend\n"


def _front(plan, plans, rows, name):
    (pc, sym), = plan.calls
    child = "Standalone." + _camel_name(sym)
    next_pc = plan.blocks[-1].start
    depth = plans[sym].depth
    slot = saved_offset(plan, rows)
    body = f"""theorem beforeTail (k : LinuxK) (h : Ready env P z s₀) (rows : Rows plan)
    (at0 : At env (loc 0) s₀) :
    ∃ n t, Run env n s₀ t ∧ At env (loc {next_pc}) t ∧ Recorded plan env P n s₀ t ∧
      Tail P z s₀ t := by
"""
    if plan.spec.loops:
        body += f"""  refine loop h rows.here ?_ at0
  intro u atU tailU front x0 x1
  let snap : StateSnap := ⟨u.regs.gpr,u.regs.SP_EL0,none,el0ReadByte? (seeReset u)⟩
  have atSnapU : atSnap s₀ snap u := ⟨front,rfl,rfl,True.intro,fun _ _ => rfl⟩
"""
        bind = f"""bind_{pc} (snap := snap) h tailU.mem.present tailU.sp
    (x0.trans tailU.sp) (x1.trans tailU.sp) u v atU atSnapU bp jump"""
    else:
        require(pc == plan.blocks[0].end, "call not at first block boundary")
        vals = [f"{x}_{i}" for i, row in enumerate(rows[:pc]) if row.tag == "ldp"
                for x in ("lo", "hi")]
        body += f"""  obtain ⟨{','.join(vals+['u','run','atU','snap','first','fill','saved'])}⟩ :=
    prefix0 h (base {name}.listing) Standalone.safe Standalone.det code at0 rows.here
"""
        bind = f"blockBind_{pc} h (base {name}.listing) {' '.join(vals)} u v atU snap bp jump"
    body += f"""  obtain ⟨v,jump,atV,bp,linkLog⟩ := Recorded.stepBl (P := P)
    Standalone.safe Standalone.det bl_{pc} atU (rows.here {pc} (by decide)) (by decide)
  have ready := {bind}
  have resume : pc_{pc} + 4#64 = loc {pc+1} := by
    unfold pc_{pc} loc
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨n,t,childRun,returned,result,childLog⟩ :=
    {child}.internalReturn k ready childOutside_{pc}
      (show (pc_{pc} + 4#64).toNat < 2^55 by rw [resume]; exact resumeLow)
      ⟨_,continuation_{pc}⟩ rows.child bp atV
  change At env (pc_{pc} + 4#64) t at returned
  rw [resume] at returned
"""
    if plan.spec.loops:
        return body + """  exact ⟨1+n,t,jump.append childRun,returned,result,linkLog.append childLog⟩

"""
    out = "h.apart0.flip" if plan.spec.buffers[0].writable else None
    body += f"""  refine ⟨{pc}+1+n,t,(run.append jump).append childRun,returned,
    (first.append linkLog).append childLog,result.mem,?_,?_⟩
  · exact result.sp.trans (bp.sp.symm.trans ready.sp)
  · have here : SpanAt P (z.stack + {slot}#64) 16 8 :=
      h.frame.subspan {slot} (by decide) rfl (by decide) (by decide)
    apply SavedPair.resume saved snap result here ready.span0 ready.frame
"""
    if out:
        body += f"""    · exact (Apart.suffix (off := {slot}) (size := 16) h.apart0 h.frame (by decide)).flip
"""
    else:
        body += f"""    · change Apart (z.stack + {depth}#64) 32 (z.stack + {slot}#64) 16
      have := h.frame.low
      unfold Apart
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
"""
    return body + f"""    · exact Apart.slot h.frame {slot} (by decide) (by decide)

"""


def emit_terminal(plan):
    spec = plan.spec
    name = _camel_name(spec.symbol)
    end, = plan.returns
    vals, pre, post = _terms(plan)
    params = "".join(f" (x{x.reg} : BitVec {x.bits})" for x in spec.scalars)
    args = "".join(f" x{x.reg}" for x in spec.scalars)
    ns = f"{program().card}.Standalone.{name}"
    header = lean_header().replace(f"{program().card}.WindowFacts", f"{program().card}.Standalone.DeckDispatch")
    return header + f"""
namespace {ns}
open FunctionEntry CertiFFI.Card.Entry CertiFFI.Math.Limbs4 FE
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.KitMem
open IsaWitness.Std.Translate

theorem terminal{params} (i : Fin 2) :
    let e := site env.ret{args}
    let z := fixture env.ret{args}
    let s₀ := e.start i
    let plan := Deck.accessPlan (e.context i)
    At env (loc 0) s₀ ∧ Ready env scope z s₀ ∧ ∃ {' '.join(vals)} n preRet t,
      ({pre}) s₀ ∧ Run env n s₀ preRet ∧ At env (loc {end}) preRet ∧
      ({post}) preRet ∧
      Contract env (loc 0) (loc {end}) (fun u => u = s₀) (fun t => t = preRet ∧ ({post}) t) ∧
      Run env 1 preRet t ∧ Run env (n+1) s₀ t ∧ t.regs._PC = env.ret ∧
      Recorded plan env scope (n+1) s₀ t ∧
      (∀ main k, TableRecorded.ReturningRows env scope s₀ main k) ∧
      TableRecorded.ViewsAt (n+1) env scope plan s₀ (e.context i) := by
  let e := site env.ret{args}
  let plan := Deck.accessPlan (e.context i)
  have h := ready env.ret{args} i
  have low : env.ret.toNat < 2^55 := by decide +kernel
  have rows : Rows plan := Deck.rows{name} (e.context i) rfl
  obtain ⟨{','.join(vals)},input⟩ := h.input
  obtain ⟨n,preRet,bodyRun,cur,⟨⟨_,lr⟩,post⟩,log⟩ :=
    recover Shared.k h terminalOutside low rows {' '.join(vals)} input (e.start i) (e.initial i) rfl
  let v : StateSnap := ⟨preRet.regs.gpr,preRet.regs.SP_EL0,none,el0ReadByte? (seeReset preRet)⟩
  have snap : atSnap preRet v preRet := ⟨Walks.refl _,rfl,rfl,trivial,fun _ _ => rfl⟩
  have eq : v.g[30] = env.ret := lr
  have exit : env.code (loc {end}) retX30Word := placed {end} (by decide)
  obtain ⟨t,last,stop,_⟩ := terminalRet Standalone.safe Standalone.det exit (v := v)
    (by rw [eq]; exact low) preRet cur snap
  have row := Recorded.noData (P := scope) (op := .ret retX30Fields) (align := 8)
    last Standalone.det cur exit (rows.here {end} (by decide)) (by decide) (by decide +kernel) rfl
  let z := fixture env.ret{args}
  let s₀ := e.start i
  have same : RecordedContract plan env scope (loc 0) (loc {end}) (fun u => u = s₀)
      (fun t => t = preRet ∧ ({post}) t) := by
    intro u _ hu
    subst u
    exact ⟨n,preRet,bodyRun,cur,⟨rfl,post⟩,log⟩
  have allRows := log.append row
  have done := stop.trans eq
  exact ⟨e.initial i,h,{','.join(vals)},n,preRet,t,input,bodyRun,cur,post,same.toContract,last,bodyRun.append last,done,allRows,
    TableRecorded.projectAt trivial allRows done Shared.k (Deck.covered (e.context i))
      (Deck.replay (e.context i)) (e.setup i) (e.privacy i)⟩

end {ns}
end
"""
