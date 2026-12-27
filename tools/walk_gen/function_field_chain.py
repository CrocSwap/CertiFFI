# SPDX-License-Identifier: Apache-2.0
"""Lift a chain of placed field calls to exact runs in any linked environment."""
from .program import program
from .function_entry import lean_header, _camel_name, field_input, field_terms, require
from .function_frame import emit_frame
from .function_prefix import fields_for
from .function_sequence import emit_prologue
from .function_tail import emit_tail, saved_offset
from .loop_bindings import emit_counted_caller


def descent(plan, plans):
    chain = [plan]
    while chain[-1].calls:
        require(len(chain[-1].calls) == 1, "expected a linear child chain")
        nxt = plans[chain[-1].calls[0][1]]
        require(nxt.spec.symbol not in {p.spec.symbol for p in chain} and not nxt.spec.loops,
                "expected acyclic fixed-length children")
        chain.append(nxt)
    require(all(len(p.returns) == 1 and p.spec.pre and p.spec.post for p in chain),
            "expected one field exit per listing")
    return chain


def _cost(chain):
    # The fixed straight-line duration includes each BL and each RET once.
    require(not any(p.spec.loops for p in chain), "dynamic child duration")
    return sum(p.returns[0] + 1 for p in chain)


def _local(text, name, pc, *, counted=False):
    """Isolate live segment consumers from the frozen namespace and record files."""
    ns = f"{program().card}.Standalone.{name}"
    for suffix in ("Tail", "Loop", "Frame", "Prefix"):
        text = text.replace(f"public import {ns}{suffix}\n", f"public import {ns}Live{suffix}\n")
    text = text.replace(f"public import {ns}Calls\n", f"public import {ns}Bind{pc}\n")
    stem = f"public import {program().gen}.{name}"
    text = text.replace(stem+"Record", stem+"LiveRecord")
    if counted:
        return text.replace(f"namespace {ns}\n", f"namespace {ns}\nopen LiveChain\n")
    return (text.replace(f"namespace {ns}\n", f"namespace {ns}.LiveChain\n")
            .replace(f"end {ns}\n", f"end {ns}.LiveChain\n"))


def live_parts(plan, plans, rows, addr, *, raw=False):
    """Use the same checked blocks as the pilot. Emit only the additional segBody theorems."""
    chain = descent(plan, plans)
    (pc, _), = plan.calls
    name = _camel_name(plan.spec.symbol)
    records = {}
    fields = fields_for(plan, rows, addr, records=records, segment_body=True, body_only=True)
    if plan.spec.loops:
        parts = emit_counted_caller(plan, rows, fields, _cost(chain[1:]))
    else:
        require(len(plan.blocks) == 2 and plan.blocks[0].end == pc and
                plan.blocks[1].start == pc+1, "expected contiguous single call")
        parts = {"Prefix": emit_prologue(plan, rows, fields, save_pair=True, raw=raw),
                 "Tail": emit_tail(plan, rows, live=True),
                 "Frame": emit_frame(plan, rows, fields, live=True, raw=raw)}
    modules = {name+"Live"+suffix: _local(code, name, pc, counted=suffix=="Counted")
               for suffix, code in parts.items()}
    return {key.replace(name+"Record", name+"LiveRecord", 1): code
            for key, code in records.items()}, modules


def linked_arguments(plan, chain, names, *, groups=None):
    """Arguments shared by a chain and a caller of multiple stages of that chain."""
    spec = plan.spec
    _, args, vals, off, sp, resolve = field_terms(spec, plan.depth, env="E")
    sites = [p.calls[0][0] for p in chain[:-1]]
    clear = ["clear.in" + names[0] if groups else "clear"]
    for c in names[1:]:
        clear.append(clear[-1] + ".in" + c)
    terms = [f"FE.{spec.symbol}_linked_body (stopAt E z.lr)",
             "(stopAt_safe good _) (stopAt_det det _)"]
    if groups:
        terms.append(f"(base {_camel_name(spec.symbol)}.listing)")
    terms.extend(f"(base {n}.listing)" for n in names)
    terms.extend([*args, sp, *vals])
    terms.extend(f"z.x{x.reg}.toNat z.x{x.reg}.isLt" for x in spec.scalars)
    terms.extend(f"({n}.words {pc}) (({n}.words {pc}).extractLsb' 0 26)"
                 for n, pc in zip(names, sites))
    terms.append("s₀")
    if groups:
        terms.append(groups)
    for n, cl in zip(names[:-1], clear):
        terms.append(f"""(by
      first
      | exact fun i hi _ => {cl}.lookup code i hi
      | exact ⟨{cl}.code code,{cl}.lookup code ({n}.count-1) (by decide)⟩)""")
    terms.append(f"({clear[-1]}.lookup code)")
    for pc, n, cl, nxt in zip(sites, names, clear, clear[1:]):
        terms.append(f"""(code.stoppedBl Standalone.{n}.bl_{pc} ({cl}.here {pc} (by decide))
      ({nxt}.here 0 (by decide)))""")
    if chain[0].spec.loops:
        terms.append(f"Standalone.{names[0]}.Live.low")
    terms.extend("(by by_address)" for _ in sites)
    if groups:
        terms.extend(["h.span1.low", "h.span0.low"])
    if off:
        terms.append("(by rw [BitVec.add_sub_cancel]; exact h.apart1.excludes h.frame h.span1)")
    if not any(b.writable for b in spec.buffers):
        terms.append("(h.apart0.excludes h.frame h.span0)")
    elif spec.loops:
        terms.append(f"""((h.apart0.suffix (off := {off}) (size := {spec.frame}) h.frame (by decide)).flip.excludes
        h.span0 (h.frame.subspan {off} (by decide) rfl (d := 16) (by decide) (by decide)))""")
    elif off:
        terms.append("(by rw [BitVec.add_sub_cancel]; exact h.apart0.flip.excludes h.span0 h.frame)")
    else:
        terms.append("(h.apart0.flip.excludes h.span0 h.frame)")
    return "\n    ".join(terms)


def _body(chain, names):
    plan = chain[0]
    spec = plan.spec
    _, _, vals, _, _, resolve = field_terms(spec, plan.depth, env="E")
    extra = "IsZeroState," if not any(b.writable for b in spec.buffers) else ""
    return field_input(spec, plan.depth, live=True) + f"""
private theorem chainBody (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (h : Ready E P z s₀) (clear : Live.Clear z.lr) ({' '.join(vals)} : Limbs4) :
    Contract (stopAt E z.lr) (Live.loc 0) (Live.loc {plan.returns[0]})
      ({resolve(spec.pre)}) ({resolve(spec.post)}) := by
  refine Contract.conseq ?_ (""" + linked_arguments(plan, chain, names) + """) ?_
  all_goals
    intro t orig
    first
    | simpa only [""" + extra + """SqrState,SqrNFrontState,SqrNTailState,stackStop,writeStop,outStop,normStop] using orig
    | cases orig
      constructor <;> first
        | assumption
        | apply stackStop.mpr; assumption
        | apply (stackStop (lr := z.lr)).mp; assumption
        | apply writeStop.mpr; assumption
        | apply (writeStop (lr := z.lr)).mp; assumption
"""


def _walk(chain, names, rows, *, raw=False):
    plan, name = chain[0], names[0]
    end, = plan.returns
    text = f"""
  let bodyPlan := omitPC plan (Live.loc {end})
  have localRows : ∀ i < {end}, bodyPlan (Live.loc i) = some ({name}.operands i,8) := by
    intro i hi
    have sep : Live.loc i ≠ Live.loc {end} :=
      (by by_distance : ∀ j : Fin {end}, Live.loc j.val ≠ Live.loc {end}) ⟨i,hi⟩
    exact (omitPC_away plan sep).trans (rows i (Nat.lt_trans hi (by decide)))
"""
    if not plan.calls:
        return text + f"""  obtain ⟨v,run,cur,post,log⟩ := LiveLeaf.leafExact (z := z)
    (base {name}.listing) good det (Live.code code) localRows s₀ start h
"""
    pc, _ = plan.calls[0]
    c = names[1]
    for n in names[1:]:
        text += f"""  have sub{n} : Standalone.{n}.Placed bodyPlan := by
    intro i hi
    have sep := separateText Standalone.{n}.Live.low Live.low (Shared.textApart {n}.listing _ (by decide +kernel))
      {end} (by decide) i hi
    exact (omitPC_away plan sep).trans (rows{n} i hi)
"""
    text += f"""  have resume : pc_{pc} + 4#64 = Live.loc {pc+1} := by
    unfold pc_{pc} Live.loc Live.origin
    rw [BitVec.add_assoc]
    rfl
  have childClear : Standalone.{c}.Live.Clear (pc_{pc} + 4#64) := by
    rw [resume]
    exact Live.childClear_{c} {pc+1} (by decide)
  have resumeLow : (pc_{pc} + 4#64).toNat < 2^55 := by
    rw [resume]
    by_address
"""
    use = " ".join(f"sub{n}" for n in names[1:])
    call = f"""Standalone.{c}.chainReturn k good det code ready childClear resumeLow
      ⟨_,code _ _ continuation_{pc}⟩ {use} bp atV"""
    if plan.spec.loops:
        return text + f"""  obtain ⟨v,run,cur,post,log⟩ := counted good det code h localRows (by
    intro x y ready bp atV
    have back := {call.replace(chr(10), chr(10)+'  ')}
    exact back) start
"""
    slot = saved_offset(plan, rows)
    outside = (f"exact (Apart.suffix (off := {slot}) (size := 16) h.apart0 h.frame (by decide)).flip"
               if any(b.writable for b in plan.spec.buffers) else
               f"simpa only [child_{pc},BitVec.add_zero] using (Apart.slot (m := 16) (b := 32) h.frame {slot} (by decide) (by decide))")
    vals = [f"{part}_{i}" for i in range(pc) if rows[i].tag == "ldp" for part in ("lo","hi")]
    bind = " ".join(vals)
    return text + f"""  obtain ⟨{''.join(x+',' for x in vals)}u',front,atU,snap,first,fill,saved{",kept,same" if raw else ""}⟩ :=
    LiveChain.prefix0 h (base {name}.listing) good det (Live.code code) start
      (plan := bodyPlan) (fun i hi => localRows i (Nat.lt_trans hi (by decide)))
  obtain ⟨v',jump,atV,bp,link⟩ := Recorded.stepBl (P := P) good det
    (code.bl bl_{pc}) atU (localRows {pc} (by decide)) (by decide)
  have ready := blockBind_{pc} (pc := pc_{pc}) h (base {name}.listing) {bind} u' v' atU snap bp jump
  obtain ⟨t,r,back,result,childLog⟩ := {call}
  change At E (pc_{pc} + 4#64) t at back
  rw [resume] at back
  have later : LiveChain.Tail P z s₀ t := by
    refine ⟨result.mem,result.sp.trans (bp.sp.symm.trans ready.sp),?_⟩
    have here : SpanAt P (z.stack + {slot}#64) 16 8 :=
      h.frame.subspan {slot} (by decide) rfl (by decide) (by decide)
    apply SavedPair.resume saved snap result here ready.span0 ready.frame
    · {outside}
    · exact Apart.slot h.frame {slot} (by decide) (by decide)
  obtain ⟨v,lastRun,cur,post,lastLog⟩ := LiveChain.tail good det code {"(before := t) " if raw else ""}h localRows t back {"⟨rfl,later⟩" if raw else "later"}
  have run := ((front.append jump).append r).append lastRun
  have log := ((first.append link).append childLog).append lastLog
"""


def emit_field_chain(plan, plans, rows, *, raw=False, internal=False):
    chain = descent(plan, plans)
    spec, end = plan.spec, plan.returns[0]
    names = [_camel_name(p.spec.symbol) for p in chain]
    name = names[0]
    ns = f"{program().card}.Standalone.{name}"
    bufs, _, vals, off, _, resolve = field_terms(spec, plan.depth, env="E")
    readonly = len(bufs) == 1 and bufs[0].mode == "r"
    if readonly:
        require(len(chain) == 2 and chain[1].depth == 0 and not spec.loops and
                not off and saved_offset(plan, rows) >= 32, "expected scratch below the saved pair")
    dst = "z.stack" if readonly else "z.p0"
    require([b.reg for b in bufs] == list(range(len(bufs))) and (readonly or bufs[0].mode == "rw") and
            all(b.mode == "r" for b in bufs[1:]) and
            all(b.size == 32 and b.align == 8 and b.active == "True" for b in bufs),
            "expected aligned field buffers")
    if raw:
        require(len(chain) == 2 and chain[1].depth == 0 and not spec.loops
                and plan.depth == spec.frame == 16 and len(bufs) == 3,
                "expected pair-framed binary caller of a stackless leaf")
    require(not internal or raw, "existing internal placement requires raw frame")
    imports = [ns+"Live", f"{program().card}.RecordedReturn", f"{program().kernel}.FE.Link"]
    if internal:
        imports.append(ns+"Internal")
    if plan.calls:
        imports += [ns+f"Bind{plan.calls[0][0]}", ns+("LiveCounted" if spec.loops else "LiveFrame"),
                    f"{program().card}.Standalone.{names[1]}Chain"]
    else:
        imports += [ns+"Internal"]
    text = lean_header().replace(f"{program().card}.WindowFacts", "\npublic import ".join(imports)) + f"""
namespace {ns}
open CertiFFI.Card.Entry CertiFFI.Math.Limbs4 FE OSWitness.Linux
open CertiFFI.Card.Rules.Release.Export KitMem IsaWitness.Std.Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

variable {{E : Env}} {{P : VA → Prop}} {{z : Args}} {{s₀ : State}} {{plan : AccessPlan}}
"""
    if not spec.loops:
        text += f"""
def bodyCost (_z : Args) : Nat := {_cost(chain)-1}
"""
        if plan.calls and not internal:
            text += f"""
abbrev Placed (plan : AccessPlan) := ∀ i < {name}.count,
    plan (Live.loc i) = some ({name}.operands i,8)
"""
    if plan.calls and not raw:
        text += _body(chain, names)
    params = """{u : State} {imm : BitVec 26}
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (h : Ready E P z s₀) (clear : Live.Clear z.lr)
    (low : z.lr.toNat < 2^55) (cont : ∃ w, E.code z.lr w) (rows : Placed plan)"""
    params += "".join(f"\n    (rows{n} : Standalone.{n}.Placed plan)" for n in names[1:])
    params += "\n    (bl : BlPost u s₀ imm) (start : At E (Live.loc 0) s₀)"
    if raw:
        return text + f"""
/-- Preserve the caller frame using only the recorded stores and the child frame. -/
theorem chainReturn {params} :
    ∃ t, Run E (bodyCost z+1) s₀ t ∧ At E z.lr t ∧
      Returns E P {dst} z.stack {plan.depth} u t ∧ Recorded plan E P (bodyCost z+1) s₀ t := by
{_walk(chain, names, rows, raw=True)}  have site : RetSite E (Live.loc {end}) z.lr := ⟨Live.lookup code {end} (by decide),cont,low⟩
  obtain ⟨mem,lr,sp,fp,regs,frame⟩ := post
  obtain ⟨w,last,out,rp,tail⟩ := Recorded.stepRet (P := P) good det site cur lr
    (show plan (Live.loc {end}) = some (.ret retX30Fields,8) from rows {end} (by decide))
  refine ⟨w,run.append last,out,Returns.ofRet bl rp last mem sp ?_ ?_,(log.extend ?_).append tail⟩
  · intro i hi ge
    by_cases h30 : i = 30
    · subst i; exact lr.trans h.lr.symm
    by_cases h29 : i = 29
    · subst i; exact fp
    exact (regs i (by omega) ge).trans
      ((result.callee i (by omega) ge).trans (kept i (by omega) ge))
  · intro q low dst stk
    exact (frame q low).trans ((result.frame q low dst (by rintro ⟨j,hj,_⟩; omega)).trans
      (same q low dst stk))
  · intro a r hit
    unfold bodyPlan omitPC at hit
    split at hit
    · cases hit
    exact hit

end {ns}
end
"""
    pre, post = resolve(spec.pre), resolve(spec.post)
    input_fn = "chainInput" if plan.calls else "fieldInput"
    body = "chainBody good det code h clear" if plan.calls else "liveBody good det code h clear"
    if not plan.calls:
        projections = """(fun _ q => q.1.sp) (fun _ q => q.1.callee) (by
      intro b q addr hq away _
      apply q.1.memFrame addr _ away
      rw [BitVec.getLsbD]
      simp [Nat.testBit_lt_two_pow (show addr.toNat < 2^55 from hq)])"""
    elif readonly:
        projections = """(fun _ q => q.2.1.trans h.sp.symm) (fun _ q => q.2.2.1) (by
      intro b q addr hq _ away
      apply q.2.2.2.2 addr _ away
      rw [BitVec.getLsbD]
      simp [Nat.testBit_lt_two_pow (show addr.toNat < 2^55 from hq)])"""
    elif not off:
        projections = """(fun _ q => q.sp.trans h.sp.symm) (fun _ q => q.callee) (fun _ q => q.memFrame)"""
    else:
        frame = "q" + ".2" * (5 if spec.loops else 6)
        projections = f"""(by intro b q; rw [q.1,h.sp,BitVec.add_assoc]; rfl)
    (fun _ q => q.2.1) (by
      intro b q addr hq away stack
      apply {frame} addr hq away
      rwa [BitVec.add_sub_cancel])"""
    return text + f"""
theorem chainResult {params} :
    ∃ {' '.join(vals)} mid t, ({pre}) s₀ ∧ Run E (bodyCost z) s₀ mid ∧ At E (Live.loc {end}) mid ∧
      ({post}) mid ∧ Run E 1 mid t ∧ At E z.lr t ∧
      Returns E P {dst} z.stack {plan.depth} u t ∧ Recorded plan E P (bodyCost z+1) s₀ t := by
  obtain ⟨{','.join(vals)},input⟩ := h.{input_fn}
{_walk(chain, names, rows)}  have site : RetSite E (Live.loc {end}) z.lr := ⟨Live.lookup code {end} (by decide),cont,low⟩
  obtain ⟨b',t,r',atB,out,last,back',ret,recLog⟩ := fieldReturnAt
    (d := {dst}) (p := z.stack) (n := {plan.depth}) (m := bodyCost z)
    k good det site (clear.here 0 (by decide)) (clear.here {end} (by decide))
    (show plan (Live.loc {end}) = some (.ret retX30Fields,8) from rows {end} (by decide))
    bl start ⟨v,run,cur,post,log⟩ ({body} {' '.join(vals)}) input
    {projections}
  exact ⟨{','.join(vals)},b',t,input,r',atB,out,last,back',ret,recLog⟩

theorem chainReturn {params} :
    ∃ t, Run E (bodyCost z+1) s₀ t ∧ At E z.lr t ∧
      Returns E P {dst} z.stack {plan.depth} u t ∧ Recorded plan E P (bodyCost z+1) s₀ t := by
  obtain ⟨{''.join('_,' for _ in vals)}_,t,_,r,_,_,last,out,ret,log⟩ :=
    chainResult k good det code h clear low cont rows {' '.join('rows'+n for n in names[1:])} bl start
  exact ⟨t,r.append last,out,ret,log⟩

end {ns}
end
"""
