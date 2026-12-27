# SPDX-License-Identifier: Apache-2.0
"""Compose straight calls with one allocation and preserved argument registers."""
from .program import program
from .function_binding import split_stack, forwarded_scalar, pointer_proofs
from .function_entry import lean_header, _camel_name, active, pointers, require, scalar_source


def saved_arguments(spec, rows, first, *, shift=None, split=None):
    """Only accept moves from original arguments and proved untouched sources."""
    args = {b.reg: f"p{b.reg}" for b in active(spec) if b.reg is not None and b.active == "True"}
    args.update({x.reg: f"x{x.reg}" for x in spec.scalars if x.bits == 64})
    saved = {}
    for i, row in enumerate(rows[:first]):
        f = row.fields
        if row.tag in ("stp", "stpPre", "strU"):
            continue
        if row.tag == "ldp":
            for dst in (f[2], f[4]):
                args.pop(dst, None)
                saved.pop(dst, None)
            continue
        require(row.tag in ("addImm", "subImm", "orr"), "unsupported save prefix")
        dst = row.word & 31
        saved.pop(dst, None)
        if (row.tag == "orr" and f[:2] == (1, 0) and f[3:5] == (0, 31)
                and 19 <= dst < 30 and f[2] in args):
            saved[dst] = (i, args[f[2]])
        if (shift is not None and row.tag == "addImm" and f[0] == 1 and f[2] == 31
                and f[4] == 0 and 19 <= dst < 30):
            origin = split[1] if split and i < split[0] else shift
            saved[dst] = (i, f"stack + {origin + f[3]}#64")
        args.pop(dst, None)
    require(saved or shift is not None, "no saved arguments")
    return saved


def _bindings(plan, child, block, rows, saved, *, extended=None, site=False):
    required = []
    pc = block.end
    pointer_proofs(plan.spec, child.spec, rows, pc, plan.depth, block,
                   pointers(plan.spec, rows, pc, plan.depth), required=required)
    for scalar in child.spec.scalars:
        val = scalar_source(rows, pc, scalar.reg, scalar.bits, plan.spec)
        if site and val is None and scalar.domain == "True":
            continue  # blockBind supplies the scalar directly from the reached snapshot.
        if val and "#" in val:
            continue  # blockBind proves the MOVZ literal from this block.
        require(scalar.bits == 64 and val and val.startswith("a.x"), "expected forwarded word")
        forwarded_scalar(rows, block, scalar, val, required=required)
    proofs = []
    for reg, value in required:
        require(reg in saved and "a." + saved[reg][1] == value, "unsaved argument")
        live = "(forget live)" if extended and reg != extended.reg else "live"
        proof = f"reg{reg} {live}"
        if value.startswith("a.x"):
            proof = f"by simpa using {proof}"
        proofs.append(f"({proof})")
    return " ".join(proofs)


def _pair_args(rows, first):
    return [f"{part}_{i}" for i in range(first) if rows[i].tag == "ldp" for part in ("lo", "hi")]


def _anchor_code(plan, rows, first, saved, *, shared=False):
    params = " ".join(_pair_args(rows, first))
    binders = f" ({params} : VA)" if params else ""
    actuals = f" {params}" if params else ""
    cases = ""
    for reg, (_, ref) in saved.items():
        val = f"(a.{ref})" if " " in ref else f"a.{ref}"
        cases += f"  if i = {reg} then some {val} else\n"
    text = f"""
def anchors (a : Args) (i : Nat) : Option VA :=
{cases}  none

abbrev Held (P : VA → Prop) (a : Args) (s₀ s : State) :=
  Persistent.Live P a s₀ (anchors a) s
"""
    for reg, (_, ref) in saved.items():
        text += f"""
theorem reg{reg} {{s : State}} (l : Held P a s₀ s) : s.regs.gpr[{reg}] = a.{ref} :=
  l.regs {reg} (by decide) (by decide) _ rfl
"""
    text += f"""
{"" if shared else "private "}theorem initRegs (h : Ready E P a s₀) (b : VA){binders} :
    ∀ i (hi : i < 30), 19 ≤ i → ∀ x, anchors a i = some x →
    (block0_out b s₀.regs.gpr s₀.regs.SP_EL0 none
      (el0ReadByte? (seeReset s₀)){actuals}).g[i]'(by omega) = x := by
  intro i hi lo x hx
"""
    for reg, (pc, ref) in saved.items():
        text += f"""  by_cases same : i = {reg}
  · subst i
    have eq : a.{ref} = x := Option.some.inj hx
    rw [← eq]
    simp only [block0_out]
"""
        source = rows[pc].fields[2]
        stack = ref.startswith("stack + ")
        for i in reversed(range(first)):
            row = rows[i]
            if row.tag.startswith("st") or (row.tag in ("addImm", "subImm") and row.fields[1] == 31):
                continue
            text += f"    unfold b0_g_{i+1}\n"
            if i == pc:
                if stack:
                    text += "    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), addImm_sp_val]\n"
                    break  # SP is independent of earlier GPR writes.
                else:
                    text += "    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val _ _ _ (by decide)]\n"
            else:
                text += "    rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]\n" * (2 if row.tag == "ldp" else 1)
        if stack and rows[0].tag == "stpPre":
            split = split_stack(rows, plan.blocks[0], plan.depth, plan.spec.frame)
            require(split and pc < split[0], "expected anchor before local allocation")
            text += "    simp only [b0_sp_1,h.sp,BitVec.add_assoc]\n    rfl\n"
        elif stack:
            text += f"""    simp only [b0_sp_1,subImm_sp_val,h.sp]
    change a.stack + {plan.depth}#64 - {rows[0].fields[3]}#64 + {rows[pc].fields[3]}#64 = _
    bv_omega
"""
        elif ref.startswith("x"):
            text += f"    simpa using h.scalar{source}\n"
        else:
            text += f"    exact h.reg{source}\n"
    text += "  simp_all [anchors]\n"
    return text


def _prelude(plan, rows, saved, *, shared=False):
    name = _camel_name(plan.spec.symbol)
    first = plan.calls[0][0]
    end, = plan.returns
    if saved:
        text = _anchor_code(plan, rows, first, saved, shared=shared)
    else:
        text = """
def anchors (_a : Args) (_i : Nat) : Option VA := none
abbrev Held (P : VA → Prop) (a : Args) (s₀ s : State) :=
  Persistent.Live P a s₀ (anchors a) s
"""

    text += f"""
abbrev Placed (plan : AccessPlan) := ∀ i < {end}, plan (Live.loc i) = some ({name}.operands i,8)

{"" if shared else "private "}theorem nextLow (j : Nat) (hj : j < {name}.count) :
    (Live.loc j).toNat < 2^55 := by
  have bound := Live.low
  unfold Live.loc
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega
"""
    return text


def law_open():
    namespaces = program().law_opens
    require(namespaces, "missing law namespaces")
    return "open " + " ".join(namespaces) + "\n"


LAW_ARGS = " [FL : FieldLaw Fp] (compat : FpCompat FL) (fermat : FermatP)"


def _site_return(plan, child, rows, pc, saved, passed, extended, law):
    from .function_lookahead import emit_lookahead
    c = _camel_name(child.spec.symbol)
    row = rows[pc+1]
    extra, _, _ = emit_lookahead(row, depth=child.depth, parent=plan, rows=rows, pc=pc)
    live = ""
    if extra:
        rn = row.fields[3] if row.tag == "ldp" else row.fields[2]
        if rn == 31:
            live = " h (bp.sp.trans before.sp)"
        else:
            require(rn in saved, "unheld lookahead register")
            anchor = "(forget before)" if extended and extended.reg != rn else "before"
            live = f" h (by rw [bp.gpr, Vector.getElem_set_ne (by decide), reg{rn} {anchor}] <;> decide)"
    args = " compat fermat" if law else ""
    return f"""  obtain ⟨m,t,childRun,back,ret,childLog⟩ :=
    Incoming.{c}.chainReturn_{pc}{args} k good det code (by exact rfl) ready{live}
      {passed} bp atV
"""


def _step(plan, child, block, rows, saved, *, chain=None, fields=None, variable_cost=False,
          late=None, site=False, law=False, isolated=False):
    name = _camel_name(plan.spec.symbol)
    c = _camel_name(child.spec.symbol)
    start, pc, k = block.start, block.end, block.idx
    n = pc - start
    who = "r" if k else "s₀"
    was = late if late and late.pc < start else None
    now = late if late and late.pc < pc else None
    held = "Extended" if now else "Held"
    prior = "Extended" if was else "Held"
    if was:
        saved = was.extend(saved)
    prev = f" {{r : State}} (live : {prior} P a s₀ r)" if k else ""
    snaps = f"b {who}.regs.gpr {who}.regs.SP_EL0 none (el0ReadByte? (seeReset {who}))"
    bind = _bindings(plan, child, block, rows, saved, extended=was, site=site)
    targets = f"(target : Standalone.{c}.Placed plan)"
    result, rule, passed = "m,", "LiveLeaf.internalReturn" if isolated else "internalReturn", "target"
    if chain is not None:
        targets = "\n    ".join(f"(rows{n} : Standalone.{n}.Placed plan)" for n in chain)
        result, rule = ("m," if variable_cost else ""), "chainReturn"
        passed = " ".join("rows"+n for n in chain)
    shift = plan.depth - plan.spec.frame
    text = f"""
theorem step{pc}{LAW_ARGS if law else ""} (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code)
    (code : LinkedCode E) (h : Ready E P a s₀) (rows : Placed plan)
    {targets}{prev}
    (start : At E (Live.loc {start}) {who}) :
    ∃ m t, Run E m {who} t ∧ At E (Live.loc {pc+1}) t ∧ {held} P a s₀ t ∧
      Recorded plan E P m {who} t := by
  let b := base {name}.listing
"""
    if k == 0 and chain and split_stack(rows, block, plan.depth, plan.spec.frame):
        text += """  obtain ⟨u,run,cur,snap,log,before⟩ :=
    initialized good det code h rows start
"""
    elif k == 0:
        allocated = rows[0].tag == "subImm" and rows[0].fields == (1, 31, 31, plan.spec.frame, 0)
        require((allocated and (chain is not None or not shift)) or (rows[0].tag == "stpPre" and not shift),
                "expected single frame allocation")
        vals = _pair_args(rows, pc)
        if vals:
            require(not bind, "loaded prefix cannot require forwarded arguments")
            bind = " ".join(vals)
            snaps += " " + bind
        pair = bool(vals and not allocated)
        if pair:
            require(not saved and plan.spec.frame == 16 and rows[0].fields[2:] == (30,31,29),
                    "loaded pre-index prefix requires a single FP/LR slot")
        extra = "".join(v + "," for v in vals)
        witness = ",pair" if pair else ""
        text += f"""  obtain ⟨{extra}u,run,cur,snap,log,fill{witness}⟩ := prefix0 h b good det (Live.code code) start
    (plan := plan) (fun i hi => rows i (by omega))
  have stack : (block0_out {snaps}).sp = a.stack + {shift}#64 := by
"""
        if shift:
            text += f"""    simp only [block0_out,b0_sp_1,subImm_sp_val,h.sp]
    change a.stack + {plan.depth}#64 - {plan.spec.frame}#64 = _
    bv_omega
"""
        elif allocated:
            text += f"""    simp only [block0_out,b0_sp_1,subImm_sp_val,h.sp]
    change a.stack + {plan.depth}#64 - {plan.depth}#64 = _
    rw [BitVec.add_sub_cancel, BitVec.add_zero]
"""
        else:
            text += "    simp only [block0_out,b0_sp_1,h.sp,BitVec.add_assoc]\n    rfl\n"
        if pair:
            text += f"""  have saved : Spills.Saved (block0_out {snaps}).V (a.stack + 0#64) s₀.regs.gpr := by
    constructor
    rw [BitVec.add_zero, h.lr]
    exact pair
"""
        elif shift:
            text += f"""  have saved := Spills.save (P := P) {snaps} (a.stack + {shift}#64)
    (by rw [h.sp]; change a.stack + {plan.depth}#64 - {plan.spec.frame}#64 = _; bv_omega)
    (h.frame.subspan {shift} (by decide) rfl (by decide) (by decide))
"""
        else:
            text += f"""  have saved := Spills.save (P := P) {snaps} (a.stack + 0#64)
    (by rw [h.sp, BitVec.add_sub_cancel, BitVec.add_zero])
    (by simpa using h.frame)
"""
        anchors = " ".join(["initRegs h b", *vals]) if saved else "fun _ _ _ _ hx => nomatch hx"
        text += f"""  have before : Held P a s₀ u := Persistent.Live.ofSnapshot h h.memory (.refl _) snap
    fill stack saved ({anchors})
"""
    elif any(row.tag.startswith(("ld","st")) for row in rows[start:pc]):
        from .function_resume import resume_block
        require(fields is not None, "missing resumed memory schedule")
        require(was == now, "new stack anchor in memory block")
        prefix, loads = resume_block(plan, block, rows, saved, fields, extended=bool(now))
        text += prefix
        bind = f"r live.walk live.mem live.sp {loads} {bind}"
    else:
        from .function_resume import _preserve
        require(n > 0, "empty resumption")
        text += f"""  obtain ⟨u,run,cur,out,log⟩ := seg{k}Body E good det r r {snaps}
    (Live.code code) ⟨trivial⟩ start ⟨.refl _,rfl,rfl,True.intro,fun _ _ => rfl⟩
    plan (fun _ => 8) (fun j hj => rows _ (by omega)) (fun _ _ => by decide) P
  have snap : atSnap r (block{k}_out {snaps}) u := out
  have before : {held} P a s₀ u := by
    refine Persistent.Live.ofSnapshot h live.mem live.walk snap live.mem.present live.sp live.saved ?_
    intro i hi lo x hx
    simp only [block{k}_out]
"""
        if now and not was:
            text += now.establish(block, rows, saved)
        text += _preserve(rows, start, pc, k, saved)
        text += "    exact live.regs i hi lo x hx\n"
        bind = f"r live.walk live.mem live.sp {bind}"
    projection = "frame" if any(b.writable for b in child.spec.buffers) else "stackFrame"
    text += f"""  obtain ⟨v,jump,atV,bp,link⟩ := Recorded.stepBl (P := P) good det
    (code.bl bl_{pc}) cur (rows {pc} (by decide)) (by decide)
  have ready := blockBind_{pc} (pc := pc_{pc}) h b {bind} u v cur snap bp jump
  have resume : pc_{pc} + 4#64 = Live.loc {pc+1} := by
    unfold pc_{pc} Live.loc Live.origin
    rw [BitVec.add_assoc]
    rfl
"""
    if site:
        text += _site_return(plan, child, rows, pc, saved, passed, now, law)
    else:
        text += f"""  have clear : Standalone.{c}.Live.Clear (pc_{pc} + 4#64) := by
    rw [resume]
    exact Live.childClear_{c} {pc+1} (by decide)
  obtain ⟨{result}t,childRun,back,ret,childLog⟩ :=
    Standalone.{c}.{rule} k good det code ready clear
      (show (pc_{pc} + 4#64).toNat < 2^55 by rw [resume]; exact nextLow _ (by decide))
      ⟨_,code _ _ continuation_{pc}⟩ {passed} bp atV
"""
    return text + f"""  change At E (pc_{pc} + 4#64) t at back
  rw [resume] at back
  have resumed : {held} P a s₀ t := by
    refine Persistent.resume_{pc} h before (jump.append childRun) ret.mem ret.sp ret.callee ?_
    simpa only [child_{pc},BitVec.add_zero] using ret.{projection}
  exact ⟨_,t,(run.append jump).append childRun,back,resumed,(log.append link).append childLog⟩
"""


def _sequence_header(ns, name, modules):
    header = lean_header().replace(f"public import {program().card}.WindowFacts",
                            "\n".join("public import "+m for m in modules))
    return header + f"""
namespace {ns}.Sequence
open {name}Blocks {name}Records EC IsaWitness.Std.Translate
open CertiFFI.Card.Entry CertiFFI.Card.Rules.Release.Export KitMem SvebM1b OSWitness.Linux
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
variable {{E : Env}} {{P : VA → Prop}} {{plan : AccessPlan}} {{a : Args}} {{s₀ : State}}
"""


def emit_sequence(plan, plans, rows, *, isolated_leaves=()):
    """Expose the reached state after all BLs, for a generic epilogue builder."""
    require(plan.calls and not plan.spec.loops and len(plan.returns) == 1, "expected straight calls")
    name = _camel_name(plan.spec.symbol)
    first = plan.calls[0][0]
    blocks = [b for b in plan.blocks if b.end <= plan.calls[-1][0]]
    require([b.end for b in blocks] == [pc for pc,_ in plan.calls] and blocks[0].start == 0 and
            all(b.start == prev.end+1 for prev,b in zip(blocks,blocks[1:])), "nonlinear call schedule")
    saved = saved_arguments(plan.spec, rows, first) if len(plan.calls) > 1 or rows[0].tag == "subImm" else {}
    ns = f"{program().card}.Standalone.{name}"
    modules = [ns+"Live", ns+"Prologue", ns+"Persistent"]
    children = list(dict.fromkeys(s for _, s in plan.calls))
    modules += [f"{program().card}.Standalone.{_camel_name(c)}Internal" for c in children]
    modules += [ns+f"Bind{pc}" for pc, _ in plan.calls]
    modules += [f"{program().gen}.{name}Record{b.idx}" for b in blocks[1:]]
    text = _sequence_header(ns, name, modules)
    text += _prelude(plan, rows, saved)
    for b, (_, child) in zip(blocks, plan.calls):
        text += _step(plan, plans[child], b, rows, saved, isolated=child in isolated_leaves)
    args = "".join(f"\n    (rows{_camel_name(s)} : Standalone.{_camel_name(s)}.Placed plan)" for s in children)
    text += f"""
theorem throughCalls (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code)
    (code : LinkedCode E) (h : Ready E P a s₀) (rows : Placed plan){args}
    (start : At E (Live.loc 0) s₀) :
    ∃ m t, Run E m s₀ t ∧ At E (Live.loc {plan.calls[-1][0]+1}) t ∧
      Held P a s₀ t ∧ Recorded plan E P m s₀ t := by
"""
    prev = "start"
    run, log = "", ""
    for pc, c in plan.calls:
        text += f"""  obtain ⟨_,t{pc},run{pc},at{pc},live{pc},log{pc}⟩ :=
    step{pc} k good det code h rows rows{_camel_name(c)} {prev}
"""
        prev = f"live{pc} at{pc}"
        run = f"({run}.append run{pc})" if run else f"run{pc}"
        log = f"({log}.append log{pc})" if log else f"log{pc}"
    return text + f"  exact ⟨_,_,{run},at{pc},live{pc},{log}⟩\nend {ns}.Sequence\nend\n"


def emit_prologue(plan, rows, fields, *, save_pair=False, raw=False):
    from .function_leaf import Leaf
    from .function_prefix import emit_prefix

    class Prefix(Leaf):
        def finish(self, text, name, end):
            before, after = text.split("theorem prefix0 ", 1)
            return before + "".join(self.decls) + "theorem prefix0 " + after

    b = plan.blocks[0]
    params = fields[0][1]
    require(b.start == b.idx == 0 and (not params or len(plan.calls) == 1 or rows[0].tag == "subImm"),
            "unsupported loaded prologue")
    require(not params or all(n.startswith(("lo_", "hi_")) for n, _ in params), "expected pair loads")
    # A separately allocated frame uses Spills.save for all slots together.
    keep = save_pair or (bool(params) and (bool(plan.spec.loops) or rows[0].tag != "subImm"))
    return emit_prefix(plan, rows, b, fields, leaf=Prefix(rows, b.end, params), keep_pair=keep, raw=raw)
