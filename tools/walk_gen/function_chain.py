# SPDX-License-Identifier: Apache-2.0
"""Group consecutive recorded calls while retaining the original live frame."""
from .program import program
from .encodings import require
from .function_binding import split_stack
from .function_anchor import discover
from .function_sequence import law_open, LAW_ARGS
from .function_entry import _camel_name
from .function_sequence import _prelude, _sequence_header, _step, emit_prologue, saved_arguments


def chain_children(plan, plans):
    """Placement argument order for a caller and its epilogue, excluding itself."""
    seen, stack = {}, set()

    def visit(p):
        stack.add(p.spec.symbol)
        for _, symbol in p.calls:
            require(symbol not in stack, f"recursive call to {symbol}")
            if symbol not in seen:
                require(symbol in plans and plans[symbol].spec.symbol == symbol,
                        f"missing child plan for {symbol}")
                seen[symbol] = None
                visit(plans[symbol])
        stack.remove(p.spec.symbol)

    visit(plan)
    return tuple(seen)


def _compose(label, start, parts, names, *, late=None, laws=frozenset(), final=False):
    """Thread a reached state and its live witnesses through adjacent intervals."""
    who = "r" if start else "s₀"
    prior = "Extended" if late and late.pc < start else "Held"
    live = f" {{r : State}} (live : {prior} P a s₀ r)" if start else ""
    held = "Extended" if late and late.pc < parts[-1][1] and not final else "Held"
    binders = LAW_ARGS if laws.intersection(names) else ""
    args = "".join(f"\n    (rows{n} : Standalone.{n}.Placed plan)" for n in names)
    text = f"""
theorem {label}{binders} (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code)
    (code : LinkedCode E) (h : Ready E P a s₀) (rows : Placed plan){args}{live}
    (start : At E (Live.loc {start}) {who}) :
    ∃ m t, Run E m {who} t ∧ At E (Live.loc {parts[-1][1]+1}) t ∧
      {held} P a s₀ t ∧ Recorded plan E P m {who} t := by
"""
    prev = "live start" if start else "start"
    run = log = ""
    for theorem, pc, targets in parts:
        passed = " ".join("rows"+n for n in targets)
        params = " compat fermat" if laws.intersection(targets) else ""
        text += f"""  obtain ⟨_,t{pc},run{pc},at{pc},live{pc},log{pc}⟩ :=
    {theorem}{params} k good det code h rows {passed} {prev}
"""
        prev = f"live{pc} at{pc}"
        run = f"({run}.append run{pc})" if run else f"run{pc}"
        log = f"({log}.append log{pc})" if log else f"log{pc}"
    post = f"(forget live{pc})" if late and final else f"live{pc}"
    return text + f"  exact ⟨_,_,{run},at{pc},{post},{log}⟩\n"


def _check_schedule(plan, rows, group_size):
    require(group_size > 0, "expected positive group size")
    require(plan.calls and not plan.spec.loops and plan.returns == (len(rows)-1,)
            and rows[-1].tag == "ret", "expected straight caller with one final return")
    ends = [pc for pc, _ in plan.calls]
    require([i for i, row in enumerate(rows) if row.tag == "bl"] == ends
            and len(plan.blocks) == len(ends)+1, "incomplete call schedule")
    start = 0
    for i, (b, end) in enumerate(zip(plan.blocks, [*ends, plan.returns[0]])):
        require((b.idx, b.start, b.end, b.kind) == (i, start, end, "fall")
                and start < end, "nonlinear call schedule")
        start = end+1
    split = split_stack(rows, plan.blocks[0], plan.depth, plan.spec.frame)
    require(0 < plan.spec.frame <= plan.depth and (split or (rows[0].tag == "subImm"
            and rows[0].fields == (1, 31, 31, plan.spec.frame, 0))),
            "expected single frame allocation or matched split")


def split_initialization(plan, rows, fields):
    """Record both allocations but address spills relative to the first."""
    _check_schedule(plan, rows, 1)
    split = split_stack(rows, plan.blocks[0], plan.depth, plan.spec.frame)
    require(split and not fields[0][1], "expected split frame without prefix loads")
    idx, anchor = split
    own = plan.depth - plan.spec.frame
    name = _camel_name(plan.spec.symbol)
    ns = f"{program().card}.Standalone.{name}"
    pc = plan.calls[0][0]
    fixed = saved_arguments(plan.spec, rows, pc, shift=own, split=split)
    args = f"(base {name}.listing) s₀.regs.gpr s₀.regs.SP_EL0 none (el0ReadByte? (seeReset s₀))"
    text = _sequence_header(ns, name, [ns+"Prologue", ns+"Live", ns+"Persistent"])
    text += _prelude(plan, rows, fixed, shared=True)
    text += f"""
theorem initialized (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (h : Ready E P a s₀) (rows : Placed plan) (start : At E (Live.loc 0) s₀) :
    ∃ u, Run E {pc} s₀ u ∧ At E (Live.loc {pc}) u ∧
      atSnap s₀ (block0_out {args}) u ∧ Recorded plan E P {pc} s₀ u ∧ Held P a s₀ u := by
  obtain ⟨u,run,cur,snap,log,fill⟩ :=
    prefix0 h (base {name}.listing) good det (Live.code code) start
      (plan := plan) (fun i hi => rows i (by omega))
  have initial : b0_sp_1 {args} = a.stack + {anchor}#64 := by
    simp only [b0_sp_1,h.sp,BitVec.add_assoc]
    rfl
  have stack : (block0_out {args}).sp = a.stack + {own}#64 := by
    simp only [block0_out,b0_sp_{idx+1},subImm_sp_val,initial]
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have saved := Spills.save (P := P) {args} (a.stack + {own}#64)
    (by rw [h.sp]; bv_omega)
    (h.frame.subspan {own} (by decide) rfl (by decide) (by decide))
  exact ⟨u,run,cur,snap,log,Persistent.Live.ofSnapshot h h.memory (.refl _) snap
    fill stack saved (initRegs h (base {name}.listing))⟩

end {ns}.Sequence
end
"""
    return {"Prologue": emit_prologue(plan, rows, fields), "Initial": text}


def emit_chain(plan, plans, rows, fields, *, group_size=6, variable_cost=(), point_sites=(), field_sites=()):
    """Emit independently checkable groups and the standard epilogue interface."""
    _check_schedule(plan, rows, group_size)
    name = _camel_name(plan.spec.symbol)
    ns = f"{program().card}.Standalone.{name}"
    end = f"end {ns}.Sequence\nend\n"
    names = tuple(map(_camel_name, chain_children(plan, plans)))
    direct = dict.fromkeys(s for _, s in plan.calls)
    shift = plan.depth - plan.spec.frame
    require(all(plans[s].depth <= shift for s in direct), "insufficient child stack")
    targets = {s: tuple(map(_camel_name, (s, *chain_children(plans[s], plans)))) for s in direct}
    split = split_stack(rows, plan.blocks[0], plan.depth, plan.spec.frame)
    saved = saved_arguments(plan.spec, rows, plan.calls[0][0], shift=shift, split=split)
    late = discover(plan, rows, saved)
    sites = set(point_sites) & direct.keys()
    laws = set(map(_camel_name, sites.intersection(field_sites)))
    modules = [ns+"Initial"] if split else [ns+"Live", ns+"Prologue", ns+"Persistent"]
    modules += [f"{program().card}.Standalone.{_camel_name(s)}Chain" for s in direct if s not in sites]
    # Import the site proof only in groups that use it. Other groups still need
    # the child's placement if it is shared through a different call.
    base = _sequence_header(ns, name, modules)
    if split:
        sources = split_initialization(plan, rows, fields)
    else:
        base += _prelude(plan, rows, saved, shared=True)
        sources = {"Prologue": emit_prologue(plan, rows, fields)}
    if late:
        base += late.declare()
    sources["ChainBase"] = base + end
    groups = []
    imports = []
    for i in range(0, len(plan.calls), group_size):
        group = len(groups)
        calls = plan.calls[i:i+group_size]
        blocks = plan.blocks[i:i+len(calls)]
        modules = [ns+"ChainBase"] + [ns+f"Bind{pc}" for pc, _ in calls]
        modules += [f"{program().gen}.{name}Record{b.idx}" for b in blocks if b.idx]
        modules += [ns+"Resume"+_camel_name(s) for s in dict.fromkeys(s for _, s in calls if s in sites)]
        text = _sequence_header(ns, name, modules)
        if any(_camel_name(s) in laws for _, s in calls):
            text += law_open()
        steps = []
        for block, (pc, symbol) in zip(blocks, calls):
            text += _step(plan, plans[symbol], block, rows, saved, chain=targets[symbol],
                           fields=fields, variable_cost=symbol in variable_cost, late=late,
                           site=symbol in sites, law=_camel_name(symbol) in laws)
            steps.append((f"step{pc}", pc, targets[symbol]))
        used = tuple(dict.fromkeys(n for _, _, refs in steps for n in refs))
        label = f"group{group}"
        text += _compose(label, blocks[0].start, steps, used, late=late, laws=laws)
        groups.append((label, calls[-1][0], used))
        sources[f"Chain{group}"] = text + end
        imports.append(ns+f"Chain{group}")
    sources["Sequence"] = (_sequence_header(ns, name, imports)
                           + (law_open() if laws else "")
                           + _compose("throughCalls", 0, groups, names, late=late, laws=laws, final=True) + end)
    return sources
