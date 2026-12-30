# SPDX-License-Identifier: Apache-2.0
"""Render recorded, snapshot-indexed contracts up to a loop head or RET."""
import re

from ..emit_block import _fields_ctor
from .compose import Gap, scalar, FLAG_READERS, SIGNING
from .flag_value import CONDITIONAL, stored
from .loop_paths import Segment
from .transfer import memory
from . import word_checks


def spills(program):
    """True for a loop-free program that stores through SP."""
    return (all(path.returns for path in program.paths) and
            any(step.access and memory(program.rows[step.word])[0] == 31 and
                program.rows[step.word].tag.startswith("st")
                for block in program.blocks for step in block.steps))


def isolate(i, target, prev, needs, rhs, proof, scope, state, at, snap, *, fields):
    """Prove one step for any earlier state, then apply it.

    Comparing two concrete states would unfold every field, also both memories.
    A register step (fields) returns its fields, so reduce the goal to fields as well.
    """
    from textwrap import indent
    names = "".join(" "+need[1:].split()[0] for need in needs)
    binders = "".join("\n      "+need for need in needs)
    after = f"(by dsimp only [atSnap]; exact s{i})" if fields else f"s{i}"
    return f"""  have part{i} (a : StateSnap){binders} :
      RecordedContractN plan E {scope} 1 (site img {i}) (site img {target})
        (atSnap s a) (atSnap s ({rhs})) := by
    intro u cur snap
{indent(proof.strip(chr(10)), "  ")}
    exact ⟨v{i},r{i},a{i},{after},h{i}⟩
  obtain ⟨v{i},r{i},a{i},s{i},h{i}⟩ := part{i} {prev}{names} {state} {at} {snap}"""


def forget(i, proof, before, run, log):
    """Behind step i: join its run and its record to those before, and clear what no later step reads.

    Lean goes through the whole context for each `have`. With all facts of all earlier steps in it, a step late in a long
    path takes several times as long as the first one. `before` are the facts about the state before, () for the first step.
    The state itself stays: a fact without a name can depend on it."""
    made = [x for x in re.findall(r"^  have (\w+)", proof, re.M) if x not in (f"r{i}", f"h{i}")]
    if not run:
        return f"r{i}", f"h{i}", [f"  clear {' '.join(made)}"] if made else []
    return f"run{i}", f"log{i}", [f"  have run{i} := {run}.append r{i}", f"  have log{i} := {log}.append h{i}",
                                  f"  clear {' '.join([*made, run, f'r{i}', log, f'h{i}', *before])}"]


def register(i, row, pre, scope, state, at, snap, *, need_flags=False):
    info = scalar(i, row, pre)
    rhs = [info[k+"_rhs"] or pre+"."+k for k in ("g", "sp", "fl", "V")]
    if info["fl_rhs"]:
        rhs[2] = f"some ({rhs[2]})"
    fl = pre + ".fl"
    setup = ""
    if row.tag in FLAG_READERS:
        fl = f"({pre}.fl.getD 0#4)"
        if not info["fl_rhs"]:
            rhs[2] = f"some {fl}"
        if need_flags:
            setup = f"""  have ready{i} : atState s {pre}.g {pre}.sp (some {fl}) {pre}.V {state} := by
    have before : atState s {pre}.g {pre}.sp {pre}.fl {pre}.V {state} := {snap}
    rw [flags{i}] at before
    exact before
"""
            snap = f"ready{i}"
    term = info["step"]("ok", i+1)
    rule, args = term.split(" good det ", 1)
    if args.count(word_checks.SINGLE) != int(row.tag not in ("nop", "bti")):
        raise ValueError(f"word {i} {row.tag}: expected one pair of word checks in the step")
    args = args.replace(word_checks.SINGLE, word_checks.both(i))
    proof = f"""  have step{i} := {rule}Timed good det (s₀ := s) (g := {pre}.g)
    (sp := {pre}.sp) (fl := {fl}) (V := {pre}.V) {args}
  obtain ⟨v{i},_,r{i},a{i},s{i}⟩ := step{i} {state} {at} {snap}
"""
    if row.tag == "nop":
        return pre, proof + f"""  have h{i} := Recorded.nop (P := {scope}) r{i} det {at}
    (l.code {i} (by decide)) (l.planAt {i} (by decide))"""
    if row.tag == "bti":
        return pre, proof + f"""  have h{i} := Recorded.noData (P := {scope}) r{i} det {at} (op := listing.op {i})
    (l.code {i} (by decide)) (l.planAt {i} (by decide)) (by decide +kernel) (by decide +kernel) rfl"""
    proof += f"""  have h{i} := Recorded.noData (P := {scope}) r{i} det {at} (op := listing.op {i})
    (l.code {i} (by decide)) (l.planAt {i} (by decide))
    {word_checks.continues(i)}.ne (word_noRaise {i} (by decide)) rfl"""
    return "⟨"+", ".join(rhs)+"⟩", setup + proof


def signing(i, row, pre, scope, at, snap, key):
    """PACIASP or AUTIASP. The new X30 is a value of the path; one premise says what it is, one that it is an address."""
    x = f"lr{i}"
    signed, plain = (x, f"({pre}.g[30])") if row.tag == "paciasp" else (f"{pre}.g[30]", x)
    needs = [f"(link{i} : {signed} = Pac.linkAt s {plain} {pre}.sp)",
             f"(user{i} : ∀ i, Pac.topBit s ≤ i → {plain}.getLsbD i = false)"]
    rhs = f"⟨{pre}.g.setIfInBounds 30 {x}, {pre}.sp, {pre}.fl, {pre}.V⟩"
    return x, needs, rhs, f"""  obtain ⟨v{i},r{i},a{i},s{i},h{i}⟩ := Recorded.{row.tag}At (P := {scope}) (s := s) (t := {pre}) good det sign
    (l.code {i} (by decide)) (l.code {i+1} (by decide)) (l.planAt {i} (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) link{i} user{i} {at} {snap} {key}"""


def register_branch(i, row, target, pre, scope, base, state, at, snap, keep=False):
    """Use the selected successor for the step and the encoded destination for the low-PC proof."""
    dest = row.targets[0]
    imm, rt = row.fields[-2:]
    if row.tag in ("cbz", "cbnz"):
        test = f"cbzIsZero {row.fields[0]} {rt} {pre}.g"
        lemma, bits = "bcond_taken_eq", 19
    else:
        test = f"tbzIsZero {row.fields[0]} {row.fields[1]} {rt} {pre}.g"
        lemma, bits = "tbz_taken_eq", 14
    if row.tag in ("cbnz", "tbnz"):
        test = f"(!{test})"
    taken = target == dest
    need = f"(guard{i} : {test} = {str(taken).lower()})"
    result = f"exact eq{i}" if taken else "simp [Layout.pc, BitVec.add_assoc]"
    proof = f"""  have eq{i} : Table.destination (Layout.pc ({base}) listing {i}) {imm}#{bits} = Layout.pc ({base}) listing {dest} :=
    {lemma} ({base}) listing.entry {i} {dest} {imm} (by decide +kernel)
  have step{i} := {'KeepFlags.' if keep else ''}step{row.tag.capitalize()}Timed good det (s₀ := s) (g := {pre}.g)
    (sp := {pre}.sp) (fl := {pre}.fl) (V := {pre}.V) {_fields_ctor(row)}
    (l.code {i} (by decide)) (l.code {target} (by decide))
    {word_checks.both(i)} (by decide +kernel) rfl
    (by change (Table.destination (Layout.pc ({base}) listing {i}) {imm}#{bits}).toNat < 2 ^ 55
        rw [eq{i}]
        have := good.low _ _ (l.code {dest} (by decide))
        omega)
    (by dsimp only; rw [guard{i}]; {result})
  obtain ⟨v{i},_,r{i},a{i},s{i}⟩ := step{i} {state} {at} {snap}
  have h{i} := Recorded.noData (P := {scope}) r{i} det {at} (op := listing.op {i})
    (l.code {i} (by decide)) (l.planAt {i} (by decide))
    {word_checks.continues(i)}.ne (word_noRaise {i} (by decide)) rfl"""
    return pre if keep else f"{{ {pre} with fl := none }}", [need], proof


def branch_check(i, row):
    """Both outcomes of B.cond and CBZ need the same checked displacement. State it once."""
    imm = row.fields[0 if row.tag == "condBranch" else 1]
    return (f"theorem edge{i} : Loop.edgeOK listing {i} {row.targets[0]} {imm}#19 = true := by\n"
            "  decide +kernel\n")


def branch_checks(rows, branches, *, program=None):
    """The displacements of all these branches in one kernel check, then one theorem for each.

    Each check runs the instruction decoder. Checked one by one, the kernel repeats most of the work every time."""
    if not branches:
        return []
    edge = {i: (i, rows[i].targets[0], rows[i].fields[0 if rows[i].tag == "condBranch" else 1]) for i in branches}
    listed = ", ".join(f"({i}, {target}, {imm}#19)" for i, target, imm in edge.values())
    test = f"[{listed}].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true"
    together = program and 0 < len(word_checks.asked(program)) <= word_checks.MOST
    words = [word_checks.theorems(program, test if together else None)] if program else []
    proof = "\n  words_ok.all.2" if together else " by\n  decide +kernel"
    return [*words, f"theorem edges_ok : {test} :={proof}\n",
            *(f"theorem edge{i} : Loop.edgeOK listing {i} {target} {imm}#19 = true :=\n"
              f"  List.all_eq_true.mp edges_ok ({i}, {target}, {imm}#19) (by decide)\n" for i, target, imm in edge.values())]


def branch(i, row, target, pre, scope, base, at, snap, state="u", checked=False, keep=False):
    if keep or row.tag in ("cbnz", "tbz", "tbnz"):
        return register_branch(i, row, target, pre, scope, base, state, at, snap, keep)
    dest = row.targets[0]
    taken = str(target == dest).lower()
    fields = _fields_ctor(row)
    obtain = f"  obtain ⟨v{i},r{i},a{i},s{i},h{i}⟩ :="
    if row.tag == "jump":
        imm = row.fields[0]
        return f"{{ {pre} with fl := none }}", [], f"""  have eq{i} : Table.destination (Layout.pc ({base}) listing {i}) {imm} = Layout.pc ({base}) listing {dest} :=
    jump_taken_eq ({base}) listing.entry {i} {dest} {imm} (by decide +kernel)
{obtain} Recorded.jump (P := {scope}) good det {imm}
    (l.code {i} (by decide)) (l.code {dest} (by decide)) (l.planAt {i} (by decide))
    {word_checks.continues(i)} (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rw [eq{i}]; have := good.low _ _ (l.code {dest} (by decide)); omega)
    eq{i} {at} {snap}"""
    if row.tag == "cbz":
        sf, _, r = row.fields
        test = f"cbzIsZero {sf} {r} {pre}.g = {taken}"
        method, after, extra = "guardStep", f"{{ {pre} with fl := none }}", ""
    else:
        cond = row.fields[1]
        test = f"∃ fl, {pre}.fl = some fl ∧ condHolds {cond} fl = {taken}"
        method, after, extra = "latch", pre, f"guard{i}.choose_spec.1 "
    premise = f"guard{i}" if row.tag == "cbz" else f"guard{i}.choose_spec.2"
    return after, [f"(guard{i} : {test})"], f"""{obtain} Loop.{method} (P := {scope}) (s := s) (t := {pre})
    l good det {i} {dest} {fields} {taken} rfl {f"edge{i}" if checked else "(by decide +kernel)"} {at} {snap} {extra}{premise}"""


PART = 40


def shared_runs(program):
    """Group consecutive steps used by exactly the same paths. Distinguish both outcomes of a branch.
    On a long path even a run used just once gets its own bounded context.
    A flag reader can depend on an earlier comparison, so keep its proof in the path."""
    if not program.short_context or program.separate or spills(program) or word_checks.signs(program):
        return []
    long = {k for k, p in enumerate(program.paths) if p.before_ret > word_checks.MOST}
    users = {}
    for k, path in enumerate(program.paths):
        edges = dict(path.edges)
        for pos, i in enumerate(path.words[:path.before_ret]):
            if program.rows[i].tag not in FLAG_READERS:
                users.setdefault((i, edges.get(i, i+1)), []).append((k, pos))
    runs, following = [], []
    for edge, places in sorted(users.items()):
        if len(places) < 2 and places[0][0] not in long:
            continue
        # Positions also prevent joining the end of a loop to its beginning across a cut.
        if places != following or (long and len(runs[-1]) == PART):
            runs.append([])
        runs[-1].append(edge)
        following = [(k, pos+1) for k, pos in places]
    return runs


def path_proofs(program, base, finish):
    """Prove a shared run for any initial snapshot, then apply it in each path."""
    helpers, shared = [], {}
    args = dict(scope="P", pre="t", post="out", image_type="Image", base=base)
    for run in shared_runs(program):
        a, b = run[0]
        words = tuple(i for i, _ in run)
        edges = tuple((i, j) for i, j in run if program.rows[i].flow != "next")
        part = Segment("block", words, edges, run[-1][1])
        name = f"after{a}"
        if program.rows[a].flow == "branch" and b != a+1:
            name += f".guard{a}"
        helpers.append(render(program, part, namespace=name, **args))
        params = render(program, part, namespace=name, names_only=True, **args)
        shared[a, b] = words[-1], name, "".join(" "+p for p in params)
    proofs = [*helpers, *(render(program, p, shared=shared, finish=finish, **args) for p in program.paths)]
    if program.words_in_pieces:
        return word_checks.membership(word_checks.asked(program), proofs)
    return proofs


def render(program, path, *, scope, pre, post, image_type, base, names_only=False, finish=False, namespace=None, shared=None):
    namespace = namespace or f"path{program.paths.index(path)}"
    rows = program.rows
    edges = dict(path.edges)
    steps = {s.word: s for block in program.blocks for s in block.steps}
    stop = (path.stop if isinstance(path, Segment) else
            path.words[-1] if path.returns else program.skeleton.head)
    start = path.words[0] if path.words else stop
    definitions, needs, proofs, loads = [], [], [], []
    args = f"(img : {image_type}) ({pre} : StateSnap)"
    prev = pre
    state, at, snap = "u", "cur", "snap"
    run = log = None
    concrete = False
    compared = False  # the flags come from a conditional comparison
    split = spills(program) or program.separate
    # In a function that signs, every path carries the key: one path can sign and another check.
    signs = word_checks.signs(program)
    key = "key"
    if signs and finish:
        raise Gap(start, rows[start].tag, "step", "a signed return address has no written exit")
    joined = bool(shared) and path.before_ret > word_checks.MOST
    calls = []
    pending = None
    for i in path.words[:path.before_ret]:
        if shared and (part := shared.get((i, edges.get(i, i+1)))):
            last, helper, params = part
            calls.append(f"({helper}.body l good det s {scope} {prev}{params})")
            pending = last, (f"  obtain ⟨v{last},r{last},a{last},s{last},h{last}⟩ := "
                             f"{helper}.body l good det s {scope} {prev}{params} {state} {at} {snap}")
        row = rows[i]
        step = steps[i]
        name = f"after{i}"
        outer = None
        held = split and concrete and step.flags_in and row.flow == "next" and not step.access
        if split and row.tag not in SIGNING:
            outer = prev, state, at, snap, len(needs)
            prev, state, at, snap = "a", "u", "cur", "snap"
        if row.tag in SIGNING:
            data, required, rhs, proof = signing(i, row, prev, scope, at, snap, key)
            loads.append(data)
            args += f" ({data} : BitVec 64)"
            needs.extend(required)
        elif step.rule == "loop_pair.render":
            if row.tag == "stpPre":
                concrete = False
            from . import loop_pair
            from .loop_memory import far_store
            values = [f"lo{i}", f"hi{i}"] if row.tag.startswith("ld") else []
            loads.extend(values)
            new = "_after" if outer else f"({name} img {pre}{''.join(' '+d for d in loads)})"
            data, required, rhs, proof = loop_pair.render(i, row, prev, new, scope, i in program.byte_aligned_loads,
                                                             far=program.separate and far_store(row), wide=program.open_frame)
            args += "".join(f" ({d} : BitVec {bits})" for d, bits in data)
            needs.extend(required)
            proof += f"\n  obtain ⟨v{i},r{i},a{i},s{i},h{i}⟩ := mem{i} {state} {at} {snap}"
        elif step.access:
            from . import loop_memory
            rn, size, lanes, _, _ = step.access
            data = None
            frame = loop_memory.OPEN_FRAME if program.open_frame else True
            address = f"({loop_memory.effective(row, prev, frame=frame)})"
            if row.tag.startswith("ld"):
                data = f"d{i}"
                loads.append(data)
                args += f" ({data} : BitVec {8*size})"
                perm = f"ReadOK s {prev}.V {address} {size} {data}"
            else:
                perm = f"WriteNormalOK E s {address} {size}"
            byte_aligned = i in program.byte_aligned_loads
            alignment = 1 if byte_aligned else size
            needs += [f"(span{i} : SpanAt {scope} {address} {size} {alignment})", f"(perm{i} : {perm})"]
            if rn == 31:
                needs.append(f"(stack{i} : stackOK {prev}.sp 31)")
            rhs = loop_memory.result(row, prev, address, data=data, frame=frame)
            new = "_after" if outer else f"({name} img {pre} {' '.join(loads)})"
            far = program.separate and loop_memory.far_store(row)
            within = loop_memory.result(row, prev, "B", data=data, frame=frame) if far else new
            proof = loop_memory.step(row, i, pre=prev, post=within, address="B" if far else address,
                                     addr_eq="hB" if far else "rfl", span=f"span{i}", perm=f"perm{i}",
                                     data=data, scope=scope, name=f"mem{i}", stack=f"stack{i}",
                                     byte_aligned=byte_aligned, frame=frame)
            if far:
                proof = word_checks.any_address(i, "  "+proof.strip(), address=address, size=size, alignment=alignment,
                                                scope=scope, pre=prev, post=within)
            proof = "  " + proof.strip() + f"\n  obtain ⟨v{i},r{i},a{i},s{i},h{i}⟩ := mem{i} {state} {at} {snap}"
        elif row.flow == "next":
            # An isolated step starts in any state, so it must be told that the state holds the flags.
            need_flags = step.flags_in and (split or not concrete)
            if need_flags:
                needs.append(f"(flags{i} : {prev}.fl = some ({prev}.fl.getD 0#4))")
            known = step.flags_in and compared and not need_flags and not split
            rhs, proof = register(i, row, prev, scope, state, at, snap, need_flags=need_flags or known)
            if known:
                proof = stored(i, prev) + proof
            if step.flags_out:
                compared = row.tag in CONDITIONAL
            from .local_steps import LocalLoop, normalize_setup
            if isinstance(program.skeleton, LocalLoop) and i < program.skeleton.head:
                rhs, proof = normalize_setup(i, row, prev, rhs, proof)
            concrete = concrete or step.flags_in or step.flags_out
        else:
            if i not in edges:
                raise Gap(i, row.tag, "edge", "missing branch decision")
            rhs, required, proof = branch(i, row, edges[i], prev, scope, base, at, snap, state,
                                         checked=program.edges_together or isinstance(path, Segment), keep=i in program.keep_flags)
            needs.extend(required)
            if row.tag in ("cbz", "cbnz", "tbz", "tbnz", "jump") and i not in program.keep_flags:
                concrete = False
        if outer:
            prev, state, at, snap, count = outer
            proof = isolate(i, edges.get(i, i+1), prev, needs[count:], rhs,
                            proof.replace("_after", f"({rhs})"), scope, state, at, snap,
                            fields=not step.access and row.flow == "next")
            rhs, *needs[count:] = (re.sub(r"\ba\b", lambda _: prev, text) for text in (rhs, *needs[count:]))
            if held:
                # An earlier step of this path has set the flags. The caller need not know them.
                proof = stored(i, prev) + proof
                del needs[count:]
        # Even the first step can read the PC via snapRegs.
        binders = args if "img" in rhs else args.replace("(img :", "(_img :", 1)
        definitions.append(f"def {name} {binders} : StateSnap :=\n  {rhs}")
        prev = f"({name} img {pre}{''.join(' '+d for d in loads)})"
        # Keep every original definition and hypothesis. Only the proof is shared.
        if pending:
            if pending[0] != i:
                continue
            proof, pending = pending[1], None
        else:
            joined = False
        proofs.append(proof)
        if signs:
            proofs.append(f"  have key{i} := {key}.step sign (l.code {i} (by decide)) (word_key {i} (by decide)) {at} r{i}")
        if program.short_context:
            before = (at, snap, *([key] if signs else [])) if run else ()
            run, log, lines = forget(i, proof, before, run, log)
            proofs.extend(lines)
        else:
            run = f"({run}.append r{i})" if run else f"r{i}"
            log = f"({log}.append h{i})" if log else f"h{i}"
        if signs:
            key = f"key{i}"
        state, at, snap = f"v{i}", f"a{i}", f"s{i}"
    binders = args if prev != pre else args.replace("(img :", "(_img :", 1)
    definitions.append(f"def {post} {binders} : StateSnap := {prev}")
    end = f"⟨{snap},{key}⟩" if signs else snap
    if run:
        proofs.append(f"  exact ⟨{state},{run},{at},{end},{log}⟩")
    else:
        proofs.append(f"  exact ⟨u,Run.refl E u,cur,{end},SysRun.refl E u,fun _ k =>\n    ⟨[],[k],[],.nil _ _,rfl,fun _ mem => by cases mem⟩⟩")
    names = (*loads, *(item[1:].split()[0] for item in needs))
    if names_only:
        return names
    signature = args[args.index(") ")+2:]
    assumptions = "".join("\n    "+x for x in needs)
    out = f"({post} img {pre}{''.join(' '+d for d in loads)})"
    defs = "\n\n".join(definitions)
    tactics = "\n".join(proofs)
    terminal = ""
    if finish and path.returns:
        from .terminal import emit_exit
        from textwrap import indent
        ret = emit_exit(rows, stop, out=out, run="priorRun.append pathRun", cursor="cursor",
                        snap="result", log="history.append log", saved="saved",
                        post="project", cost="rfl")
        params = " ".join((pre, *names))
        terminal = f"""
theorem finish {{img : {image_type}}} {{plan : AccessPlan}} {{E : Env}}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) ({scope} : BitVec 64 → Prop) {signature}{assumptions}
    {{k : Nat}} {{src u : State}} {{Q : State → Prop}}
    (priorRun : Run E k src u) (history : Recorded plan E {scope} k src u)
    (atStart : At E (site img {start}) u) (initial : atSnap s {pre} u)
    (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret)
    (saved : {out}.g[30] = s.regs.gpr[30])
    (project : ∀ dst, atSnap s {out} dst → Q dst) :
    ∃ dst, Run E (k + {path.cost}) src dst ∧ Recorded plan E {scope} (k + {path.cost}) src dst ∧
      dst.regs._PC = E.ret ∧ Q dst := by
  obtain ⟨v,pathRun,cursor,result,log⟩ := body l good det s {scope} {params} u atStart initial
{indent(ret, "  ")}
"""
    before, after, intro = f"(atSnap s {pre})", f"(atSnap s {out})", "intro u cur snap"
    # A path covered entirely by helpers needs no intermediate hypotheses.
    if joined:
        intro = "exact " + "(RecordedContractN.seq " * (len(calls) - 1) + calls[0]
        intro += "".join("\n    " + call + ")" for call in calls[1:])
        tactics = ""
    if signs:
        before = f"(fun u => atSnap s {pre} u ∧ Pac.SameKey s u)"
        after = f"(fun v => atSnap s {out} v ∧ Pac.SameKey s v)"
        intro = "rintro u cur ⟨snap,key⟩"
        signature = "(sign : Pac.Signing (seeReset s).regs) " + signature
    return f"""namespace {namespace}
{defs}

theorem body {{img : {image_type}}} {{plan : AccessPlan}} {{E : Env}}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) ({scope} : BitVec 64 → Prop) {signature}{assumptions} :
    RecordedContractN plan E {scope} {path.before_ret} (site img {start}) (site img {stop})
      {before} {after} := by
  {intro}
{tactics}
{terminal}
end {namespace}
"""
