# SPDX-License-Identifier: Apache-2.0
"""Project a first-difference search from shared recorded paths.

Track cursor, byte, difference and count provenance independently. Path costs,
operands, guard sources, access grants and snapshot names come from Program.
"""
from textwrap import indent

from ..encodings import require
from . import compose_listing, pair_spec, typed_spec
from .compose import compose, Gap
from .transfer import writes


def _arms(p, length):
    require(p == compose(p.rows, inputs=p.inputs, count_reg=length),
            "stale pair program")
    sk = p.skeleton
    require(sk and sk.kind == "countdown" and sk.counter == length and
            sk.step == -1 and len(sk.early) == 1, "expected a single bounded first hit")
    test, target = sk.early[0]
    arms = {}
    for path in p.paths:
        kind = path.kind
        if kind == "exit":
            kind = "stop" if dict(path.edges).get(test) == target else "last"
        require(kind not in arms, f"ambiguous {kind} arm")
        arms[kind] = path
    require(set(arms) == set(_PRE), "incomplete first-hit partition")
    return arms


_PRE = {
    "skip": "(edge : xs.length = 0)",
    "enter": "(edge : 0 < xs.length)",
    "back": "(i : Nat) (edge : i+1 < xs.length) (h : hit xs i = false)",
    "stop": "(i : Nat) (edge : i < xs.length) (h : hit xs i = true)",
    "last": "(i : Nat) (edge : i+1 = xs.length) (h : hit xs i = false)",
}


def _arm(p, path, kind, pointers, length, result):
    ns = f"path{p.paths.index(path)}"
    body = kind not in ("skip", "enter")
    pre = "(Head s xs i)" if body else "(atSnap s (initial s))"
    start = path.words[0]
    end = "i" if kind == "stop" else "xs.length"
    ret = ""
    if path.returns:
        ret = "\n    (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret)"
        goal = f"Loop.ReturnedN plan E (dataScope s xs) {path.cost} (site img {start}) {pre} (Done s xs {end})"
    else:
        idx = "(i+1)" if body else "0"
        goal = (f"RecordedContractN plan E (dataScope s xs) {path.cost} (site img {start}) "
                f"(site img {p.skeleton.head}) {pre} (Head s xs {idx})")
    if body:
        lines = ["rintro u start ⟨g,snap,kept,left,right,count⟩",
                 "have bound : i < xs.length := by omega",
                 "let t : StateSnap := { initial s with g := g }",
                 "have origin : t.g = g := rfl"]
    else:
        lines = ["intro u start snap", "let t := initial s",
                 "have origin : t.g = s.regs.gpr := rfl"]
    roles = {**pointers, length: "count", 31: "zero"}
    flags = None
    checks = set()
    edges = dict(path.edges)
    prev, args, names, written = "t", "", ["origin"], set()
    for j in path.words[:path.before_ret]:
        r = p.rows[j]
        tag, f = r.tag, r.fields

        def need(ok, reason):
            if not ok:
                raise Gap(j, tag, "pair", reason)

        simp = ", ".join(names)
        g = f"{prev}.g"
        update, proof = g, "rfl"
        if tag == "ldrbPost":
            step, rn, rt = f
            w = p.windows.get(j)
            need(body and w and not w.write and w.terms == ((rn, 1),) and
                 (w.size, w.offset, w.count_scale, w.stride, step) == (1, 0, 0, 1, 1)
                 and rn in pointers and roles.get(rn) == pointers[rn] and rt < 31 and rt != rn,
                 "expected a live unit-stride byte cursor")
            side = pointers[rn]
            lines += [f"let d{j} := xs.{side} i",
                      f"have loc{j} : baseOf {g} {prev}.sp {rn} = addr s.regs.gpr[{rn}] i := by",
                      f"  change {g}[{rn}] = _",
                      f"  simpa [{simp}] using {side}",
                      f"have span{j} := inp.span{side.title()} i bound",
                      f"have perm{j} := inp.{side} i bound",
                      f"rw [← loc{j}] at span{j} perm{j}"]
            args += f" d{j}"
            roles[rt], roles[rn] = side + "Byte", side + "Next"
            update = f"({g}.setIfInBounds {rt} (Loop.loadByte d{j})).setIfInBounds {rn} ({g}[{rn}] + 1#64)"
        elif tag == "subsShift":
            sf, shift, rm, amount, rn, rd = f
            need((sf, shift, amount) == (0, 0, 0) and roles.get(rn) == "leftByte" and
                 roles.get(rm) == "rightByte" and rd < 31, "expected left byte minus right byte")
            lines += [f"obtain ⟨diff{j},test{j}⟩ := Loop.byteDifference {g} {rn} {rm} {rd}",
                      "  (by decide) (by decide) (xs.left i) (xs.right i)",
                      f"  (by change {g}[{rn}] = _; simp [{simp}]; rfl)",
                      f"  (by change {g}[{rm}] = _; simp [{simp}]; rfl)",
                      f"change _ = hit xs i at test{j}", f"rw [h] at test{j}"]
            flags = ("hit", j)
            roles[rd] = "difference"
            update = (f"{g}.setIfInBounds {rd} (AddSubShift.result true true "
                      f"⟨0,0,{rm},0,{rn},{rd}⟩ (IsaWitness.Release.Export.KitL1.onGpr {g})).1")
        elif tag == "subsImm":
            _, rd, rn, _, _ = f
            need(body and f == (1, rd, rn, 1, 0) and rd < 31 and roles.get(rn) == "count",
                 "expected decrement of remaining length")
            lines += [f"let x{j} : AddSubImm.Fields := ⟨1,{rd},{rn},1,0⟩",
                      f"let regs{j} := snapRegs (site img {j}) {g} {prev}.sp 0#4",
                      f"have cnt{j} : (IsaWitness.Release.Export.KitL1.op64U x{j}.Rn regs{j}).toNat = xs.length - i := by",
                      f"  change {g}[{rn}].toNat = _",
                      f"  simpa [{simp}] using count",
                      f"obtain ⟨dec{j},test{j}⟩ := Loop.countdown64 x{j} regs{j} bound rfl rfl cnt{j}"]
            roles[rd], flags = "nextCount", ("more", j)
            update = f"{g}.setIfInBounds {rd} (BitVec.ofNat 64 (xs.length - (i+1)))"
            proof = f"congrArg (fun z => {g}.setIfInBounds {rd} z) dec{j}"
        elif tag == "orr":
            sf, shift, rm, amount, rn, rd = f
            need((sf, shift, amount, rn) == (0, 0, 0, 31) and rd < 31 and
                 roles.get(rm) in ("zero", "difference"), "unproved word move")
            roles[rd] = roles[rm]
            if rm == 31:
                update = f"{g}.setIfInBounds {rd} (0#64)"
                proof = f"congrArg (fun z => {g}.setIfInBounds {rd} z) (Scalar.zeroOrr {g} 0 {rd})"
            else:
                rhs = (f"(LogicalShift.result .LogicalOp_ORR false "
                       f"(LogicalShift.Orr.operands ⟨0,0,{rm},0,31,{rd}⟩) (IsaWitness.Release.Export.KitL1.onGpr {g})).1")
                update = f"{g}.setIfInBounds {rd} {rhs}"
                lines += [f"have mov{j} : WordResult.low {rhs} = WordResult.low {g}[{rm}] :=",
                          f"  (WordResult.mov {g} {rd} {rm}).trans (WordResult.read {g} {rm} (by decide))"]
        elif tag == "cbz":
            taken = edges[j] == r.targets[0]
            need(not body and taken == (kind == "skip") and f[0] == 1 and
                 roles.get(f[-1]) == "count", "expected length guard")
            branch = "beq_iff_eq.mpr edge" if taken else "beq_false_of_ne (Nat.ne_of_gt edge)"
            lines += [f"have len{j} : {g}[{f[-1]}].toNat = xs.length := by simpa [{simp}] using inp.len",
                      f"have guard{j} := (Loop.zero64 {g} {f[-1]} (by decide) len{j}).trans ({branch})"]
            flags = None
            checks.add("empty")
        elif tag == "condBranch":
            need(flags and f[-1] == 1, "missing NE flag producer")
            which, source = flags
            taken = edges[j] == r.targets[0]
            need(taken == (kind == ("stop" if which == "hit" else "back")), "wrong branch orientation")
            checks.add(which)
            test = f"test{source}"
            if which == "more":
                test += ".trans " + ("(decide_eq_true edge)" if taken else "(by simp [edge])")
            lines += [f"have guard{j} : ∃ fl, {prev}.fl = some fl ∧ condHolds 1 fl = {str(taken).lower()} :=",
                      f"  ⟨_,rfl,{test}⟩"]
        elif tag == "jump":
            flags = None
        else:
            need(False, "unsupported register effect")
        nxt = f"v{j}"
        lines += [f"let {nxt} := {ns}.after{j} img t{args}",
                  f"have eq{j} : {nxt}.g = {update} := {proof}"]
        names.append(f"eq{j}")
        written.update(writes(r))
        prev = nxt

    expected = {"empty"} if not body else {"hit"} if kind == "stop" else {"hit", "more"}
    require(checks == expected, f"unproved {kind} decisions")
    actual = " ".join(p.arguments(path))
    call = f"l good det s (dataScope s xs) t {actual}"
    different = [f"show {r} ≠ j by omega" for r in sorted(written)]
    keep = ", ".join(names + different)
    lines += [f"have saved : Same s {prev}.g := by", "  intro j hj high",
              f"  simpa [{keep}] using kept j hj high" if body else f"  simp [{keep}]"]
    simp = ", ".join(names)
    snapshot = "⟨out.1,out.2.1,out.2.2.1,trivial,out.2.2.2.2⟩"
    if path.returns:
        require(roles.get(result) == ("difference" if kind == "stop" else "zero"),
                f"unproved {kind} return register")
        lines += [f"refine {ns}.finish {call} (Run.refl E u)",
                  "  (noSteps _ _ _ _) start snap low lr (saved 30 (by decide) (by decide)) ?_",
                  "intro dst out",
                  f"refine ⟨{prev}.g,{snapshot},saved,?_⟩",
                  f"change WordResult.low {prev}.g[{result}] = result xs {end}",
                  "rw [result, ite_eq_left edge]" if kind == "stop" else "rw [result, ite_eq_right (Nat.lt_irrefl _)]"]
        # Follow only live copies, without expanding earlier snapshot terms inside
        # the operands of each move or subtraction lemma.
        live = result
        for k in reversed(path.words[:path.before_ret]):
            row = p.rows[k]
            steps = f"eq{k}" + (", Vector.getElem_setIfInBounds, ↓reduceIte" if writes(row) else "")
            lines.append(f"simp only [{steps}]")
            if live in writes(row):
                if row.tag == "subsShift":
                    lines.append(f"exact diff{k}")
                    break
                live = row.fields[2]
                if live == 31:
                    lines.append("rfl")
                    break
                lines.append(f"rw [mov{k}]")
    else:
        expected = {r: label + ("Next" if body else "") for r, label in pointers.items()}
        expected[length] = "nextCount" if body else "count"
        require(expected.items() <= roles.items(), f"unproved {kind} head invariant")
        lines += [f"obtain ⟨dst,pathRun,atDst,out,log⟩ := {ns}.body {call} u start snap",
                  f"refine ⟨dst,pathRun,atDst,⟨{prev}.g,{snapshot},saved,?_,?_,?_⟩,log⟩"]
        for side in pointers.values():
            lines.append(f"· simp [{simp}, {side}, addr, BitVec.ofNat_add, BitVec.add_assoc]"
                         if body else f"· simp [{simp}, addr]")
        if body:
            lines += ["· have len := inp.len", f"  have lim := s.regs.gpr[{length}].isLt",
                      f"  simp [{simp}, BitVec.toNat_ofNat]", "  omega"]
        else:
            lines += [f"· simpa [{simp}] using inp.len"]
    return f"""theorem {kind}Arm (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (inp : Input s xs){ret}
    {_PRE[kind]} :
    {goal} := by
{indent(chr(10).join(lines), "  ")}
"""


def projections(program, *, left, right, length, result=0):
    """Emit checked projections in the namespace of compose_listing and pair_spec."""
    require(left != right and length is not None, "expected two cursors and a length")
    for reg in (left, right):
        typed_spec.Interface(reg, result, length)
    arms = _arms(program, length)
    pointers = {left: "left", right: "right"}
    proofs = "\n".join(_arm(program, arms[k], k, pointers, length, result) for k in _PRE)
    skip, enter, back, stop, last = (arms[k].cost for k in _PRE)
    head = program.skeleton.head
    return f"""
def Head (s : State) (xs : Request) (i : Nat) : State → Prop :=
  Frame s fun g => g[{left}] = addr s.regs.gpr[{left}] i ∧ g[{right}] = addr s.regs.gpr[{right}] i ∧
    g[{length}].toNat = xs.length - i

def Done (s : State) (xs : Request) (i : Nat) : State → Prop :=
  Frame s fun g => WordResult.low g[{result}] = result xs i

variable {{img : BitVec 64}} {{plan : AccessPlan}} {{E : Env}} {{s : State}} {{xs : Request}}

private theorem noSteps (plan : AccessPlan) (E : Env) (P : BitVec 64 → Prop) (u : State) :
    Recorded plan E P 0 u u :=
  ⟨SysRun.refl E u,fun _ k => ⟨[],[k],[],.nil _ _,rfl,fun _ mem => by cases mem⟩⟩

{proofs}
def first (xs : Request) := Loop.firstHit (hit xs) xs.length

def cost (xs : Request) : Nat :=
  Loop.returnCost {skip} {enter} (fun _ => {back}) (fun i => if hit xs i then {stop} else {last})
    (min xs.length (first xs + 1))

theorem returned (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (inp : Input s xs) (start : At E (site img 0) s)
    (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret) :
    ∃ dst, Run E (cost xs) s dst ∧ Recorded plan E (dataScope s xs) (cost xs) s dst ∧
      dst.regs._PC = E.ret ∧ WordResult.low dst.regs.gpr[{result}] = result xs (first xs) ∧
      Same s dst.regs.gpr ∧ atState s dst.regs.gpr s.regs.SP_EL0 none (initial s).V dst := by
  have joined := Loop.joinFirst (plan := plan) (E := E) (scope := dataScope s xs)
    (pc := site img 0) (head := site img {head}) (pre := atSnap s (initial s))
    (skipCost := {skip}) (enterCost := {enter}) (Head s xs) (Done s xs) xs.length (hit xs)
    (fun _ => {back}) (fun _ => {stop}) (fun _ => {last})
    (skipArm l good det inp low lr) (enterArm l good det inp) (backArm l good det inp)
    (stopArm l good det inp low lr) (lastArm l good det inp low lr)
  obtain ⟨dst,pathRun,pathLog,pc,⟨g,snap,same,value⟩⟩ := joined s start (startSnap s)
  refine ⟨dst,pathRun,pathLog,pc,?_⟩
  have regs : dst.regs.gpr = g := snap.2.1
  rw [regs]
  exact ⟨value,same,snap⟩
"""


def emit(program, namespace, *, left, right, length, result=0):
    """Emit one standalone theorem from declared input and return roles."""
    spec = pair_spec.emit(program.rows, left=left, right=right, length=length)
    proof = projections(program, left=left, right=right, length=length, result=result)
    paths = compose_listing.emit(program, namespace)
    end = f"end {namespace}\nend\n"
    require(paths.endswith(end), "expected standalone path namespace")
    return ("import CertiFFI.Card.Entry.CallSafety.LoopScalar\n"
            "import CertiFFI.Card.Entry.CallSafety.LoopByte\n" +
            paths.removesuffix(end) + typed_spec.emit_common() + "\n" + spec + proof + end)
