# SPDX-License-Identifier: Apache-2.0
"""Prove a byte destination view from composed path projections.

The caller selects forward disjoint input or descending constant input.
All access, guard and update equations are proved against reached snapshots.
"""
from dataclasses import dataclass
from textwrap import indent

from . import flag_value, loop_condition
from .array_fold import _compare, _update
from .compose import compose
from .compose_listing import emit as listing
from .loop_join import Arm, emit as join
from .loop_memory import access, effective
from .loop_skeleton import Unsupported


@dataclass(frozen=True)
class Destination:
    target: int
    argument: int
    length: int
    constant: bool = False


@dataclass(frozen=True)
class Plan:
    program: object
    interface: Destination
    cursor: int

    @property
    def direct(self):
        return self.interface.constant and self.cursor == self.interface.target

    @property
    def recomputed(self):
        # The address register is a temporary, not an invariant at the head.
        return self.interface.constant and any(self.program.rows[j].tag == "sturb"
                                               for j in self.program.windows)

    @property
    def carries_count(self):
        return self.direct or self.recomputed


def analyze(p, a):
    regs = {a.target, a.argument, a.length}
    if len(regs) != 3 or not regs <= set(range(18)):
        raise Unsupported("expected distinct volatile argument registers")
    sk = p.skeleton
    if not sk or sk.early or p != compose(p.rows, inputs=p.inputs, count_reg=a.length):
        raise Unsupported("expected a current, complete counted loop")
    if sorted(path.kind for path in p.paths) != ["back", "enter", "exit", "skip"]:
        raise Unsupported("expected one path per counted edge")
    if (sk.kind, sk.step) not in (("countdown", -1), ("count-up", 1)):
        raise Unsupported("need a unit count")
    if not set(p.writes) <= set(range(18)) - {a.target}:
        raise Unsupported("unproved preserved register")
    expected = [(((a.target, 1),), -1, 1, -1, True)] if a.constant else [
        (((a.argument, 1),), 0, 0, 1, False), (((a.target, 1),), 0, 0, 1, True)]
    steps = {step.word: step for block in p.blocks for step in block.steps}
    for path in p.paths:
        sites = [p.windows[i] for i in path.words if i in p.windows]
        if [(w.terms, w.offset, w.count_scale, w.stride, w.write) for w in sites] != (
                expected if path.kind in ("back", "exit") else []):
            raise Unsupported("incompatible byte windows")
        if any(w.size != 1 for w in sites):
            raise Unsupported("need single byte accesses")
        # Start a visit with only the invariant's value. A copy must load
        # its current byte anew. Read the store operand before writeback.
        live = {a.argument} if a.constant else set()
        for i in path.words:
            step = steps[i]
            if step.access and i not in p.windows:
                raise Unsupported(f"non-loop memory access at word {i}")
            row = p.rows[i]
            moved = (row.tag == "orr" and row.fields[:2] == (1, 0) and
                     row.fields[3:5] == (0, 31) and row.fields[2] in live and
                     row.fields[2] < 31 and row.fields[-1] < 31)
            # A W-register AND by 255 discards only bits above the fill byte.
            masked = (a.constant and a.argument in live and path.kind in ("enter", "skip") and
                      row.tag == "andImm" and row.fields == (0, 0, 0, 7, a.argument, a.argument))
            if i in p.windows and p.windows[i].write and row.fields[-1] not in live:
                raise Unsupported(f"wrong store value at word {i}")
            live.difference_update(step.writes)
            if moved or masked or (i in p.windows and not p.windows[i].write):
                live.add(row.fields[-1])
        if a.constant and path.kind in ("enter", "back") and a.argument not in live:
            raise Unsupported("fill byte lost at loop head")
    plan = Plan(p, a, next(w.base for w in p.windows.values() if w.write))
    if plan.direct and (sk.kind != "countdown" or
                        any(w.index != sk.counter for w in p.windows.values()) or
                        p.rows[sk.test].tag != "cbnz" or
                        not all(any(p.rows[j].tag == "subImm" and
                                    p.rows[j].fields == (1, sk.counter, sk.counter, 1, 0)
                                    for j in path.words) for path in p.paths
                                if path.kind in ("back", "exit"))):
        raise Unsupported("descending store must index by the remaining count")
    if plan.recomputed:
        if sk.kind != "countdown" or any(p.rows[j].tag != "sturb" or
                                        access(p.rows[j])[3] != -1 for j in p.windows):
            raise Unsupported("expected a descending byte cursor with displacement -1")
        for path in p.paths:
            for j in path.words:
                row = p.rows[j]
                if row.tag == "csinc":
                    source = p.rows[loop_condition.producer(p.rows, path, j)]
                    if (row.fields[1:4] != (31, 0, 31) or row.fields[-1] == 31 or
                            source.tag != "subsImm" or source.fields != (1, 31, sk.counter, 0, 0)):
                        raise Unsupported("conditional unit needs a zero test of the remaining count")
    return plan


def _types(plan):
    a, sk = plan.interface, plan.program.skeleton
    if a.constant:
        request = "structure Request where\n  length : Nat\n  value : BitVec 8"
        domain = "q = addr (dest s) i"
        facts = "value : WordResult.lowByte (WordResult.low (source s)) = xs.value"
        memory = "Fill (initial s).V V (dest s) xs.length (xs.length - i) xs.value"
        begin = "exact StoreLoop.Fill.start inp.low"
        output = "(fun _ => xs.value)"
        view = "by unfold Memory at mem; rw [Nat.sub_self] at mem; exact mem.done"
        source = f"WordResult.lowByte (WordResult.low g[{a.argument}]) = xs.value"
        cursor = (f"g[{sk.counter}] = BitVec.ofNat 64 (xs.length - i)" if plan.carries_count
                  else f"g[{plan.cursor}] = dest s - 1")
    else:
        request = """abbrev Request := List (BitVec 8)
def byte (xs : Request) (i : Nat) := xs[i]?.getD 0"""
        domain = "q = addr (source s) i ∨ q = addr (dest s) i"
        facts = """sep : Versions.Apart (dest s) xs.length (source s) xs.length
  read : ∀ i < xs.length, ReadOK s (initial s).V (addr (source s) i) 1 (byte xs i)"""
        memory = "Copy (initial s).V V (dest s) (source s) xs.length i (byte xs)"
        begin = """apply StoreLoop.Copy.start inp.low inp.sep
  intro i hi
  simpa [addr] using (inp.read i hi).bytes 0 (by decide)"""
        output, view = "(byte xs)", "mem.prefix"
        source = f"g[{a.argument}] = " + ("source s" if sk.kind == "count-up" else "addr (source s) i")
        cursor = (f"g[{sk.counter}] = BitVec.ofNat 64 i" if sk.kind == "count-up"
                  else f"g[{plan.cursor}] = addr (dest s) i")
    counter = (f"g[{sk.bound}] = s.regs.gpr[{a.length}]" if sk.kind == "count-up"
               else f"g[{sk.counter}].toNat = xs.length - i")
    return f"""
private theorem maskByte (x : BitVec 32) :
    WordResult.lowByte (WordResult.low (x.setWidth 64 &&& 255#64)) = WordResult.lowByte x := by
  apply BitVec.eq_of_toNat_eq
  change (x.setWidth 64 &&& 255#64).toNat % 2^32 % 2^8 = x.toNat % 2^8
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (255#64).toNat = 2^8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

def initial (s : State) : StateSnap :=
  ⟨s.regs.gpr, s.regs.SP_EL0, none, Translate.el0ReadByte? (seeReset s)⟩
abbrev dest (s : State) := s.regs.gpr[{a.target}]
abbrev source (s : State) := s.regs.gpr[{a.argument}]
def addr (p : BitVec 64) (i : Nat) := p + BitVec.ofNat 64 i
{request}

def dataScope (s : State) (xs : Request) (q : BitVec 64) : Prop :=
  ∃ i < xs.length, {domain}

structure Input (E : Env) (s : State) (xs : Request) : Prop where
  len : s.regs.gpr[{a.length}].toNat = xs.length
  low : (dest s).toNat + xs.length ≤ 2^55
  {facts}
  write : ∀ i < xs.length, WriteNormalOK E s (addr (dest s) i) 1

abbrev Memory (s : State) (xs : Request) (i : Nat) (V : Bytes) :=
  StoreLoop.{memory}

variable {{plan : AccessPlan}} {{E : Env}} {{s : State}} {{xs : Request}}

theorem Input.begin (inp : Input E s xs) : Memory s xs 0 (initial s).V := by
  {begin}

def Same (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), 18 ≤ j → g[j] = s.regs.gpr[j]

def Head (s : State) (xs : Request) (i : Nat) (u : State) : Prop :=
  ∃ g V, atState s g s.regs.SP_EL0 none V u ∧ Same s g ∧ Memory s xs i V ∧
    g[{a.target}] = dest s ∧ {source} ∧ {cursor} ∧ {counter}

def Done (s : State) (xs : Request) (u : State) : Prop :=
  ∃ g V, atState s g s.regs.SP_EL0 none V u ∧ Same s g ∧ g[{a.target}] = dest s ∧
    Versions.View V (dest s) xs.length {output} ∧ Versions.Effect (initial s).V V (dest s) xs.length

theorem complete {{g : Vector (BitVec 64) 31}} {{V : Bytes}} {{u : State}}
    (snap : atState s g s.regs.SP_EL0 none V u) (saved : Same s g)
    (base : g[{a.target}] = dest s) (mem : Memory s xs xs.length V) : Done s xs u :=
  ⟨g,V,snap,saved,base,{view},mem.effect⟩
"""


def _access(plan, j, prev, simp):
    p, a = plan.program, plan.interface
    w, row = p.windows[j], p.rows[j]
    address = effective(row, prev)
    idx = "k" if a.constant else "i"
    root = "dest" if w.write else "source"
    loc = f"addr ({root} s) {idx}"
    projection = f"{prev}.g[{w.base}]"
    if w.index is not None:
        projection += f" + {prev}.g[{w.index}]"
    elif row.tag == "sturb":
        projection += " + BitVec.ofInt 64 (-1)"
    elif row.tag.endswith("U"):
        projection += " + 0#64"
    facts = [f"have loc{j} : {address} = {loc} := by", f"  change {projection} = _"]
    if plan.recomputed:
        facts += [f"  simp [{simp}, hbase, old, addr, BitVec.ofNat_add] <;> bv_omega"]
    elif plan.direct:
        facts += [f"  simp [{simp}, hbase, addr]"]
    elif a.constant:
        facts += [f"  simp [{simp}, hindex, old, addr, BitVec.ofNat_add]",
                  "  rw [BitVec.add_comm (BitVec.ofNat 64 k), ← BitVec.add_assoc, BitVec.sub_add_cancel]"]
    else:
        known = "hbase" if w.write else "hsrc"
        if w.index is not None:
            known += ", hindex"
        elif w.write:
            known = "hindex"
        facts += [f"  simp [{simp}, {known}, addr]"]
    low = "wr.access.low" if w.write else "rd.low"
    side = "" if a.constant else ("Or.inr " if w.write else "Or.inl ")
    facts += [f"have span{j} : SpanAt (dataScope s xs) {address} 1 1 := by",
              f"  rw [loc{j}]", f"  refine ⟨{low}, Nat.mod_one _, ?_⟩",
              "  intro m hm", "  obtain rfl : m = 0 := by omega",
              f"  exact ⟨{idx},h{idx},{side}(by simp)⟩"]
    if w.write:
        facts += [f"have perm{j} : WriteNormalOK E s {address} 1 := by rw [loc{j}]; exact wr"]
    else:
        facts += [f"let d{j} := d", f"have perm{j} : ReadOK s {prev}.V {address} 1 d := by",
                  f"  rw [loc{j}]; exact rd"]
    return facts


def _store(plan, j, prev, nxt, simp):
    row = plan.program.rows[j]
    rt = row.fields[-1]
    address = effective(row, prev)
    update = f"{prev}.g"
    if row.tag.endswith("Post"):
        update += f".setIfInBounds {row.fields[-2]} ({prev}.g[{row.fields[-2]}] + {row.fields[0]}#64)"
    lines = [f"have eq{j} : {nxt}.g = {update} := rfl",
             f"have patchEq : {nxt}.V = patch V {address} 1",
             f"    (fun _ => WordResult.lowByte (WordResult.low {prev}.g[{rt}])) :=",
             f"  WordResult.storeByte V {address} {prev}.g {rt} (by decide)",
             f"have advanced : Memory s xs (i+1) {nxt}.V := by",
             f"  rw [patchEq,loc{j}]"]
    if plan.interface.constant:
        lines += ["  unfold Memory at mem", "  rw [rem] at mem", "  apply mem.step",
                  f"  simpa [{simp}] using hsrc"]
    else:
        lines += ["  apply mem.step hi", f"  have data : {prev}.g[{rt}] = d.setWidth 64 := by",
                  f"    simp [{simp}]", "  rw [data, ← Transfer.loadW d (by decide)]",
                  "  exact WordResult.lowByte_load d"]
    return lines


def _control(plan, kind, row, j, edges, prev, simp, cmp, lines):
    """Discharge a counted edge using the flags from the reached snapshot."""
    tag, f = row.tag, row.fields
    if tag == "cbz":
        test = str(edges[j] == row.targets[0]).lower()
        branch = "beq_iff_eq.mpr edge" if kind == "skip" else "beq_false_of_ne (Nat.ne_of_gt edge)"
        lines += [f"have guard{j} : cbzIsZero 1#1 {f[-1]} {prev}.g = {test} := by",
                  f"  have n : {prev}.g[{f[-1]}].toNat = xs.length := by simpa [{simp}] using inp.len",
                  f"  exact (Loop.zero64 _ {f[-1]} (by decide) n).trans ({branch})"]
    elif tag == "cbnz":
        test = str(edges[j] == row.targets[0]).lower()
        branch = ("beq_false_of_ne (by omega)" if kind == "back"
                  else "beq_iff_eq.mpr (by omega)")
        lines += [f"have guard{j} : (!cbzIsZero 1#1 {f[-1]} {prev}.g) = {test} := by",
                  f"  have n : {prev}.g[{f[-1]}].toNat = k := by",
                  f"    simp [{simp}, BitVec.toNat_ofNat]",
                  "    have := inp.low", "    omega",
                  f"  rw [Loop.zero64 _ {f[-1]} (by decide) n,",
                  f"      show (k == 0) = {str(kind != 'back').lower()} from {branch}]",
                  "  rfl"]
    elif tag == "subsImm" and f[1] == 31:
        # Record the count before the compare, independently of later writes.
        counter = plan.program.skeleton.counter
        if f[:3] != (1, 31, counter) or f[3:] not in ((0, 0), (1, 0)):
            raise Unsupported("expected a 64-bit countdown comparison")
        lines += [f"have count{j} : {prev}.g[{counter}].toNat = xs.length - i := by",
                  f"  simpa [{simp}] using hcount"]
        if j == plan.program.skeleton.comparison:
            cmp = (prev, f, simp)
    elif tag == "subsImm":
        fields = "⟨" + ",".join(map(str, f)) + "⟩"
        lines += [f"let x : AddSubImm.Fields := {fields}",
                  f"let regs := snapRegs (site img {j}) {prev}.g {prev}.sp 0#4",
                  "have cnt : (KitL1.op64U x.Rn regs).toNat = xs.length - i := by",
                  f"  change {prev}.g[{f[2]}].toNat = _", f"  simpa [{simp}] using hcount",
                  "obtain ⟨dec,test⟩ := Loop.countdown64 x regs hi rfl rfl cnt"]
    elif tag == "subsShift":
        cmp = (prev, f, simp)
    elif tag == "condBranch":
        test = str(edges[j] == row.targets[0]).lower()
        sk = plan.program.skeleton
        if cmp and plan.program.rows[sk.comparison].tag == "subsImm":
            if f[-1] != 8 or cmp[1][3:] != (1, 0):
                raise Unsupported("expected B.HI after comparing the old count to one")
            src = f"{cmp[0]}.g[{sk.counter}]"
            lines += [f"have guard{j} : ∃ fl, {prev}.fl = some fl ∧ condHolds 8#4 fl = {test} := by",
                      f"  refine ⟨FlagValue.arithmetic true {src} 1#64, rfl, ?_⟩",
                      f"  rw [FlagValue.moreThanOne (i := i) (n := xs.length) _ count{sk.comparison}]",
                      "  simp [edge]"]
        elif cmp:
            lines += _compare(plan, cmp, kind, prev, j, f[-1], test)
        else:
            lines += [f"have guard{j} : ∃ fl, {prev}.fl = some fl ∧ condHolds 1#4 fl = {test} := by",
                      "  refine ⟨(KitL1.addSubImmU true x regs).2, rfl, ?_⟩",
                      "  rw [test]; simp [edge]"]
    return cmp


def _unit(p, path, j, prev, nxt):
    """CSET NE reads the actual flags, including across intervening address arithmetic."""
    k = loop_condition.producer(p.rows, path, j)
    pos = path.words.index(k)
    before = f"v{path.words[pos-1]}" if pos else "t"
    src = f"{before}.g[{p.skeleton.counter}]"
    row = p.rows[j]
    wide = "true" if row.fields[0] else "false"
    flags = f"({prev}.fl.getD 0#4)"
    _, lemma = flag_value.operation(j, row, f"{prev}.g", {}, flags=flags, sp=f"{prev}.sp")
    rd = row.fields[-1]
    return [f"have unit{j} : FlagValue.choose {wide} true false 0#4 {flags} 0#64 0#64 = 1#64 := by",
            f"  exact FlagValue.nonzeroUnit {wide} {src} (by rw [count{k}]; omega)",
            f"have eq{j} : {nxt}.g = {prev}.g.setIfInBounds {rd} 1#64 := by",
            f"  have step := {lemma}",
            f"  exact congrArg (fun z => {prev}.g.setIfInBounds {rd} z) (step.trans unit{j})"]


def _edge(plan, path, lemma, actual):
    p, a, kind = plan.program, plan.interface, path.kind
    ns = f"path{p.paths.index(path)}"
    body = kind in ("back", "exit")
    up = p.skeleton.kind == "count-up"
    if body:
        lines = ["rintro u start ⟨g,V,snap,kept,mem,hbase,hsrc,hindex,hcount⟩",
                 "have hi : i < xs.length := by omega",
                 "let t : StateSnap := ⟨g,s.regs.SP_EL0,none,V⟩",
                 "have origin : t.g = g := rfl"]
        if a.constant:
            lines += ["let k := xs.length - (i+1)", "have hk : k < xs.length := by unfold k; omega",
                      "have rem : xs.length - i = k+1 := by unfold k; omega",
                      f"have old : g[{p.skeleton.counter}] = BitVec.ofNat 64 (k+1) := by",
                      "  rw [← rem, ← hcount]; simp", "have wr := inp.write k hk"]
        else:
            lines += ["let d := byte xs i", "have wr := inp.write i hi",
                      "have rd : ReadOK s V (addr (source s) i) 1 d := by",
                      "  refine ⟨?_,(inp.read i hi).normal,(inp.read i hi).low⟩",
                      "  intro j hj", "  obtain rfl : j = 0 := by omega",
                      "  simpa [addr,d] using mem.read hi"]
    else:
        lines = ["intro u start snap", "let t := initial s",
                 "have origin : t.g = s.regs.gpr := rfl"]
    names, args, prev = ["origin"], "", "t"
    cmp = None
    edges = dict(path.edges)
    for j in path.words[:path.before_ret]:
        row = p.rows[j]
        f, tag = row.fields, row.tag
        simp = ", ".join(names)
        nxt = f"v{j}"
        if j in p.windows:
            lines += _access(plan, j, prev, simp)
            if not p.windows[j].write:
                args = " d"
        else:
            cmp = _control(plan, kind, row, j, edges, prev, simp, cmp, lines)
        lines.append(f"let {nxt} := {ns}.after{j} img t{args}")
        if plan.recomputed and tag == "csinc":
            lines += _unit(p, path, j, prev, nxt)
        elif body and ((plan.recomputed and tag == "subShift" and f[-1] == p.skeleton.counter)
                       or (plan.direct and tag == "subImm" and f[1] == p.skeleton.counter)):
            if tag == "subShift":
                if f[:2] != (1, 0) or f[3] != 0 or f[4] != f[-1]:
                    raise Unsupported("expected unshifted countdown subtraction")
                diff = f"{prev}.g[{f[4]}] - {prev}.g[{f[2]}]"
            else:
                diff = f"{prev}.g[{f[2]}] - 1#64"
            lines += [_update(row, j, prev, nxt),
                      f"have remain{j} : {diff} = BitVec.ofNat 64 k := by",
                      f"  simp [{simp}, old, BitVec.ofNat_add, BitVec.add_sub_cancel]",
                      f"rw [remain{j}] at eq{j}"]
        elif tag.startswith("st"):
            lines += _store(plan, j, prev, nxt, simp)
        else:
            lines.append(_update(row, j, prev, nxt))
        names.append(f"eq{j}")
        prev = nxt
    simp = ", ".join(names)
    touched = {r for block in p.blocks for st in block.steps if st.word in path.words for r in st.writes}
    keep = ", ".join(names + [f"show {r} ≠ j by omega" for r in sorted(touched)])
    lines += [f"have saved : Same s {prev}.g := by", "  intro j hj high",
              f"  simpa [{keep}] using kept j hj high" if body else f"  simp [{keep}]",
              f"have base : {prev}.g[{a.target}] = dest s := by",
              f"  simpa [{simp}] using hbase" if body else f"  simp [{simp},dest]"]
    call = f"{lemma} l good det s (dataScope s xs) t {' '.join(actual)}"
    snap = "⟨h.1,h.2.1,h.2.2.1,trivial,h.2.2.2.2⟩"
    memory = "advanced" if body else "inp.begin"
    if path.returns:
        lines += [f"have finalView : Memory s xs xs.length {prev}.V := by",
                  f"  rw [{'← ' if body else ''}edge]; exact {memory}",
                  f"refine {call} (Run.refl E u) ?_ start snap low lr",
                  "  (saved 30 (by decide) (by decide)) ?_",
                  "· exact ⟨SysRun.refl E u,fun _ k => ⟨[],[k],[],.nil _ _,rfl,fun _ mem => by cases mem⟩⟩",
                  "· intro dst h", f"  exact complete (g := {prev}.g) {snap} saved base finalView"]
    else:
        lines += [f"obtain ⟨v,r,stop,h,log⟩ := {call} u start snap",
                  f"refine ⟨v,r,stop,⟨{prev}.g,{prev}.V,{snap},saved,{memory},base,?_,?_,?_⟩,log⟩"]
        if body:
            source = index = simp
            if up:
                index += ", BitVec.ofNat_add"
            elif not a.constant:
                source = index = simp + ", addr, BitVec.ofNat_add, BitVec.add_assoc"
            if a.constant:
                lines += [f"· simpa [{source}] using hsrc"]
            else:
                lines += [f"· simp [{source}, hsrc]"]
            if plan.carries_count:
                lines += [f"· simp [{index}, k]"]
            else:
                lines += [f"· simp [{index}, hindex]"]
            if up:
                lines += [f"· simpa [{simp}] using hcount"]
            else:
                lines += [f"· simp [{simp}, BitVec.toNat_ofNat]", "  have := inp.low", "  omega"]
        else:
            source = "source" if up or a.constant else "addr,source"
            index = "" if up else (",dest" if a.constant else ",addr,dest")
            if a.constant:
                lines += ["· have narrow (x : BitVec 64) : x.setWidth 32 = WordResult.low x :=",
                          "    BitVec.setWidth_eq_extractLsb' (by decide)",
                          f"  simpa [{simp}, source, maskByte, narrow] using inp.value"]
            else:
                lines += [f"· simp [{simp},{source}]"]
            lines += [f"· simp [{simp}]; rw [← inp.len]; simp" if plan.carries_count else f"· simp [{simp}{index}]",
                      f"· simp [{simp}]" if up else f"· simpa [{simp}] using inp.len"]
    return "\n".join(lines)


def _proof(plan, image_type):
    p = plan.program
    def choose(kind, index):
        path, = (x for x in p.paths if x.kind == kind)
        edge = {"skip": "hzero", "enter": "hpos"}.get(kind, "hi")
        def arm(lemma, actual):
            return f"have edge := {edge}\n" + _edge(plan, path, lemma, actual)
        return Arm(p.paths.index(path), arm)
    joined = join(p, "Head s xs", "xs.length", choose, "Done s xs")
    if plan.interface.constant:
        model = "List.replicate xs.length xs.value"
        close = "StoreLoop.ByteOutput.fill view frame eq"
    else:
        model = "xs"
        close = "StoreLoop.ByteOutput.copy (xs := xs) view frame eq"
    return _types(plan) + f"""
theorem Done.output {{u : State}} {{ys : List (BitVec 8)}} (done : Done s xs u)
    (eq : {model} = ys) :
    ∃ g V, atState s g s.regs.SP_EL0 none V u ∧ Same s g ∧ g[{plan.interface.target}] = dest s ∧
      StoreLoop.ByteOutput (initial s).V V (dest s) xs.length ys := by
  obtain ⟨g,V,snap,saved,base,view,frame⟩ := done
  exact ⟨g,V,snap,saved,base,{close}⟩

def cost (xs : Request) := {joined.cost}

def Spec (img : {image_type}) : Prop :=
  ∀ {{plan : AccessPlan}} {{E : Env}} {{s : State}} {{xs : Request}},
    Loaded img plan E → E.Safe → CodeDet E.code → At E (site img 0) s →
    Input E s xs → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ dst, Run E (cost xs) s dst ∧ Recorded plan E (dataScope s xs) (cost xs) s dst ∧
      dst.regs._PC = E.ret ∧ Done s xs dst

theorem prove (img : {image_type}) : Spec img := by
  intro plan E s xs l good det entry inp low lr
  suffices joined : Loop.ReturnedN plan E (dataScope s xs) (cost xs)
      (site img 0) (atSnap s (initial s)) (Done s xs) by
    exact joined s entry ⟨.refl _, rfl, rfl, trivial, fun _ _ => rfl⟩
{indent(joined.proof, '  ')}
"""


def emit(plan, namespace):
    source = listing(plan.program, namespace, finish=True)
    imports = "".join("import CertiFFI.Card.Entry.CallSafety." + name + "\n"
                      for name in ("StoreFill", "StoreList", "LoopByte", "LoopScalar", "LoopControl"))
    text = _proof(plan, "BitVec 64")
    return imports + source.removesuffix(f"end {namespace}\nend\n") + text + f"end {namespace}\nend\n"


def _shape(a):
    """Derive role, register and bound declarations independently of the author."""
    bound = f"(.length {a.length})"
    dst = f".wo 8 {a.target} {bound}"
    src = f".scalar 8 {a.argument}" if a.constant else f".ro 8 {a.argument} {bound}"
    relation = ".single" if a.constant else ".disjoint 0 1"
    return f"⟨[{dst}, {src}], .ptr 0 {a.target}, {relation}, 0⟩"


def emit_reduction(plan, lean_abi):
    """Close the Image proof over the actual linked path lemmas.

    The header supplies intent. Only the independently reconstructed shape
    enters the theorem. Keep the standalone proof internal to this symbol.
    """
    a = plan.interface
    abi = _shape(a)
    if "".join(lean_abi.split()) != "".join(abi.split()):
        raise Unsupported("writable shape disagrees with the byte loop")
    if plan != analyze(plan.program, a):
        raise Unsupported("stale byte loop plan")
    if a.constant:
        domain = "Nat → BitVec 8 → List (BitVec 8)"
        goal = "∀ n b, List.replicate n b = f n b"
        apply = "xs.length xs.value"
    else:
        domain = "Nat → List (BitVec 8) → List (BitVec 8)"
        goal = "∀ src : List (BitVec 8), src = f src.length src"
        apply = "xs.length xs"
    eq = f"value {apply}" if a.constant else "value xs"
    return f"""namespace ByteLoop
{_proof(plan, "Image")}
end ByteLoop

def abi : Certify.WriteShape := {abi}

def Spec (img : Image) (shape : Certify.WriteShape) (f : {domain}) : Prop :=
  shape = abi ∧ ∀ (plan : AccessPlan) (E : Env) (s : State) (xs : ByteLoop.Request),
    Loaded img plan E → E.Safe → CodeDet E.code → At E (site img 0) s →
    ByteLoop.Input E s xs → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ dst, Run E (ByteLoop.cost xs) s dst ∧
      Recorded plan E (ByteLoop.dataScope s xs) (ByteLoop.cost xs) s dst ∧
      dst.regs._PC = E.ret ∧
      ∃ g V, atState s g s.regs.SP_EL0 none V dst ∧ ByteLoop.Same s g ∧
        g[{a.target}] = ByteLoop.dest s ∧
        StoreLoop.ByteOutput (ByteLoop.initial s).V V (ByteLoop.dest s) xs.length (f {apply})

theorem prove (img : Image) (shape : Certify.WriteShape) (f : {domain})
    (fit : shape = abi) (value : {goal}) : Spec img shape f := by
  refine ⟨fit, ?_⟩
  intro plan E s xs l good det entry inp low lr
  obtain ⟨dst, hRun, hLog, hRet, hDone⟩ :=
    ByteLoop.prove img (xs := xs) l good det entry inp low lr
  exact ⟨dst, hRun, hLog, hRet, ByteLoop.Done.output hDone ({eq})⟩
"""
