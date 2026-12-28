# SPDX-License-Identifier: Apache-2.0
"""Forward addition on two live word views, including partial overlap."""
from dataclasses import dataclass
from textwrap import indent

from .array_fold import _compare, _update
from .compose import compose
from .compose_listing import emit as listing
from .loop_join import Arm, emit as join
from .loop_memory import effective
from .loop_skeleton import Unsupported


@dataclass(frozen=True)
class Arrays:
    target: int
    source: int
    length: int


@dataclass(frozen=True)
class Plan:
    program: object
    interface: Arrays

    @property
    def indexed(self):
        return self.program.skeleton.kind == "count-up"


def analyze(p, a):
    dst, src, n = a.target, a.source, a.length
    regs = {dst, src, n}
    if len(regs) != 3 or not regs <= set(range(18)):
        raise Unsupported("expected three distinct volatile registers")
    if p != compose(p.rows, inputs=p.inputs, count_reg=n):
        raise Unsupported("stale word loop")
    sk = p.skeleton
    if not sk or sk.early or sorted(path.kind for path in p.paths) != ["back", "enter", "exit", "skip"]:
        raise Unsupported("expected one edge of each counted kind")
    plan = Plan(p, a)
    if (sk.kind, sk.step) not in (("countdown", -1), ("count-up", 1)):
        raise Unsupported("expected a unit counter")
    if not p.writes <= set(range(18)) or (sk.bound if plan.indexed else sk.counter) != n:
        raise Unsupported("wrong bound or preserved register")
    steps = {s.word: s for block in p.blocks for s in block.steps}
    for path in p.paths:
        live, seen = {}, []
        for j in path.words:
            row, step = p.rows[j], steps[j]
            tag, f = row.tag, row.fields
            value = None
            if step.access:
                w = p.windows.get(j)
                if not w or w.base not in (dst, src) or (
                        w.offset, w.count_scale, w.stride, w.size, w.terms) != (
                            0, 0, 4, 4, ((w.base, 1),)):
                    raise Unsupported(f"expected next word at {j}")
                if plan.indexed:
                    if tag not in ("ldrReg", "strReg") or f[1:4] != (sk.counter, 3, 1):
                        raise Unsupported(f"expected scaled count at {j}")
                elif tag not in ("ldrPost", "ldrU", "strPost"):
                    raise Unsupported(f"expected advancing word cursor at {j}")
                if w.write:
                    if f[-1] == 31 or w.base != dst or live.get(f[-1]) != "sum":
                        raise Unsupported(f"wrong sum or destination at {j}")
                    seen.append("store")
                else:
                    value = w.base
                    seen.append(w.base)
            elif tag == "addShift":
                if f[0:2] != (0, 0) or f[3] or {live.get(f[2]), live.get(f[4])} != {dst, src}:
                    raise Unsupported(f"expected sum of both current words at {j}")
                value = "sum"
            elif tag not in ("cbz", "ret", "movz", "subsImm", "addImm", "subsShift", "condBranch", "nop"):
                raise Unsupported(f"unhandled word loop instruction at {j}")
            for r in step.writes:
                live.pop(r, None)
            if value is not None:
                if f[-1] == 31 or f[-1] not in step.writes:
                    raise Unsupported(f"discarded word result at {j}")
                live[f[-1]] = value
        if path.kind in ("back", "exit"):
            if seen not in ([dst, src, "store"], [src, dst, "store"]):
                raise Unsupported("load both words before storing")
        elif seen:
            raise Unsupported("access outside the word loop")
    return plan


def _types(plan):
    a, sk = plan.interface, plan.program.skeleton
    cursor = (f"g[{a.target}] = dest s ∧ g[{a.source}] = source s ∧ "
              f"g[{sk.counter}] = BitVec.ofNat 64 i ∧ g[{a.length}] = s.regs.gpr[{a.length}]"
              if plan.indexed else
              f"g[{a.target}] = wordAt (dest s) i ∧ g[{a.source}] = wordAt (source s) i ∧ "
              f"g[{a.length}].toNat = xs.length - i")
    return f"""
open StoreLoop Versions

def initial (s : State) : StateSnap :=
  ⟨s.regs.gpr, s.regs.SP_EL0, none, Translate.el0ReadByte? (seeReset s)⟩
abbrev dest (s : State) := s.regs.gpr[{a.target}]
abbrev source (s : State) := s.regs.gpr[{a.source}]
abbrev Request := List (BitVec 32)
def dataScope (s : State) (xs : Request) (q : BitVec 64) : Prop :=
  ∃ i < xs.length, ∃ j < 4,
    q = wordAt (dest s) i + BitVec.ofNat 64 j ∨ q = wordAt (source s) i + BitVec.ofNat 64 j

structure Input (E : Env) (s : State) (xs : Request) : Prop where
  len : s.regs.gpr[{a.length}].toNat = xs.length
  low : (dest s).toNat + 4 * xs.length ≤ 2^55
  high : (source s).toNat + 4 * xs.length ≤ 2^55
  da : (dest s).toNat % 4 = 0
  sa : (source s).toNat % 4 = 0
  left : Words (initial s).V (dest s) 4 xs
  right : Present (initial s).V (source s) (4 * xs.length)
  read : ∀ i < xs.length, ∃ d, ReadOK s (initial s).V (wordAt (source s) i) 4 d
  write : ∀ i < xs.length, WriteNormalOK E s (wordAt (dest s) i) 4

abbrev Memory (s : State) (xs : Request) (i : Nat) (V : Bytes) :=
  Add32 (initial s).V V (dest s) (source s) xs.length i

variable {{plan : AccessPlan}} {{E : Env}} {{s : State}} {{xs : Request}}

theorem Input.begin (inp : Input E s xs) : Memory s xs 0 (initial s).V := by
  refine Add32.start inp.low ?_ inp.right
  intro j hj
  have lane := inp.left (j / 4) (by omega) (j % 4) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at lane
  rw [lane]
  rfl

private theorem aligned (p : BitVec 64) (i : Nat) (h : p.toNat % 4 = 0) :
    (wordAt p i).toNat % 4 = 0 := by
  rw [wordAt, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem storeWord (V : Bytes) (p : BitVec 64) (g : Vector (BitVec 64) 31)
    (r : BitVec 5) (hr : r.toNat < 31) :
    patch V p 4 (fun j => (Sail.BitVec.castWidth (m := 4 * 8)
      (IsaWitness.Forms.Impl.LdstKit.storeData 32 r (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8*j) 8) =
    write32 V p (WordResult.low g[r.toNat]) := by
  have data : IsaWitness.Forms.Impl.LdstKit.storeData 32 r (IsaWitness.Release.Export.KitL1.onGpr g) = WordResult.low g[r.toNat] := by
    simp only [IsaWitness.Forms.Impl.LdstKit.storeData, Nat.ne_of_lt hr, ↓reduceIte, IsaWitness.Release.Export.KitL1.onGpr,
      Vector.getElem?_eq_getElem hr, Option.getD_some]
    rfl
  rw [data]
  rfl

def Same (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), 18 ≤ j → g[j] = s.regs.gpr[j]

def Head (s : State) (xs : Request) (i : Nat) (u : State) : Prop :=
  ∃ g V, atState s g s.regs.SP_EL0 none V u ∧ Same s g ∧ Memory s xs i V ∧
    {cursor}

def result (s : State) (xs : Request) :=
  forward32 xs (selectors (initial s).V (dest s) (source s) xs.length)

def Done (s : State) (xs : Request) (u : State) : Prop :=
  ∃ g V, atState s g s.regs.SP_EL0 none V u ∧ Same s g ∧
    WordOutput (initial s).V V (dest s) 4 xs.length (result s xs)
"""


def _access(plan, j, prev, simp):
    p, a = plan.program, plan.interface
    row, w = p.rows[j], p.windows[j]
    left = w.base == a.target
    base, reg = ("dest", "hbase") if left else ("source", "hsrc")
    loc = f"wordAt ({base} s) i"
    address = effective(row, prev)
    g = f"{prev}.g"
    facts = [f"have loc{j} : {address} = {loc} := by"]
    if plan.indexed:
        ix = w.index
        facts += [
            f"  have offset : regOffsetG {ix} 3 2 {g} = {g}[{ix}] <<< (2 : Nat) :=",
            "    CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg.regOff_uxtx",
            f"      {ix} 2 (by decide) (IsaWitness.Release.Export.KitL1.onGpr {g})",
            f"  have idx : {g}[{ix}] = BitVec.ofNat 64 i := by simpa [{simp}] using hindex",
            f"  have ptr : {g}[{w.base}] = {base} s := by simpa [{simp}] using {reg}",
            "  rw [offset, idx]", f"  change {g}[{w.base}] + _ = _",
            "  rw [ptr, wordAt]", f"  apply congrArg (fun v : BitVec 64 => {base} s + v)",
            "  have lim := inp.low", "  have fits : i < 2^64 := by omega",
            "  apply BitVec.eq_of_toNat_eq",
            "  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,",
            "    Nat.mod_eq_of_lt fits, BitVec.toNat_ofNat, Nat.mul_comm i] <;> rfl"]
    else:
        plus = " + 0#64" if row.tag == "ldrU" else ""
        facts += [f"  change {g}[{w.base}]{plus} = _", f"  simpa [{simp}] using {reg}"]
    align, side = ("inp.da", "Or.inl") if left else ("inp.sa", "Or.inr")
    low = "wr.access.low" if left else "rd.low"
    facts += [f"have span{j} : SpanAt (dataScope s xs) {address} 4 4 := by",
              f"  rw [loc{j}]", f"  refine ⟨{low}, aligned _ i {align}, ?_⟩",
              f"  intro m hm; exact ⟨i, hi, m, hm, {side} rfl⟩"]
    if w.write:
        facts += [f"have perm{j} : WriteNormalOK E s {address} 4 := by rw [loc{j}]; exact wr"]
    else:
        arg = "lhs" if left else "rhs"
        grant = "⟨ha,wr.normal,wr.access.low⟩" if left else "⟨hb,rd.normal,rd.low⟩"
        facts += [f"let d{j} := {arg}", f"have perm{j} : ReadOK s {prev}.V {address} 4 d{j} := by",
                  f"  rw [loc{j}]; exact {grant}"]
    return facts


def _control(plan, kind, row, j, edges, prev, simp, cmp, lines):
    """Discharge a counted edge using the flags from the reached snapshot."""
    tag, f = row.tag, row.fields
    if tag == "cbz":
        test = str(edges[j] == row.targets[0]).lower()
        branch = "beq_iff_eq.mpr edge" if kind == "skip" else "beq_false_of_ne (Nat.ne_of_gt edge)"
        lines += [f"have guard{j} : cbzIsZero 1#1 {f[-1]} {prev}.g = {test} := by",
                  f"  have n : {prev}.g[{f[-1]}].toNat = xs.length := by simpa [{simp}] using inp.len",
                  f"  exact (Loop.zero64 _ {f[-1]} (by decide) n).trans ({branch})"]
    elif tag == "subsImm":
        fields = "⟨" + ",".join(map(str, f)) + "⟩"
        lines += [f"let x : AddSubImm.Fields := {fields}",
                  f"let regs := snapRegs (site img {j}) {prev}.g {prev}.sp 0#4",
                  "have cnt : (IsaWitness.Release.Export.KitL1.op64U x.Rn regs).toNat = xs.length - i := by",
                  f"  change {prev}.g[{f[2]}].toNat = _", f"  simpa [{simp}] using hcount",
                  "obtain ⟨dec,test⟩ := Loop.countdown64 x regs hi rfl rfl cnt"]
    elif tag == "subsShift":
        cmp = (prev, f, simp)
    elif tag == "condBranch":
        test = str(edges[j] == row.targets[0]).lower()
        if cmp:
            lines += _compare(plan, cmp, kind, prev, j, f[-1], test)
        else:
            lines += [f"have guard{j} : ∃ fl, {prev}.fl = some fl ∧ condHolds 1#4 fl = {test} := by",
                      "  refine ⟨(IsaWitness.Release.Export.KitL1.addSubImmU true x regs).2, rfl, ?_⟩",
                      "  rw [test]; simp [edge]"]
    return cmp


def _edge(plan, path, lemma, actual):
    p, kind = plan.program, path.kind
    ns = f"path{p.paths.index(path)}"
    body = kind in ("back", "exit")
    if body:
        ix = "hindex," if plan.indexed else ""
        lines = [f"rintro u start ⟨g,V,snap,kept,mem,hbase,hsrc,{ix}hcount⟩",
                 "have hi : i < xs.length := by omega",
                 "let t : StateSnap := ⟨g,s.regs.SP_EL0,none,V⟩",
                 "have origin : t.g = g := rfl",
                 "obtain ⟨lhs,rhs,ha,hb⟩ := mem.operands hi",
                 "obtain ⟨_,rd⟩ := inp.read i hi",
                 "have wr := inp.write i hi"]
    else:
        lines = ["intro u start snap", "let t := initial s",
                 "have origin : t.g = s.regs.gpr := rfl"]
    names, loads, prev, cmp = ["origin"], [], "t", None
    edges = dict(path.edges)
    for j in path.words[:path.before_ret]:
        row, nxt = p.rows[j], f"v{j}"
        simp = ", ".join(names)
        w = p.windows.get(j)
        if w:
            lines += _access(plan, j, prev, simp)
            if not w.write:
                loads.append(f"d{j}")
        else:
            cmp = _control(plan, kind, row, j, edges, prev, simp, cmp, lines)
        args = "".join(f" {x}" for x in loads)
        lines.append(f"let {nxt} := {ns}.after{j} img t{args}")
        if w and w.write:
            rt = row.fields[-1]
            update = f"{prev}.g"
            if not plan.indexed:
                update += f".setIfInBounds {w.base} ({prev}.g[{w.base}] + 4#64)"
            address = effective(row, prev)
            lines += [f"have eq{j} : {nxt}.g = {update} := rfl",
                      f"have advanced : Memory s xs (i+1) {nxt}.V := by",
                      f"  have val : WordResult.low {prev}.g[{rt}] = lhs + rhs := by",
                      f"    simp [{simp}, {', '.join(loads)}, WordResult.low_widen, BitVec.add_comm]",
                      f"  have patchEq : {nxt}.V = write32 V {address} (WordResult.low {prev}.g[{rt}]) :=",
                      f"    storeWord V {address} {prev}.g {rt} (by decide)",
                      f"  rw [patchEq,loc{j},val]", "  exact mem.step hi ha hb"]
        else:
            lines.append(_update(row, j, prev, nxt, f"d{j}"))
        names.append(f"eq{j}")
        prev = nxt
    simp = ", ".join(names)
    touched = {r for block in p.blocks for st in block.steps if st.word in path.words for r in st.writes}
    keep = ", ".join(names + [f"show {r} ≠ j by omega" for r in sorted(touched)])
    lines += [f"have saved : Same s {prev}.g := by", "  intro j hj high",
              f"  simpa [{keep}] using kept j hj high" if body else f"  simp [{keep}]"]
    call = f"{lemma} l good det s (dataScope s xs) t {' '.join(actual)}"
    snap = "⟨h.1,h.2.1,h.2.2.1,trivial,h.2.2.2.2⟩"
    memory = "advanced" if body else "inp.begin"
    if path.returns:
        lines += [f"have finalView : Memory s xs xs.length {prev}.V := by",
                  f"  rw [{'← ' if body else ''}edge]; exact {memory}",
                  f"refine {call} (Run.refl E u) ?_ start snap low lr",
                  "  (saved 30 (by decide) (by decide)) ?_",
                  "· exact ⟨SysRun.refl E u,fun _ k => ⟨[],[k],[],.nil _ _,rfl,fun _ mem => by cases mem⟩⟩",
                  "· intro dst h", f"  exact ⟨{prev}.g,{prev}.V,{snap},saved,",
                  "    finalView.output inp.left inp.right inp.high inp.da inp.sa rfl⟩"]
    else:
        goals = "?_,?_,?_,?_" if plan.indexed else "?_,?_,?_"
        lines += [f"obtain ⟨v,r,stop,h,log⟩ := {call} u start snap",
                  f"refine ⟨v,r,stop,⟨{prev}.g,{prev}.V,{snap},saved,{memory},{goals}⟩,log⟩"]
        if body and plan.indexed:
            lines += [f"· simpa [{simp}] using {h}" for h in ("hbase", "hsrc")]
            lines += [f"· simp [{simp}, hindex, BitVec.ofNat_add]", f"· simpa [{simp}] using hcount"]
        elif body:
            lines += [f"· simp [{simp}, {h}, wordAt, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]"
                      for h in ("hbase", "hsrc")]
            lines += [f"· simp [{simp}, BitVec.toNat_ofNat]", "  have := inp.low", "  omega"]
        else:
            lines += [f"· simp [{simp},wordAt,{base}]" for base in ("dest","source")]
            lines += [f"· simp [{simp}]", f"· simp [{simp}]"] if plan.indexed else [
                f"· simpa [{simp}] using inp.len"]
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
    return _types(plan) + f"""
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
                      for name in ("StoreListAdd", "LoopByte", "LoopScalar", "LoopControl"))
    imports += "import CertiFFI.Card.Walk.Uxtx\n"
    text = _proof(plan, "BitVec 64")
    return imports + source.removesuffix(f"end {namespace}\nend\n") + text + f"end {namespace}\nend\n"


def emit_reduction(plan, lean_abi):
    """Bind the same recorded paths to the checked two-array header."""
    a = plan.interface
    bound = f"(.length {a.length})"
    abi = (f"⟨[.rw 32 {a.target} {bound}, .ro 32 {a.source} {bound}], "
           ".void, .overlap 0 1, 0⟩")
    if "".join(lean_abi.split()) != "".join(abi.split()):
        raise Unsupported("expected a shared count and explicit overlap")
    if plan != analyze(plan.program, a):
        raise Unsupported("stale addition plan")
    domain = "(xs : List (BitVec 32)) → List (StoreLoop.Source32 xs.length) → List (BitVec 32)"
    return f"""namespace WordLoop
{_proof(plan, "Image")}
end WordLoop

def abi : Certify.WriteShape := {abi}

def Spec (img : Image) (shape : Certify.WriteShape) (f : {domain}) : Prop :=
  shape = abi ∧ ∀ (plan : AccessPlan) (E : Env) (s : State) (xs : WordLoop.Request),
    Loaded img plan E → E.Safe → CodeDet E.code → At E (site img 0) s →
    WordLoop.Input E s xs → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ dst, Run E (WordLoop.cost xs) s dst ∧
      Recorded plan E (WordLoop.dataScope s xs) (WordLoop.cost xs) s dst ∧
      dst.regs._PC = E.ret ∧
      ∃ g V, atState s g s.regs.SP_EL0 none V dst ∧ WordLoop.Same s g ∧
        StoreLoop.WordOutput (WordLoop.initial s).V V (WordLoop.dest s) 4 xs.length
          (f xs (StoreLoop.selectors (WordLoop.initial s).V (WordLoop.dest s) (WordLoop.source s) xs.length))

theorem prove (img : Image) (shape : Certify.WriteShape) (f : {domain})
    (fit : shape = abi)
    (value : ∀ (xs : WordLoop.Request) (ys : List (StoreLoop.Source32 xs.length)),
      ys.length = xs.length → StoreLoop.forward32 xs ys = f xs ys) : Spec img shape f := by
  refine ⟨fit, ?_⟩
  intro plan E s xs l good det entry inp low lr
  obtain ⟨dst,hRun,hLog,hRet,g,V,snap,saved,out⟩ :=
    WordLoop.prove img (xs := xs) l good det entry inp low lr
  refine ⟨dst,hRun,hLog,hRet,g,V,snap,saved,?_⟩
  rw [← value xs _ (StoreLoop.selectors_length _ _ _ _)]
  exact out
"""
