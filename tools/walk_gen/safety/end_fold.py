# SPDX-License-Identifier: Apache-2.0
"""A proof-producing subset of pointer-end reductions, with exact operands."""
from dataclasses import dataclass

from ..encodings import decode, require
from ..kernel_encodings import ALL_ENCODINGS
from .loop_skeleton import discover


@dataclass(frozen=True)
class EndFold:
    base: int
    cursor: int
    limit: int
    element: int
    accumulator: int
    head: int
    exit: int
    stride: int


def bind(rows):
    loop = discover(rows)
    require(loop.kind == "pointer-end" and not loop.early and len(loop.paths) == 1
            and loop.setup == (0, 1, 2, 3) and loop.paths == ((4, 5, 6, 7),)
            and loop.exit == loop.bypass == 8 and len(rows) == 9,
            "expected entry copy, initialization, guard and one four-step path")
    require(tuple(row.tag for row in rows) ==
            ("orr", "movz", "subsShift", "condBranch", "ldrPost", "eorShift",
             "subsShift", "condBranch", "ret"), "unsupported end-fold instruction sequence")
    for i, row in enumerate(rows):
        require(decode("input", i, row.word, ALL_ENCODINGS) == row, f"stale decoded row at {i}")
    p, end = loop.counter, loop.bound
    src, acc, elem = rows[0].fields[2], rows[1].fields[-1], rows[4].fields[-1]
    require(len({p, end, acc, elem}) == 4 and src != end and
            all(0 <= r < 30 for r in (p, end, acc, elem, src)), "live register overlap")
    return EndFold(src, p, end, elem, acc, loop.head, loop.exit, loop.step)


def checked(rows, s, preserve_from):
    require(bind(rows) == s, "stale end-fold binding")
    p, end, x, a = s.cursor, s.limit, s.element, s.accumulator
    require(max(p, x, a) < preserve_from <= 30 and s.stride == 8,
            "frame or access width mismatch")
    forms = (("orr", (1, 0, s.base, 0, 31, p)), ("movz", (1, 0, 0, a)),
             ("subsShift", (1, 0, end, 0, p, 31)), ("condBranch", (s.exit-3, 0)),
             ("ldrPost", (1, 8, p, x)), ("eorShift", (1, 0, x, 0, a, a)),
             ("subsShift", (1, 0, p, 0, end, 31)),
             ("condBranch", ((s.head-7) % (1 << 19), 1)), ("ret", (30,)))
    for i, (row, expected) in enumerate(zip(rows, forms)):
        require((row.tag, row.fields) == expected, f"unexpected end-fold operand at {i}")


def entry(rows, s, preserve_from):
    from .array_machine import _timed, _record, _unchanged, _fields
    checked(rows, s, preserve_from)
    p, end, a = s.cursor, s.limit, s.accumulator
    return f"""  intro src start eq
  subst src
{_timed(rows, 0, "mov", "s.regs.gpr", "s.regs.SP_EL0", "(initial s).V")}
  rw [Transfer.copyX _ _ _ (by decide)] at mov
  obtain ⟨u,_,r1,au,su⟩ := mov s start (startSnap s)
{_record("h1", 0, "start", "r1")}
  let g := s.regs.gpr.setIfInBounds {p} s.regs.gpr[{s.base}]
{_timed(rows, 1, "zero", "g", "s.regs.SP_EL0", "(initial s).V")}
  rw [Transfer.zeroX] at zero
  obtain ⟨v,_,r2,av,sv⟩ := zero u au su
{_record("h2", 1, "au", "r2")}
  let g2 := g.setIfInBounds {a} 0#64
{_timed(rows, 2, "cmp", "g2", "s.regs.SP_EL0", "(initial s).V")}
  rw [Vector.setIfInBounds_eq_of_size_le (by decide)] at cmp
  obtain ⟨w,_,r3,aw,sw⟩ := cmp v av sv
{_record("h3", 2, "av", "r3")}
  let t : StateSnap := {{ initial s with g := g2, fl := some (AddSubShift.result true true {_fields(rows,2)} (KitL1.onGpr g2)).2 }}
  have hz := Loop.eqFlag (Loop.cmpZero g2 {end} {p} (by decide) (by decide))
  change _ = (g2[{p}] == g2[{end}]) at hz
  have hp : g2[{p}] = addr s.regs.gpr[{s.base}] 0 := by
    simp [g2,g,addr,Vector.getElem_setIfInBounds]
  have he : g2[{end}] = addr s.regs.gpr[{s.base}] xs.length := by
    simpa [g2,g,Vector.getElem_setIfInBounds] using inp.limit
  rw [hp,he] at hz
  have test : (addr s.regs.gpr[{s.base}] 0 == addr s.regs.gpr[{s.base}] xs.length) =
      (xs.length == 0) := by
    rw [addr,addr,Loop.cursorEq _ (Nat.zero_le _) inp.low]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,beq_iff_eq,eq_comm]
  obtain ⟨dst,r4,stop,out,h4⟩ := Loop.latch (P := dataScope s xs) (t := t) (s := s)
    l good det 3 {s.exit} {_fields(rows,3)} (xs.length == 0) rfl (by decide +kernel)
    aw sw rfl (hz.trans test)
  refine ⟨dst,((r1.append r2).append r3).append r4,stop,
    ⟨g2,⟨out.1,out.2.1,out.2.2.1,trivial,out.2.2.2.2⟩,?_,?_,he,hp⟩,
    ((h1.append h2).append h3).append h4⟩
  · intro j hj kept
    simp [g2,g,Vector.getElem_setIfInBounds,{_unchanged(a,p)}]
  · simp [g2]"""


def iteration(rows, s, preserve_from):
    from .array_machine import _timed, _record, _unchanged, _fields
    checked(rows, s, preserve_from)
    p, end, a, x = s.cursor, s.limit, s.accumulator, s.element
    return f"""  rintro u start ⟨g,snap,preserved,value,limit,cursor⟩
  let b := addr s.regs.gpr[{s.base}] i
  let sp := s.regs.SP_EL0
  let V := (initial s).V
  have ld := LoadPost.step good det (s₀ := s) (g := g) (sp := sp) (fl := none)
    (V := V) (b := b) (scope := dataScope s xs) {_fields(rows,4)} xs[i]
    (l.code 4 (by decide)) (l.code 5 (by decide)) (continues_of_ok (by decide +kernel))
    (by decide +kernel) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (by exact cursor) (by intro h; contradiction)
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (inp.read i hi)
    (l.planAt 4 (by decide)) (by decide) (inp.span hi)
  obtain ⟨v,r1,av,lv,h1⟩ := ld u start snap
  let g1 := Transfer.postG g {x} {p} xs[i] b 8
{_timed(rows, 5, "mix", "g1", "sp", "V")}
  have hx := Scalar.xorX g1 {x} {a} {a} (by decide) (by decide)
  change _ = g1[{a}] ^^^ g1[{x}] at hx
  have ha : g1[{a}] = acc := by
    simpa [g1,Transfer.postG,Vector.getElem_setIfInBounds] using value
  have he : g1[{x}] = xs[i] := by
    simp only [g1,Transfer.postG,Vector.getElem_setIfInBounds,Transfer.loadX] <;> rfl
  rw [ha,he] at hx
  rw [hx] at mix
  obtain ⟨w,_,r2,aw,lw⟩ := mix v av lv
{_record("h2", 5, "av", "r2")}
  let g2 := g1.setIfInBounds {a} (acc ^^^ xs[i])
{_timed(rows, 6, "cmp", "g2", "sp", "V")}
  rw [Vector.setIfInBounds_eq_of_size_le (by decide)] at cmp
  obtain ⟨z,_,r3,az,lz⟩ := cmp w aw lw
{_record("h3", 6, "aw", "r3")}
  let t : StateSnap := ⟨g2,sp,some
    (AddSubShift.result true true {_fields(rows,6)} (KitL1.onGpr g2)).2,V⟩
  have hp : g2[{p}] = addr s.regs.gpr[{s.base}] (i+1) := by
    simp [g2,g1,Transfer.postG,Vector.getElem_setIfInBounds,b,addr,Nat.mul_add,
      BitVec.ofNat_add,BitVec.add_assoc]
  have hl : g2[{end}] = addr s.regs.gpr[{s.base}] xs.length := by
    simpa [g2,g1,Transfer.postG,Vector.getElem_setIfInBounds] using limit
  have hn := Loop.neFlag (Loop.cmpZero g2 {p} {end} (by decide) (by decide))
  change _ = (!(g2[{end}] == g2[{p}])) at hn
  have swap : (g2[{end}] == g2[{p}]) = (g2[{p}] == g2[{end}]) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,beq_iff_eq,eq_comm]
  rw [swap,hp,hl] at hn
  have test : (!(addr s.regs.gpr[{s.base}] (i+1) == addr s.regs.gpr[{s.base}] xs.length)) =
      decide (i+1 < xs.length) := by
    rw [addr,addr,Loop.cursorEq _ hi inp.low]
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  obtain ⟨dst,r4,stop,out,h4⟩ := Loop.latch (P := dataScope s xs) (t := t) (s := s)
    l good det 7 {s.head} {_fields(rows,7)} (decide (i+1 < xs.length)) rfl (by decide +kernel)
    az lz rfl (hn.trans test)
  simp only [decide_eq_true_eq] at stop
  refine ⟨dst,((r1.append r2).append r3).append r4,stop,
    ⟨g2,⟨out.1,out.2.1,out.2.2.1,trivial,out.2.2.2.2⟩,?_,?_,hl,hp⟩,
    ((h1.append h2).append h3).append h4⟩
  · intro j hj kept
    simpa [g2,g1,Transfer.postG,Vector.getElem_setIfInBounds,
      {_unchanged(a,p,x)}] using preserved j hj kept
  · simp [g2]"""
