# SPDX-License-Identifier: Apache-2.0
"""Emit recorded entry and single-iteration proof bodies for a scalar sum.

The consumer supplies the layout and input predicates, the frame predicate
and the no-data recording lemma. All operand fields come from decoded rows.
"""
from ..encodings import require
from .array_instance import _supported
from .array_shape import recognize


def _check(rows, s, preserve_from):
    _supported(s)
    require(recognize(rows) == (s,), "loop binding does not match decoded listing")
    require(max(s.cursor, s.counter, s.accumulator, s.element) < preserve_from <= 31,
            "loop writes a preserved register")
    require(s.cursor_init == 0 and s.init == 1, "expected cursor copy before zeroing")
    require(rows[s.cursor_init].fields == (1, 0, s.base, 0, 31, s.cursor)
            and rows[s.init].tag == "movz" and rows[s.init].fields == (1, 0, 0, s.accumulator)
            and rows[s.update].fields == (1, 0, s.element, 0, s.accumulator, s.accumulator)
            and rows[s.decrement].fields == (1, s.counter, s.counter, 1, 0),
            "unsupported setup, reduction or subtract operands")


def _fields(rows, i):
    return "⟨" + ",".join(map(str, rows[i].fields)) + "⟩"


def _timed(rows, i, name, regs, sp, view):
    step = {"orr": "Orr", "movz": "Movz", "addShift": "AddShift",
            "subsImm": "SubsImm"}[rows[i].tag]
    side = "" if step == "SubsImm" else " (by decide)"
    return f"""  have {name} := step{step}Timed good det (s₀ := s) (g := {regs})
    (sp := {sp}) (fl := none) (V := {view})
    {_fields(rows, i)} (l.code {i} (by decide)) (l.code {i+1} (by decide))
    (continues_of_ok (by decide +kernel)) (by decide +kernel) (by simp [Layout.pc, BitVec.add_assoc])
    (by decide +kernel) rfl{side}"""


def _record(name, word, start, run):
    return f"""  have {name} := recordReg (P := dataScope s xs) l det (i := {word}) (by decide) {start} {run}
    (by decide +kernel) (by decide +kernel) rfl"""


def _unchanged(*registers):
    return ",".join(f"show {r} ≠ j by omega" for r in sorted(registers))


def emit_entry(rows, shape, *, preserve_from):
    s = shape
    _check(rows, s, preserve_from)
    return f"""  intro src start eq
  subst src
{_timed(rows, s.cursor_init, "mov", "s.regs.gpr", "s.regs.SP_EL0", "(initial s).V")}
  rw [Transfer.copyX _ _ _ (by decide)] at mov
  obtain ⟨u, _, run, atU, post⟩ := mov s start (startSnap s)
{_record("log", s.cursor_init, "start", "run")}
  let g := s.regs.gpr.setIfInBounds {s.cursor} s.regs.gpr[{s.base}]
{_timed(rows, s.init, "zero", "g", "s.regs.SP_EL0", "(initial s).V")}
  rw [Transfer.zeroX] at zero
  obtain ⟨v, _, run2, atV, post2⟩ := zero u atU post
{_record("log2", s.init, "atU", "run2")}
  let t : StateSnap := {{ initial s with g := g.setIfInBounds {s.accumulator} {s.zero} }}
  have cnt : t.g[{s.counter}].toNat = xs.length := by
    simpa [t,g,Vector.getElem_setIfInBounds] using inp.len
  obtain ⟨w,run3,atW,snap,log3⟩ := Loop.guardStep (P := dataScope s xs) (t := t)
    (s := s) l good det {s.guard} {s.exit} {_fields(rows, s.guard)} (xs.length == 0) rfl (by decide +kernel) atV post2
    (Loop.zero64 _ {s.counter} (by decide) cnt)
  refine ⟨w,(run.append run2).append run3,atW,⟨t.g,snap,?_,?_,cnt,?_⟩,(log.append log2).append log3⟩
  · intro j hj kept
    simp [t,g,Vector.getElem_setIfInBounds,{_unchanged(s.accumulator, s.cursor)}]
  · simp [t,Vector.getElem_setIfInBounds]
  · simp [t,g,addr,Vector.getElem_setIfInBounds]"""


def emit_iteration(rows, shape, *, preserve_from):
    s = shape
    _check(rows, s, preserve_from)
    rd, rn, rt = s.accumulator, s.cursor, s.element
    return f"""  rintro u start ⟨g,snap,preserved,value,count,cursor⟩
  let b := addr s.regs.gpr[{s.base}] i
  let sp := s.regs.SP_EL0
  let V := (initial s).V
  have ld := LoadPost.step good det (s₀ := s) (g := g) (sp := sp) (fl := none)
    (V := V) (b := b) (scope := dataScope s xs) {_fields(rows, s.load)} xs[i]
    (l.code {s.load} (by decide)) (l.code {s.update} (by decide)) (continues_of_ok (by decide +kernel))
    (by decide +kernel) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (by exact cursor) (by intro h; contradiction)
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (inp.read i hi)
    (l.planAt {s.load} (by decide)) (by decide) (inp.span hi)
  obtain ⟨v,r1,av,lv,h1⟩ := ld u start snap
  let g1 := Transfer.postG g {rt} {rn} xs[i] b {s.stride}
{_timed(rows, s.update, "add", "g1", "sp", "V")}
  have sum := Transfer.loadAdd g {rt} {rn} {rd} {rd} xs[i] b {s.stride} (by decide) (by decide) (by decide) (by decide) (by decide)
  change _ = g[{rd}] + xs[i] at sum
  rw [value] at sum
  rw [sum] at add
  obtain ⟨w,_,r2,aw,lw⟩ := add v av lv
{_record("h2", s.update, "av", "r2")}
  let g2 := g1.setIfInBounds {rd} (acc + xs[i])
  let x : AddSubImm.Fields := {_fields(rows, s.decrement)}
  let regs := snapRegs (site img {s.decrement}) g2 sp 0#4
  have cnt : (KitL1.op64U x.Rn regs).toNat = xs.length - i := by
    change g2[{s.counter}].toNat = _
    simpa [g2,g1,Transfer.postG,Vector.getElem_setIfInBounds] using count
  obtain ⟨dec,test⟩ := Loop.countdown64 x regs hi rfl (by rfl) cnt
{_timed(rows, s.decrement, "sub", "g2", "sp", "V")}
  obtain ⟨z,_,r3,az,lz⟩ := sub w aw lw
{_record("h3", s.decrement, "aw", "r3")}
  let t : StateSnap := ⟨g2.setIfInBounds {s.counter} (KitL1.addSubImmU true x regs).1,sp,
    some (KitL1.addSubImmU true x regs).2,V⟩
  obtain ⟨dst,r4,stop,out,h4⟩ := Loop.latch (P := dataScope s xs) (t := t) (s := s)
    l good det {s.latch} {s.head} {_fields(rows, s.latch)} (decide (i+1 < xs.length)) rfl (by decide +kernel)
    az lz rfl test
  simp only [decide_eq_true_eq] at stop
  refine ⟨dst,((r1.append r2).append r3).append r4,stop,
    ⟨t.g,⟨out.1,out.2.1,out.2.2.1,trivial,out.2.2.2.2⟩,?_,?_,?_,?_⟩,
    ((h1.append h2).append h3).append h4⟩
  · intro j hj kept
    simpa [t,g2,g1,Transfer.postG,Vector.getElem_setIfInBounds,
      {_unchanged(rd, s.counter, rt, rn)}] using preserved j hj kept
  · simp [t,g2,Vector.getElem_setIfInBounds]
  · simp only [t,Vector.getElem_setIfInBounds_self (by decide : {s.counter} < 31),dec,BitVec.toNat_ofNat]
    have := s.regs.gpr[{s.counter}].isLt
    have := inp.len
    omega
  · simp [t,g2,g1,Transfer.postG,Vector.getElem_setIfInBounds,b,addr,Nat.mul_add,
      BitVec.ofNat_add,BitVec.add_assoc]"""
