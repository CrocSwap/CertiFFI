# SPDX-License-Identifier: Apache-2.0
"""Bind the trial's indexed move, selector and child arguments to call loops."""
from generate import PROGRAM, require
from walk_gen.safety.call_binding import bind_child
from call_start import projections
from walk_gen.ct0 import _camel_name
from walk_gen.safety import loop_child, loop_guard, loop_ready, loop_schedule
from walk_gen.safety.loop_scalar import emit_value


INTERFACE = loop_child.LoopInterface(
    PROGRAM, "CT0Route.Context", "EnvelopePlan.access",
    (f"{PROGRAM.card}.PointReturn", f"{PROGRAM.card}.PlacementFacts"),
    ("CertiFFI.Math.Limbs4 FE OSWitness.Machine",),
)


def _move(plan):
    spec = plan.spec
    require([(b.reg, b.size, b.mode, b.align) for b in spec.buffers] ==
            [(0, 72, "rw", 8), (1, 72, "r", 8)] and plan.depth == 48
            and [(a.reg, a.bits) for a in spec.scalars] == [(2, 64)],
            "unregistered indexed move")
    return f"""private theorem moveValue{_camel_name(spec.symbol)} {{P : VA → Prop}} {{v : State}} {{p : VA}}
    (h : Mapped P v) (span : SpanAt P p 72 8) : ∃ a, EC.GeMemAt v p a := by
  obtain ⟨x,hx⟩ := h.value (p := p) (span.subspan 0 (by decide) (by simp) (by decide) (by decide))
  obtain ⟨y,hy⟩ := h.value (span.subspan 32 (by decide) rfl (by decide) (by decide))
  obtain ⟨b,hb⟩ := h.word (span.subspan 64 (by decide) rfl (by decide) (by decide))
  exact ⟨⟨x,y,b⟩,hx,hy,hb⟩

private theorem aligned{_camel_name(spec.symbol)} {{P : VA → Prop}} {{p : VA}}
    (h : SpanAt P p 8 8) : Mem.Store.isAligned p 8 = true := by
  unfold Mem.Store.isAligned
  have := h.aligned
  simp <;> omega

"""


def _input(child, owner, w, following, placed):
    require(following.tag == "addImm" and following.fields[1] < 31,
            "requires a checked single-step continuation")
    fields = ", ".join(map(str, following.fields))
    return f"""  have code := Standalone.linkedCode Shared.args
  have stk : v.regs.SP_EL0 - 48#64 = a.stack := by rw [input.sp,BitVec.add_sub_cancel]
  have r : SpanAt P (a.p0 + 64#64) 8 8 :=
    input.span0.subspan 64 (by decide) rfl (by decide) (by decide)
  have q : SpanAt P (a.p1 + 64#64) 8 8 :=
    input.span1.subspan 64 (by decide) rfl (by decide) (by decide)
  have pre : EC.GeCmovPre env 0 (EC.CmovAccess env) a.p0 a.p1 v := by
    apply EC.geCmovBudget
    · rw [stk]; exact input.budget
    · exact input.memory.moveBuffers input.span0 input.span1 input.alias0_1 input.writeSlice0
    · rw [stk]; exact input.apart0.flip.disjoint input.span0 input.frame
    · rw [stk]; exact input.apart1.flip.disjoint input.span1 input.frame
    · exact input.writeSlice0 64 8 (by decide)
    · exact aligned{child} r
    · exact aligned{child} q
    · exact fun j hj => input.memory.normal _ (q.covers j hj)
    · rw [EC.gprAt_eq_getElem (i := 30) (by decide),input.lr]
      exact fetch
  obtain ⟨x,hx⟩ := moveValue{child} input.memory input.span0
  obtain ⟨y,hy⟩ := moveValue{child} input.memory input.span1
  have entry : Standalone.{child}.Input env a v x y := ⟨pre,hx,hy⟩
  have resume := code _ _ (Standalone.{owner}.textCode {w+1} (by decide))
  have after := code _ _ (Standalone.{owner}.textCode {w+2} (by decide))
  have step := Timed.addGpr Standalone.safe Standalone.det ⟨{fields}⟩ resume after
    (continues_of_ok (by decide +kernel)) (by decide +kernel)
    (by rw [BitVec.add_assoc] <;> rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have cont : a.lr = Standalone.{owner}.Live.loc {w+1} := lr.trans next
  have away := Standalone.{owner}.Live.childClear_{child} {w+2} (by decide)
  obtain ⟨m,d,path,back,⟨mapped,answer⟩,record⟩ :=
    Standalone.{child}.sameRun (plan := mask) Shared.k Standalone.safe Standalone.det code
      clear away (by rw [cont]; decide +kernel) low fetch
      {placed}
      (by rw [cont]; exact step) input entry atV
  have ret : ReturnsN env P a.p0 a.stack 72 48 u d :=
    ReturnsN.ofEC bp mapped input.sp answer.2.1 answer.2.2
  rw [lr] at back
  exact ⟨m,d,path,back,⟨ret,x,y,entry,answer⟩,record⟩"""


def _indexed(plan, child, owner, word, following, placed):
    relation = f"""ReturnsN env P a.p0 a.stack 72 48 u d ∧
    ∃ x y, Standalone.{child}.Input env a s₀ x y ∧ Standalone.{child}.Result a s₀ x y d"""
    return loop_child.CountedChild("Move", _move(plan), relation,
                                   _input(child, owner, word, following, placed))


def _selector(rows, snapshots, j, inputs, selector):
    require(selector == 1, "expected the table selector in X1")
    values = "if BitVec.ofNat 64 (i+1) == idx then 1#64 else 0#64"
    proof, _ = emit_value(rows, snapshots, j, inputs=inputs)
    return values, proof + f"""
  have eqX{j} : t.g[{j}] = ({values.replace('idx','z.x1')}) + BitVec.ofInt 64 (0 + 0 * (i : Int)) := by
    rw [Int.zero_mul, Int.zero_add, show BitVec.ofInt 64 0 = 0#64 by rfl, BitVec.add_zero]
    have bound := h.domain1
    exact scalar.trans (Scalar.equalityBit (BitVec.ofNat 64 (i+1)) z.x1 (by rw [BitVec.toNat_ofNat]; omega) (by omega))
"""


def _bind(row, child, parent):
    return bind_child(row, child, projections(parent.spec, parent.depth))


def emit_guard(data, row, registered):
    return loop_guard.emit(PROGRAM, data, row, registered)


def emit_ready(c, data, row):
    return loop_ready.emit(INTERFACE, c, data, row, project_value=_selector)


def emit_child(row, plans, specs):
    return loop_child.emit(INTERFACE, row, plans, specs, bind=_bind, counted=_indexed)


def emit(data, row, keeps, schedules, specs):
    return loop_schedule.emit(INTERFACE, data, row, keeps, schedules, specs)
