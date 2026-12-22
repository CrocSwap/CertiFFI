# SPDX-License-Identifier: Apache-2.0
"""Recover the parent frame from the very same point run at an incoming BL."""


def emit_point_return(name, pc, plan, children, extra, look, pre, ready, *, move):
    """Require explicit placements so a parent can restrict its recording plan."""
    child = children[0]
    width = plan.spec.buffers[0].size
    rows = "".join(f"\n    (rows{n} : Standalone.{n}.Placed plan)" for n in children)
    args = " ".join("rows"+n for n in children)
    laws = "" if move else "\n    [FL : FieldLaw Fp] (compat : FpCompat FL) (fermat : FermatP)"
    params = "" if move else " compat fermat"
    fields = "" if move else f" fields_{pc}"
    source = "  obtain ⟨a,ha⟩ := h.memory.gejValue h.span1"
    if move:
        source += """
  obtain ⟨r,hr⟩ := h.memory.gejValue h.span0
  have bot : s.regs.SP_EL0 - 48#64 = z.stack := by rw [h.sp,BitVec.add_sub_cancel]
  have input := EC.gejCmovBudget (E := E) (s := s)
    (by rw [bot]; exact h.budget)
    (h.memory.moveBuffers h.span0 h.span1 h.alias0_1 h.writeSlice0)
    (by rw [bot]; exact h.apart0.flip.disjoint h.span0 h.frame)
    (by rw [bot]; exact h.apart1.flip.disjoint h.span1 h.frame)
    (by rw [EC.gprAt_eq_getElem (i := 30) (by decide),h.lr,lr]; exact ⟨_,mem⟩)"""
    proof = "⟨input,hr,ha⟩" if move else "ha"
    vals = " (r := r) (a := a)" if move else ""
    return f"""
theorem chainReturn_{pc} {{E : Env}} {{P : VA → Prop}} {{plan : AccessPlan}}
    {{u s : State}} {{imm : BitVec 26}} {{z : Standalone.{child}.Args}}{laws}
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (lr : z.lr = pc_{pc} + 4#64) (h : Standalone.{child}.Ready E P z s){extra}{rows}
    (bp : BlPost u s imm) (start : At E (Standalone.{child}.Live.loc 0) s) :
    ∃ n t, Run E n s t ∧ At E z.lr t ∧ ReturnsN E P z.p0 z.stack {width} {plan.depth} u t ∧
      Recorded plan E P n s t := by
  have mem := code _ _ continuation_{pc}
  have post : E.code (pc_{pc} + 4#64 + 4#64) ({name}.words {pc+2}) := by
    unfold pc_{pc}
    rw [BitVec.add_assoc,BitVec.add_assoc]
    exact code _ _ (Standalone.{name}.textCode {pc+2} (by decide))
{source}
{look}
  obtain ⟨n,t,run,atLR,⟨mapped,result⟩,log⟩ :=
    Standalone.{child}.sameRun (B := {pre}){vals}{params} k good det code
      (by rw [lr]; exact clear_{pc}) away_{pc}{fields}
      (by rw [lr]; decide +kernel) (by rw [lr]; decide +kernel) (by rw [lr]; exact ⟨_,mem⟩)
      {args}
      (by rw [lr]; exact look) {ready} h {proof} start
  exact ⟨n,t,run,atLR,ReturnsN.ofEC bp mapped h.sp result.2.1 result.2.2,log⟩
"""
