# SPDX-License-Identifier: Apache-2.0
"""Apply a binary limb contract to a placed pair-access leaf on the reached state."""
from .program import program
import re

from .encodings import require
from .function_entry import lean_header, _camel_name
from .function_spills import access
from .function_limb_test import emit_limb_test
from .function_scalar_bytes import byte_shape, emit_byte_leaf
from .function_limb_half import emit_half_leaf, half_shape


def _order(plan, rows):
    """Order stack/data separation premises by the reads that consume them."""
    spec = plan.spec
    require(plan.depth == spec.frame and spec.frame % 16 == 0 and len(plan.blocks) == 1
            and not plan.calls and not spec.loops and not spec.scalars,
            "need a straight scalar leaf")
    require([(b.reg, b.size, b.align, b.mode, b.active) for b in spec.buffers] ==
            [(0,32,8,"w","True"), (1,32,8,"r","True"), (2,32,8,"r","True")],
            "expected binary limb windows")
    stores, reads, sep = [], [], []
    for row in rows[:plan.returns[0]]:
        if not row.tag.startswith(("ld", "st")):
            continue
        require(row.tag in ("ldp", "ldpPost", "stp", "stpPre"), "expected register pairs")
        r, off, _ = access(row)
        if row.tag.startswith("st"):
            stores.append((r, off))
        else:
            if r != 31:
                reads.append((r, off))
            for w, j in stores:
                if w == 31 and r != 31:
                    sep.append((r,j,off,False))
                elif w != 31 and r == 31:
                    sep.append((w,off,j,True))
    require([j for r,j in stores if r == 31] == list(range(0, spec.frame, 16))
            and [j for r,j in stores if r != 31] == [0,16]
            and all(r in (0,31) for r,_ in stores), "unsupported store order")
    inputs = list(dict.fromkeys(r for r,_ in reads))
    require(sorted(reads) == [(1,0),(1,16),(2,0),(2,16)], "incomplete limb reads")
    return inputs, sep


def limb_prelude(spec, ns, imports, inputs):
    """Share operand witnesses and frame facts across scalar limb shapes."""
    header = lean_header().replace(f"public import {program().card}.WindowFacts",
                            "\n".join("public import " + m for m in imports))
    subst = {b.name:f"z.p{b.reg}" for b in spec.buffers}
    pre, post = (re.sub(r"\w+", lambda m: subst.get(m[0],m[0]), term)
                 for term in (spec.pre, spec.post))
    values = [b.name.removesuffix("Ptr") for b in spec.buffers[1:]]
    require(values == inputs, "unexpected operand names")
    text = header + f"""
namespace {ns}
open CertiFFI.Card.Entry CertiFFI.Math.Limbs4 Scalar Scalar.Math OSWitness.Linux
open CertiFFI.Card.Rules.Release.Export KitMem IsaWitness.Release.Export.KitMem SvebM1b IsaWitness.Std.Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
variable {{E : Env}} {{P : VA → Prop}} {{z : Args}} {{s₀ : State}} {{plan : AccessPlan}}

private theorem readPair {{p : VA}} (mapped : Mapped P s₀) (span : SpanAt P p 32 8) :
    ∃ a, CtScInv.Reads s₀ (el0ReadByte? (seeReset s₀)) p a := by
  obtain ⟨x,y,l⟩ := mapped.pair (span.subspan 0 (m := 16) (d := 8)
    (by decide) rfl (by decide) (by decide))
  obtain ⟨u,v,h⟩ := mapped.pair (span.subspan 16 (m := 16) (d := 8)
    (by decide) rfl (by decide) (by decide))
  exact ⟨⟨x,y,u,v⟩,by simpa using l,h⟩

private theorem untouched {{V : CertiFFI.Card.Walk.Bytes}} {{p q : VA}} {{n : Nat}}
    {{f : Nat → BitVec 8}} (away : ¬ InFoot p n q) : patch V p n f q = V q := by
  unfold patch
  apply ite_eq_right
  intro hit
  apply away
  refine ⟨(q-p).toNat,hit,?_⟩
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,show p + (q-p) = q by bv_omega]
  <;> rfl
"""
    return text, pre, post


OUTPUT = """  have dst : CtScInv.Output E s₀ z.p0 := by
    have hi : SpanAt P (z.p0 + 16#64) 16 8 := h.span0.subspan 16
      (by decide) rfl (by decide) (by decide)
    exact ⟨by simpa using h.writeSlice0 0 16 (by decide),beq_iff_eq.mpr h.span0.aligned,
      h.writeSlice0 16 16 (by decide),beq_iff_eq.mpr hi.aligned⟩
"""


def limb_bounds(spec, values):
    """A bounded contract consumes the caller's two reads, not fresh values.

    The leading bounds in the functional description are supplied by the
    caller's existing arithmetic proof. Ready and leafExact stay unconditional.
    """
    bounds = re.findall(r"\b(\w+)\.val\s*<\s*scN\b", spec.pre)
    if bounds:
        require(bounds == values and spec.pre.startswith("fun s => " + "".join(
            f"{v}.val < scN ∧ " for v in values)), "unsupported scalar bounds")
    return bounds


def emit_scalar_leaf(plan, rows, source):
    """Bind the described pre/post, snapshot frame and RET to one actual record."""
    if byte_shape(plan.spec):
        return emit_byte_leaf(plan, rows, source, limb_prelude, OUTPUT)
    if half_shape(plan.spec):
        return emit_half_leaf(plan, rows, source, limb_prelude, OUTPUT, limb_bounds(plan.spec, ["a"]))
    if plan.spec.result == ("x0",):
        return emit_limb_test(plan, rows, source)
    inputs, sep = _order(plan, rows)
    spec = plan.spec
    name = _camel_name(spec.symbol)
    module, decl = source
    require(module == f"Scalar.{name}" and decl == f"{module}.{spec.symbol}_contract",
            "expected the scalar contract from the adapter inventory")
    ns = f"{program().card}.Standalone.{name}"
    end, = plan.returns
    size = spec.frame
    slots = list(range(0, size, 16))
    imports = [f"{ns}Leaf", f"{ns}Live", f"{program().card}.RecordedReturn",
               f"{program().kernel}.Scalar.InvFrame", f"{program().kernel}.{module}",
               "CertiFFI.Card.Entry.Consume", "CertiFFI.Card.Entry.ReachedAccess"]
    values = ["a","b"]
    bounded = limb_bounds(spec, values)
    witnesses = ""
    read = """  obtain ⟨a,ra⟩ := readPair h.memory h.span1
  obtain ⟨b,rb⟩ := readPair h.memory h.span2
"""
    if bounded:
        witnesses = """
    (a b : Limbs4) (ra : CtScInv.Reads s₀ (el0ReadByte? (seeReset s₀)) z.p1 a)
    (rb : CtScInv.Reads s₀ (el0ReadByte? (seeReset s₀)) z.p2 b)
    (ha : a.val < scN) (hb : b.val < scN)"""
        read = ""
    text, pre, post = limb_prelude(spec, ns, imports, values)
    if slots:
        text += """
private theorem separated {p q : VA} (ap : Apart p 16 q 16)
    (l : p.toNat + 16 ≤ 2^55) (r : q.toNat + 16 ≤ 2^55) :
    Scalar.CtScMul.Disjoint64 p 16 q 16 := by
  intro j hj
  unfold Apart at ap
  rw [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega
"""
    text += f"""
def Input (E : Env) (z : Args) (s₀ : State) (a b : Limbs4) : Prop :=
  let g := s₀.regs.gpr
  let sp := s₀.regs.SP_EL0
  let fl : Option (BitVec 4) := none
  let V := el0ReadByte? (seeReset s₀)
  ({pre}) s₀

def Result (z : Args) (s₀ : State) (a b : Limbs4) : State → Prop :=
  let g := s₀.regs.gpr
  let sp := s₀.regs.SP_EL0
  let V := el0ReadByte? (seeReset s₀)
  {post}

abbrev Placed (plan : AccessPlan) := ∀ i < {name}.count,
    plan (Live.loc i) = some ({name}.operands i,8)

theorem liveReturn {{u : State}} {{imm : BitVec 26}}
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (h : Ready E P z s₀) (clear : Live.Clear z.lr)
    (low : z.lr.toNat < 2^55) (cont : ∃ w, E.code z.lr w) (rows : Placed plan){witnesses}
    (bl : BlPost u s₀ imm) (start : At E (Live.loc 0) s₀) :
    ∃ {"" if bounded else "a b "}v t, Input E z s₀ a b ∧ Run E {end} s₀ v ∧ At E (Live.loc {end}) v ∧
      Result z s₀ a b v ∧ Run E 1 v t ∧ At E z.lr t ∧
      Returns E P z.p0 z.stack {size} u t ∧ Recorded plan E P ({end}+1) s₀ t := by
  let g := s₀.regs.gpr
  let sp := s₀.regs.SP_EL0
  let V := el0ReadByte? (seeReset s₀)
  have initial : atState s₀ g sp none V s₀ := ⟨.refl _,rfl,rfl,trivial,fun _ _ => rfl⟩
{read}{OUTPUT}  have walk : ∃ t, Run E {end} s₀ t ∧ At E (Live.loc {end}) t ∧
      (Mapped P t ∧ t.regs.gpr[30] = z.lr) ∧
      Recorded (omitPC plan (Live.loc {end})) E P {end} s₀ t := by
    refine leafExact (base {name}.listing) good det (Live.code code) ?_ s₀ start h
    intro i hi
    have ne : Live.loc i ≠ Live.loc {end} :=
      (by by_distance : ∀ j : Fin {end}, Live.loc j.val ≠ Live.loc {end}) ⟨i,hi⟩
    exact (omitPC_away plan ne).trans (rows i (Nat.lt_trans hi (by decide)))
"""
    for i in slots:
        text += f"""  have bot{i} : sp + (-{size-i}#64) = z.stack + {i}#64 := by
    unfold sp
    rw [h.sp]
    bv_omega
  have w{i} : WriteNormalOK (stopAt E z.lr) s₀ (sp + (-{size-i}#64)) 16 := by
    rw [bot{i}]
    exact (h.budget.write {i} 16 (by decide)).stopped z.lr
"""
    for r, j in sorted({(r, j) for r, _, j, _ in sep}):
        text += f"""  have data{r}_{j} : SpanAt P (z.p{r} + {j}#64) 16 8 :=
    h.span{r}.subspan {j} (by decide) rfl (by decide) (by decide)
"""
    for ix, (r, i, j, rev) in enumerate(sep):
        address = f"(z.p{r} + {j}#64)" if j else f"z.p{r}"
        text += f"""  have sep{ix} : Scalar.CtScMul.Disjoint64 (sp + (-{size-i}#64)) 16 {address} 16 := by
    have ap := h.apart{r}.subwindows h.frame h.span{r} {i} {j} (u := 16) (v := 16)
      (by decide) (by decide)
    rw [← bot{i}] at ap
    simpa using separated ap w{i}.access.low data{r}_{j}.low
"""
    args = []
    if slots:
        args.append(f"(by unfold sp; rw [h.sp]; exact h.budget.alignBits {size//16} (by decide))")
        args.extend(f"w{i}" + (".toWriteOK" if i == 0 else "") for i in slots)
        for prop in ("normal","access.low"):
            args.extend(f"w{i}.{prop}" for i in slots)
    args.extend(f"(CtScInv.revDisj sep{i})" if rev else f"sep{i}"
                for i, (_,_,_,rev) in enumerate(sep))
    for r in inputs:
        # Instruction order does not determine the order of contract binders.
        v = values[r-1]
        args.extend(f"(hRead{v.upper()}{half} := r{v}.{half.lower()})"
                    for half in ("Lo", "Hi"))
    args.extend(["(dst.lo.stopped z.lr)", "dst.al", "(dst.hi.stopped z.lr)", "dst.ah"])
    proofs = "\n    ".join(" ".join(args[i:i+4]) for i in range(0,len(args),4))
    text += f"""  obtain ⟨g',fl',saved,body⟩ := {decl} (stopAt E z.lr)
    (stopAt_safe good _) (stopAt_det det _) s₀ (base {name}.listing) (clear.code code)
    g sp none V z.p0 z.p1 z.p2 a b{" ha hb" if bounded else ""} h.reg0 h.reg1 h.reg2
    {proofs}
  have site : RetSite E (Live.loc {end}) z.lr := ⟨Live.lookup code {end} (by decide),cont,low⟩
  have row : plan (Live.loc {end}) = some (.ret retX30Fields,8) := rows {end} (by decide)
  obtain ⟨v,t,run,cur,value,last,out,ret,log⟩ :=
    fieldReturnAt (d := z.p0) (p := z.stack) (n := {size}) k good det site
      (clear.here 0 (by decide)) (clear.here {end} (by decide)) row bl start walk body initial
      (fun _ q => q.2.2.1) (by
        intro v q i hi ge
        rw [q.2.1]
        exact saved i hi ge) (by
        intro v q x lowX away stk
        rw [← IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset v,q.2.2.2.2 x lowX]
        unfold Scalar.{name}.patchLimbs4
        rw [untouched (disj_sub_window (off := 16) (subSize := 16) (by decide) away)]
        rw [untouched (p := z.p0) (n := 16) (q := x) (by simpa using disj_sub_window (off := 0) (subSize := 16) (by decide) away)]
"""
    if slots:
        text += f"        unfold Scalar.{name}.patchStack{size}\n"
        for i in reversed(slots):
            text += f"""        rw [bot{i},untouched (disj_sub_window (off := {i}) (subSize := 16) (by decide) stk)]
"""
    text += f"""        unfold V
        rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset])
  refine ⟨{"" if bounded else "a,b,"}v,t,⟨{"ha,hb," if bounded else ""}h.reg0,dst,h.reg1,ra,h.reg2,rb,initial⟩,run,cur,
    ⟨g',fl',⟨value.2.2.1,?_⟩,value⟩,last,out,ret,log⟩
  intro i hi ge
  rw [value.2.1]
  exact saved i hi ge

theorem internalReturn {{u : State}} {{imm : BitVec 26}}
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (h : Ready E P z s₀) (clear : Live.Clear z.lr)
    (low : z.lr.toNat < 2^55) (cont : ∃ w, E.code z.lr w) (rows : Placed plan){witnesses}
    (bl : BlPost u s₀ imm) (start : At E (Live.loc 0) s₀) :
    ∃ n t, Run E n s₀ t ∧ At E z.lr t ∧ Returns E P z.p0 z.stack {size} u t ∧
      Recorded plan E P n s₀ t := by
  obtain ⟨{"" if bounded else "_,_,"}v,t,_,run,_,_,last,out,ret,log⟩ :=
    liveReturn k good det code h clear low cont rows{" a b ra rb ha hb" if bounded else ""} bl start
  exact ⟨{end}+1,t,run.append last,out,ret,log⟩

end {ns}
end
"""
    return text
