# SPDX-License-Identifier: Apache-2.0
"""Join a byte buffer and a four-limb window on the placed, mixed-width leaf."""
from .program import program
from .encodings import require
from .function_entry import _camel_name


def byte_shape(spec):
    return any(b.align == 1 for b in spec.buffers)


def emit_byte_leaf(plan, rows, source, prelude, output):
    spec = plan.spec
    name = _camel_name(spec.symbol)
    module, decl = source
    end, = plan.returns
    require(module == f"Scalar.{name}" and decl == f"{module}.{spec.symbol}_contract",
            "expected the scalar contract from the adapter inventory")
    incoming = spec.buffers[1].align == 1
    require(not plan.depth and not spec.frame and not spec.scalars and not spec.loops
            and not plan.calls and len(plan.blocks) == 1 and len(rows) == end + 1
            and spec.result == (("rPtr","x0") if incoming else ("rPtr",))
            and [(b.reg,b.size,b.align,b.mode,b.active) for b in spec.buffers] ==
            [(0,32,8 if incoming else 1,"w","True"),(1,32,1 if incoming else 8,"r","True")],
            "expected a byte and a limb window")
    ns = f"{program().card}.Standalone.{name}"
    imports = [f"{ns}Leaf", f"{ns}Live", f"{program().card}.RecordedReturn",
               f"{program().kernel}.Scalar.InvFrame", f"{program().kernel}.{module}",
               "CertiFFI.Card.Entry.Consume", "CertiFFI.Card.Entry.ReachedAccess"]
    if incoming:
        imports.append(f"{program().kernel}.ECDSA.ReadScalar")
    text, pre, post = prelude(spec, ns, imports, ["in" if incoming else "a"])
    x, ty = ("bs","Vector (BitVec 8) 32") if incoming else ("a","Limbs4")
    text += f"""
def Input (E : Env) (z : Args) (s₀ : State) ({x} : {ty}) : Prop :=
  let g := s₀.regs.gpr
  let sp := s₀.regs.SP_EL0
  let fl : Option (BitVec 4) := none
  let V := el0ReadByte? (seeReset s₀)
  ({pre}) s₀

def Result (z : Args) (s₀ : State) ({x} : {ty}) : State → Prop :=
  let g := s₀.regs.gpr
  let sp := s₀.regs.SP_EL0
  let V := el0ReadByte? (seeReset s₀)
  {post}

abbrev Placed (plan : AccessPlan) := ∀ i < {name}.count,
    plan (Live.loc i) = some ({name}.operands i,Indexed.width{name} i)

theorem liveReturn {{u : State}} {{imm : BitVec 26}}
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code) (code : LinkedCode E)
    (h : Ready E P z s₀) (clear : Live.Clear z.lr)
    (low : z.lr.toNat < 2^55) (cont : ∃ w, E.code z.lr w) (rows : Placed plan)
    (bl : BlPost u s₀ imm) (start : At E (Live.loc 0) s₀) :
    ∃ {x} v t, Input E z s₀ {x} ∧ Run E {end} s₀ v ∧ At E (Live.loc {end}) v ∧
      Result z s₀ {x} v ∧ Run E 1 v t ∧ At E z.lr t ∧ RetPost v t retX30Fields ∧
      Returns E P z.p0 z.stack 0 u t ∧ Recorded plan E P ({end}+1) s₀ t := by
  let g := s₀.regs.gpr
  let sp := s₀.regs.SP_EL0
  let V := el0ReadByte? (seeReset s₀)
  have initial : atState s₀ g sp none V s₀ := ⟨.refl _,rfl,rfl,trivial,fun _ _ => rfl⟩
"""
    if incoming:
        text += output + """  let bs : Vector (BitVec 8) 32 := Vector.ofFn fun i =>
    (V (z.p1 + BitVec.ofNat 64 i.val)).getD 0
  have src : ECDSA.ScalarBuffer s₀ V z.p1 bs := by
    refine ⟨?_,fun i hi => h.memory.normal _ (h.span1.covers i hi),h.span1.low⟩
    intro i hi
    have present : (V (z.p1 + BitVec.ofNat 64 i)).isSome :=
      h.memory.present _ (h.span1.covers i hi)
    cases e : V (z.p1 + BitVec.ofNat 64 i) with
    | none => simp [e] at present
    | some b => simp [bs,e]
  have input : Input E z s₀ bs := ⟨h.reg0,dst,h.reg1,src,initial⟩
"""
        proofs = """(by simpa [ECDSA.scalarWord] using src.pair 0 (by decide)) (src.pair 16 (by decide))
    (dst.lo.stopped z.lr) dst.al (dst.hi.stopped z.lr) dst.ah"""
    else:
        text += """  obtain ⟨a,read⟩ := readPair h.memory h.span1
  have writes : ∀ i, i < 32 → WriteOK E s₀ (z.p0 + BitVec.ofNat 64 i) 1 :=
    fun i hi => (h.writeSlice0 i 1 (by omega)).toWriteOK
  have input : Input E z s₀ a := ⟨h.reg1,read,h.reg0,writes,initial⟩
"""
        proofs = "read.lo read.hi (fun i hi => ((h.writeSlice0 i 1 (by omega)).stopped z.lr).toWriteOK)"
    flag = "overflow," if incoming else ""
    patch = "patchLimbs4" if incoming else "patchBytes32"
    text += f"""  obtain ⟨g',fl',{flag}saved,body⟩ := {decl} (stopAt E z.lr)
    (stopAt_safe good _) (stopAt_det det _) s₀ (base {name}.listing) (clear.code code)
    g sp none V z.p0 z.p1 {x} h.reg0 h.reg1
    {proofs}
  have placed : ∀ i < {end}, omitPC plan (Live.loc {end}) (Live.loc i) =
      some ({name}.operands i,Indexed.width{name} i) := by
    intro i hi
    have ne : Live.loc i ≠ Live.loc {end} :=
      (by by_distance : ∀ j : Fin {end}, Live.loc j.val ≠ Live.loc {end}) ⟨i,hi⟩
    exact (omitPC_away plan ne).trans (rows i (Nat.lt_trans hi (by decide)))
  obtain ⟨v,run,cur,⟨mem,link⟩,log⟩ :=
    leafExact (base {name}.listing) good det (Live.code code) placed s₀ start h
  have one : RecordedContract (omitPC plan (Live.loc {end})) E P (Live.loc 0) (Live.loc {end})
      (fun s => s = s₀) (fun s => s = v) := by
    rintro _ _ rfl
    exact ⟨{end},v,run,cur,rfl,log⟩
  have site : RetSite E (Live.loc {end}) z.lr :=
    ⟨Live.lookup code {end} (by decide),cont,low⟩
  have both := Attach.beforeRet (plan := plan) (attachContract body) k good det site.mem
    (clear.here 0 (by decide)) (clear.here {end} (by decide)) low one
    (by rintro _ rfl; exact initial) (by rintro _ rfl; exact link)
  obtain ⟨_,reached,_,_,⟨eq,value⟩,_⟩ := both s₀ start rfl
  subst reached
  have row : plan (Live.loc {end}) = some (.ret retX30Fields,8) := rows {end} (by decide)
  obtain ⟨t,last,out,rp,tail⟩ := Recorded.stepRet (P := P) good det site cur link row
  have frame : FramePreserved g sp v := by
    refine ⟨value.2.2.1,?_⟩
    intro i hi ge
    rw [value.2.1]
    exact saved i hi ge
  have away : ∀ q, Untagged q → ¬ InFoot z.p0 32 q → el0ReadByte? v q = el0ReadByte? s₀ q := by
    intro q lowQ miss
    rw [← IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset v,value.2.2.2.2 q lowQ]
    unfold Scalar.{name}.{patch}
"""
    if incoming:
        text += """    rw [untouched (disj_sub_window (off := 16) (subSize := 16) (by decide) miss)]
    rw [untouched (p := z.p0) (n := 16) (q := q)
      (by simpa using disj_sub_window (off := 0) (subSize := 16) (by decide) miss)]
"""
    else:
        text += """    rw [untouched miss]
"""
    return text + f"""    unfold V
    rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset]
  refine ⟨{x},v,t,input,run,cur,⟨g',fl',frame,{flag}value⟩,last,out,rp,
    Returns.ofRet bl rp last mem frame.1 frame.2 (fun q h miss _ => away q h miss),
    Recorded.append (log.extend ?_) tail⟩
  intro x y hit
  unfold omitPC at hit
  split at hit
  · cases hit
  exact hit

end {ns}
end
"""
