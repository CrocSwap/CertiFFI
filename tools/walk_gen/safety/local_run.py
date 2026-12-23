# SPDX-License-Identifier: Apache-2.0
"""Join the two-slot stack regression through its real entry and RET."""
from .local_steps import render_steps
from .loop_skeleton import Unsupported
from .scalar_value import logical_immediate


def matches(rows):
    # The path projections below refer to this precise register schedule.
    shape = (("subImm", 1, 31, 31, 16, 0), ("movz", 1, 0, 0, 2),
             ("strReg", 1, 2, 3, 1, 31, 1), ("addImm", 1, 2, 2, 1, 0),
             ("subsImm", 1, 31, 2, 2, 0), ("condBranch", 524285, 1),
             ("andImm", 1, 1, 0, 0, 0, 2), ("ldrReg", 1, 2, 3, 1, 31, 0),
             ("addImm", 1, 31, 31, 16, 0), ("ret", 30))
    return tuple((r.tag, *r.fields) for r in rows) == shape


def render_run(rows, namespace):
    if not matches(rows):
        raise Unsupported("expected the two-slot indexed stack regression")
    end = f"end {namespace}\nend\n"
    source = render_steps(rows, 7, namespace).removesuffix(end)
    return ("import CertiFFI.Card.Entry.CallSafety.LoopControl\n"
            + source + run_proof(rows, "BitVec 64") + end)


def run_proof(rows, image_type):
    if not matches(rows):
        raise Unsupported("expected the two-slot indexed stack regression")
    _, mask = logical_immediate(rows[6], "(path2.after5 img t).g", {0: "x"})
    return (_HELPERS + _EXECUTE + JOIN + _RETURN).replace(
        "MASK_EQ", mask).replace("(img : BitVec 64)", f"(img : {image_type})")


def linked_helpers(rows):
    if not matches(rows):
        raise Unsupported("expected the two-slot indexed stack regression")
    _, mask = logical_immediate(rows[6], "(path2.after5 img t).g", {0: "x"})
    return _HELPERS.replace("MASK_EQ", mask).replace("(img : BitVec 64)", "(img : Image)")


_HELPERS = """
abbrev ptr (t : StateSnap) := baseOf t.g t.sp 31 + regOffsetG 2 3 3 t.g

theorem ptrEq (t : StateSnap) :
    ptr t = t.sp + (t.g[2] <<< (3 : Nat)) := by
  have off : regOffsetG 2 3 3 t.g = t.g[2] <<< (3 : Nat) :=
    CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg.regOff_uxtx
      2 3 (by decide) (KitL1.onGpr t.g)
  rw [ptr, off]
  rfl

theorem alignedBase {s : State} {sp : BitVec 64}
    (grant : ByteBudget E s (base sp 16) 16) : stackOK (base sp 16) 31 := by
  intro _
  simpa using grant.alignBits 0 (by decide)

theorem visit {s : State} {sp x : BitVec 64} {P : BitVec 64 → Prop}
    (grant : ByteBudget E s (base sp 16) 16)
    (cover : ∀ j < 16, P (base sp 16 + BitVec.ofNat 64 j))
    (img : BitVec 64) (t : StateSnap) (i : Nat) (hi : i < 2)
    (atBase : t.sp = base sp 16) (idx : t.g[2].toNat = i) (value : t.g[1] = x)
    (live : Live t.V sp 16 16 2 (prefixValues (fun _ => x) i)) :
    SpanAt P (ptr t) 8 8 ∧ WriteNormalOK E s (ptr t) 8 ∧ stackOK t.sp 31 ∧
    (∃ fl, (path1.after4 img t).fl = some fl ∧ condHolds 1 fl = decide (i+1 < 2)) ∧
    (path1.out img t).g[2].toNat = i+1 ∧
    Live (path1.out img t).V sp 16 16 2 (prefixValues (fun _ => x) (i+1)) := by
  have loc : ptr t = slot sp 16 i := by rw [ptrEq, atBase, scaledSlot, idx]
  obtain ⟨span,perm⟩ := slotGrant (k := i) grant cover (by omega)
  rw [← loc] at span perm
  have inc : (path1.after3 img t).g[2].toNat = i+1 := by
    simp only [path1.after3, Vector.getElem_setIfInBounds_self]
    rw [Transfer.addImm _ _ _ _ _ _ (by decide)]
    change (t.g[2] + 1#64).toNat = _
    rw [BitVec.toNat_add, idx]
    change (i+1) % 2^64 = _
    omega
  refine ⟨span, perm, atBase.symm ▸ alignedBase grant, ?_, ?_, ?_⟩
  · refine ⟨_, rfl, ?_⟩
    apply Loop.compare64 _ _ 0 1 hi (by decide) rfl (by decide)
    change (path1.after3 img t).g[2].toNat = 0 + 1 * (i+1)
    simpa using inc
  · simpa [path1.out, path1.after5, path1.after4] using inc
  · have eq : IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (KitL1.onGpr t.g) = x :=
      (Versions.storeReg t.g 1 (by decide)).trans value
    dsimp only [path1.out, path1.after5, path1.after4, path1.after3, path1.after2]
    unfold ptr at loc
    rw [loc, eq]
    exact live.pushPrefix hi (x := x) rfl

theorem lookup {s : State} {sp x : BitVec 64} {P : BitVec 64 → Prop}
    (grant : ByteBudget E s (base sp 16) 16)
    (cover : ∀ j < 16, P (base sp 16 + BitVec.ofNat 64 j))
    (img : BitVec 64) (t : StateSnap) (atBase : t.sp = base sp 16)
    (live : Live (path1.out img t).V sp 16 16 2 (prefixValues (fun _ => x) 2)) :
    let u := path2.after6 img t
    SpanAt P (ptr u) 8 8 ∧ ReadOK s u.V (ptr u) 8 x ∧ stackOK u.sp 31 := by
  have index : (path2.after6 img t).g[2].toNat < 2 := by
    have eq : (path2.after6 img t).g[2] = (path2.after5 img t).g[0] &&& 1#64 := by
      simp only [path2.after6, Vector.getElem_setIfInBounds_self]
      exact MASK_EQ
    rw [eq]
    local_array_value
  have facts := live.readGrant grant cover (path2.after6 img t).g[2] index
  have addr : (path2.after6 img t).sp = base sp 16 := atBase
  dsimp only
  rw [ptrEq, addr]
  exact ⟨facts.1, facts.2, alignedBase grant⟩
"""

_HELPERS += """
theorem resultWord (img : BitVec 64) (w : StateSnap) (v : BitVec 64) :
    (path2.out img w v).g[0] = v := by
  simp only [path2.out, path2.after8, path2.after7, Vector.getElem_setIfInBounds_self]
  exact Transfer.loadX v

def Retained (t a : StateSnap) : Prop :=
  ∀ j : Nat, 18 ≤ j → ∀ h : j < 31, t.g[j] = a.g[j]

theorem keepEntry (img : BitVec 64) (a : StateSnap) : Retained (path0.out img a) a := by
  intro j high hj
  simp [path0.out,path0.after1,path0.after0,show 2 ≠ j by omega]

theorem keepBack (img : BitVec 64) (t : StateSnap) : Retained (path1.out img t) t := by
  intro j high hj
  simp [path1.out,path1.after5,path1.after4,path1.after3,path1.after2,
    show 2 ≠ j by omega,show 31 ≠ j by omega]

theorem keepExit (img : BitVec 64) (w : StateSnap) (v : BitVec 64) :
    Retained (path2.out img w v) w := by
  intro j high hj
  simp [path2.out,path2.after8,path2.after7,path2.after6,path2.after5,
    path2.after4,path2.after3,path2.after2,
    show 2 ≠ j by omega,show 0 ≠ j by omega,show 31 ≠ j by omega]

theorem restoreSP (img : BitVec 64) (w : StateSnap) (v sp : BitVec 64)
    (bot : w.sp = base sp 16) : (path2.out img w v).sp = sp := by
  dsimp only [path2.out,path2.after8]
  rw [Transfer.addSP]
  change w.sp + 16#64 = _
  rw [bot,base,Saved.addr,BitVec.ofInt_neg,BitVec.ofInt_natCast,BitVec.add_neg_eq_sub]
  exact BitVec.sub_add_cancel _ _

theorem outsideStore {P : BitVec 64 → Prop} (img : BitVec 64) (t : StateSnap)
    (span : SpanAt P (ptr t) 8 8) (q : BitVec 64) (out : ¬ P q) :
    (path1.out img t).V q = t.V q := by
  have away : 8 ≤ (q - ptr t).toNat := by
    apply Nat.le_of_not_lt
    intro h
    have hit := span.covers (q - ptr t).toNat h
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hit
    exact out hit
  exact Versions.Effect.ofPatch t.V (ptr t) 8
    (fun j => (Sail.BitVec.castWidth (m := 8 * 8)
      (IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (KitL1.onGpr t.g))).extractLsb' (8*j) 8)
    q away

"""

_EXECUTE = """def OutsideFrame (P : BitVec 64 → Prop) (s dst : State) : Prop :=
  ∀ q, KitMem.Untagged q → ¬ P q →
    Translate.el0ReadByte? (seeReset dst) q = Translate.el0ReadByte? (seeReset s) q

theorem execute (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (a : StateSnap)
    (cur : At E (site img 0) s) (snap : atSnap s a s)
    (below : 16 ≤ a.sp.toNat) (low : a.sp.toNat ≤ 2^55)
    (grant : ByteBudget E s (base a.sp 16) 16)
    (cover : ∀ j < 16, P (base a.sp 16 + BitVec.ofNat 64 j))
    (retLow : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret) :
    ∃ dst, Run E 14 s dst ∧ Recorded plan E P 14 s dst ∧
      dst.regs._PC = E.ret ∧ dst.regs.gpr[0] = s.regs.gpr[1] ∧
      dst.regs.SP_EL0 = s.regs.SP_EL0 ∧ OutsideFrame P s dst ∧
      ∀ j : Nat, 18 ≤ j → ∀ h : j < 31, dst.regs.gpr[j] = s.regs.gpr[j] := by
"""

JOIN = """  obtain ⟨u,r0,c0,b0,h0⟩ := path0.body l good det s P a s cur snap
  have bot : (path0.out img a).sp = base a.sp 16 := by
    dsimp only [path0.out,path0.after1,path0.after0]
    rw [base,Saved.addr,BitVec.ofInt_neg,BitVec.ofInt_natCast,BitVec.add_neg_eq_sub]
  have zero : (path0.out img a).g[2].toNat = 0 := by
    simp only [path0.out,path0.after1,Vector.getElem_setIfInBounds_self]
    rfl
  have same : (path0.out img a).g[1] = a.g[1] := by simp [path0.out,path0.after1,path0.after0]
  have saved := keepEntry img a
  have entryV : (path0.out img a).V = a.V := rfl
  generalize path0.out img a = t at b0 bot zero same saved entryV
  have init : Live t.V a.sp 16 16 2 (prefixValues (fun _ => a.g[1]) 0) :=
    start t.V below low (Nat.le_refl _) (by decide)
  obtain ⟨sp0,p0,al0,g0,next,first⟩ :=
    visit grant cover img t 0 (by decide) bot zero same init
  obtain ⟨v,r1,c1,b1,h1⟩ :=
    path1.body l good det s P t sp0 p0 al0 g0 u c0 b0
  have same1 : (path1.out img t).g[1] = a.g[1] := by
    simpa [path1.out,path1.after5,path1.after4,path1.after3,path1.after2] using same
  have saved1 := keepBack img t
  have bot1 : (path1.out img t).sp = base a.sp 16 := bot
  have outside0 := outsideStore img t sp0
  generalize path1.out img t = w at b1 next first same1 saved1 bot1 outside0
  obtain ⟨sp1,p1,al1,g1,_,full⟩ :=
    visit grant cover img w 1 (by decide) bot1 next same1 first
  obtain ⟨sp2,p2,al2⟩ := lookup grant cover img w bot1 full
  let z := path2.out img w a.g[1]
  have preserved (j : Nat) (high : 18 ≤ j) (hj : j < 31) : z.g[j] = s.regs.gpr[j] := by
    rw [snap.2.1]
    exact (keepExit img w a.g[1] j high hj).trans
      ((saved1 j high hj).trans (saved j high hj))
  refine path2.finish l good det s P w a.g[1] sp1 p1 al1 g1 sp2 p2 al2
    (r0.append r1) (h0.append h1) c1 b1 retLow lr (preserved 30 (by decide) (by decide)) ?_
  intro dst done
  have restore : z.sp = a.sp := restoreSP img w a.g[1] a.sp bot1
  have result : z.g[0] = a.g[1] := resultWord img w a.g[1]
"""

_RETURN = """  have outside : OutsideFrame P s dst := by
    intro q hq out
    rw [done.2.2.2.2 q hq, snap.2.2.2.2 q hq]
    change (path1.out img w).V q = a.V q
    rw [outsideStore img w sp1 q out, outside0 q out, entryV]
  rw [done.2.1,done.2.2.1]
  exact ⟨result.trans (by rw [snap.2.1]), restore.trans snap.2.2.1.symm, outside, preserved⟩
"""

_RETURN += """
def stackScope (s : State) (q : BitVec 64) : Prop :=
  KitMem.InFootX (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16 q

theorem framed (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (cur : At E (site img 0) s)
    (grant : ByteBudget E s (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16)
    (entry : 16 ≤ s.regs.SP_EL0.toNat ∧ s.regs.SP_EL0.toNat ≤ 2^55 ∧
      s.regs.SP_EL0.toNat % 16 = 0)
    (retLow : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret) :
    ∃ dst, Run E 14 s dst ∧ Recorded plan E (stackScope s) 14 s dst ∧
      dst.regs._PC = E.ret ∧ dst.regs.gpr[0] = s.regs.gpr[1] ∧
      dst.regs.SP_EL0 = s.regs.SP_EL0 ∧ OutsideFrame (stackScope s) s dst ∧
      ∀ j : Nat, 18 ≤ j → ∀ h : j < 31, dst.regs.gpr[j] = s.regs.gpr[j] := by
  let a : StateSnap := ⟨s.regs.gpr, s.regs.SP_EL0, none, Translate.el0ReadByte? (seeReset s)⟩
  refine execute l good det s (stackScope s) a cur
    ⟨.refl _, rfl, rfl, trivial, fun _ _ => rfl⟩ entry.1 entry.2.1 ?_ ?_ retLow lr
  · rw [base,Saved.addr,BitVec.ofInt_neg,BitVec.ofInt_natCast,BitVec.add_neg_eq_sub]
    exact grant
  · intro j hj
    rw [base,Saved.addr,BitVec.ofInt_neg,BitVec.ofInt_natCast,BitVec.add_neg_eq_sub]
    exact ⟨j,hj,rfl⟩
"""
