# SPDX-License-Identifier: Apache-2.0
"""Join the two-slot stack fill and its masked read through the real entry and RET."""
from .loop_skeleton import Unsupported
from .scalar_value import logical_immediate

# Stored register: the value of slot i, why the store writes it, and the final result.
STORED = {
    1: ("fun _ => x1", "(IsaWitness.Release.Export.Entry.CallSafety.Versions.storeReg t.g 1 (by decide)).trans value", "x1", "rfl"),
    2: ("fun i => BitVec.ofNat 64 i", """by
  refine (IsaWitness.Release.Export.Entry.CallSafety.Versions.storeReg t.g 2 (by decide)).trans (BitVec.eq_of_toNat_eq ?_)
  change t.g[2].toNat = (BitVec.ofNat 64 i).toNat
  rw [idx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]""", "x0 &&& 1#64", """by
  change BitVec.ofNat 64 (x0 &&& 1#64).toNat = x0 &&& 1#64
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]"""),
}


def matches(rows):
    # The path projections below refer to this precise register schedule.
    # Only the stored register may vary: the argument X1 or the counter X2.
    got = tuple((r.tag, *r.fields) for r in rows)
    return any(got == (
        ("subImm", 1, 31, 31, 16, 0), ("movz", 1, 0, 0, 2),
        ("strReg", 1, 2, 3, 1, 31, reg), ("addImm", 1, 2, 2, 1, 0),
        ("subsImm", 1, 31, 2, 2, 0), ("condBranch", 524285, 1),
        ("andImm", 1, 1, 0, 0, 0, 2), ("ldrReg", 1, 2, 3, 1, 31, 0),
        ("addImm", 1, 31, 31, 16, 0), ("ret", 30)) for reg in STORED)


def linked_helpers(rows):
    if not matches(rows):
        raise Unsupported("expected the two-slot indexed stack fill and read")
    reg = rows[2].fields[-1]
    values, store, result, picked = STORED[reg]
    _, mask = logical_immediate(rows[6], "(path2.after5 img t).g", {0: "x"})
    text = _HELPERS
    for name, value in (("MASK_EQ", mask), ("STORE_REG", str(reg)), ("STORED", values),
                        ("STORE_EQ", store), ("RESULT", result), ("PICKED", picked)):
        text = text.replace(name, value)
    return text


_HELPERS = """
/-- The value that the fill leaves in slot i. -/
def stored (x1 : BitVec 64) : Nat → BitVec 64 := STORED

def scalarValue (x0 x1 : BitVec 64) : BitVec 64 := RESULT

theorem picked (x0 x1 : BitVec 64) :
    stored x1 (x0 &&& 1#64).toNat = scalarValue x0 x1 := PICKED

theorem storedAt (t : StateSnap) (i : Nat) (hi : i < 2) (idx : t.g[2].toNat = i)
    (x : BitVec 64) (value : t.g[1] = x) :
    IsaWitness.Forms.Impl.LdstKit.storeData 64 STORE_REG (IsaWitness.Release.Export.KitL1.onGpr t.g) = stored x i := STORE_EQ

abbrev ptr (t : StateSnap) := baseOf t.g t.sp 31 + regOffsetG 2 3 3 t.g

theorem ptrEq (t : StateSnap) :
    ptr t = t.sp + (t.g[2] <<< (3 : Nat)) := by
  have off : regOffsetG 2 3 3 t.g = t.g[2] <<< (3 : Nat) :=
    CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg.regOff_uxtx
      2 3 (by decide) (IsaWitness.Release.Export.KitL1.onGpr t.g)
  rw [ptr, off]
  rfl

theorem alignedBase {s : State} {sp : BitVec 64}
    (grant : ByteBudget E s (base sp 16) 16) : stackOK (base sp 16) 31 := by
  intro _
  simpa using grant.alignBits 0 (by decide)

theorem visit {s : State} {sp x : BitVec 64} {P : BitVec 64 → Prop}
    (grant : ByteBudget E s (base sp 16) 16)
    (cover : ∀ j < 16, P (base sp 16 + BitVec.ofNat 64 j))
    (img : Image) (t : StateSnap) (i : Nat) (hi : i < 2)
    (atBase : t.sp = base sp 16) (idx : t.g[2].toNat = i) (value : t.g[1] = x)
    (live : Live t.V sp 16 16 2 (prefixValues (stored x) i)) :
    SpanAt P (ptr t) 8 8 ∧ WriteNormalOK E s (ptr t) 8 ∧ stackOK t.sp 31 ∧
    (∃ fl, (path1.after4 img t).fl = some fl ∧ condHolds 1 fl = decide (i+1 < 2)) ∧
    (path1.out img t).g[2].toNat = i+1 ∧
    Live (path1.out img t).V sp 16 16 2 (prefixValues (stored x) (i+1)) := by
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
  · have eq := storedAt t i hi idx x value
    dsimp only [path1.out, path1.after5, path1.after4, path1.after3, path1.after2]
    unfold ptr at loc
    rw [loc, eq]
    exact live.pushPrefix hi (x := stored x i) rfl

theorem lookup {s : State} {sp x x0 : BitVec 64} {P : BitVec 64 → Prop}
    (grant : ByteBudget E s (base sp 16) 16)
    (cover : ∀ j < 16, P (base sp 16 + BitVec.ofNat 64 j))
    (img : Image) (t : StateSnap) (atBase : t.sp = base sp 16) (first : t.g[0] = x0)
    (live : Live (path1.out img t).V sp 16 16 2 (prefixValues (stored x) 2)) :
    let u := path2.after6 img t
    SpanAt P (ptr u) 8 8 ∧ ReadOK s u.V (ptr u) 8 (stored x (x0 &&& 1#64).toNat) ∧ stackOK u.sp 31 := by
  have eq : (path2.after6 img t).g[2] = x0 &&& 1#64 := by
    have held : (path2.after5 img t).g[0] = x0 := by
      simpa [path2.after5,path2.after4,path2.after3,path2.after2] using first
    rw [← held]
    simp only [path2.after6, Vector.getElem_setIfInBounds_self]
    exact MASK_EQ
  have index : (path2.after6 img t).g[2].toNat < 2 := by
    rw [eq]
    local_array_value
  have facts := live.readGrant grant cover (path2.after6 img t).g[2] index
  have addr : (path2.after6 img t).sp = base sp 16 := atBase
  dsimp only
  rw [ptrEq, addr]
  refine ⟨facts.1, ?_, alignedBase grant⟩
  have data : stored x (path2.after6 img t).g[2].toNat = stored x (x0 &&& 1#64).toNat := by rw [eq]
  rw [← data]
  exact facts.2

theorem resultWord (img : Image) (w : StateSnap) (v : BitVec 64) :
    (path2.out img w v).g[0] = v := by
  simp only [path2.out, path2.after8, path2.after7, Vector.getElem_setIfInBounds_self]
  exact Transfer.loadX v

def Retained (t a : StateSnap) : Prop :=
  ∀ j : Nat, 3 ≤ j → ∀ h : j < 31, t.g[j] = a.g[j]

theorem keepEntry (img : Image) (a : StateSnap) : Retained (path0.out img a) a := by
  intro j high hj
  simp [path0.out,path0.after1,path0.after0,show 2 ≠ j by omega]

theorem keepBack (img : Image) (t : StateSnap) : Retained (path1.out img t) t := by
  intro j high hj
  simp [path1.out,path1.after5,path1.after4,path1.after3,path1.after2,
    show 2 ≠ j by omega,show 31 ≠ j by omega]

theorem keepExit (img : Image) (w : StateSnap) (v : BitVec 64) :
    Retained (path2.out img w v) w := by
  intro j high hj
  simp [path2.out,path2.after8,path2.after7,path2.after6,path2.after5,
    path2.after4,path2.after3,path2.after2,
    show 2 ≠ j by omega,show 0 ≠ j by omega,show 31 ≠ j by omega]

theorem restoreSP (img : Image) (w : StateSnap) (v sp : BitVec 64)
    (bot : w.sp = base sp 16) : (path2.out img w v).sp = sp := by
  dsimp only [path2.out,path2.after8]
  rw [Transfer.addSP]
  change w.sp + 16#64 = _
  rw [bot,base,Saved.addr,BitVec.ofInt_neg,BitVec.ofInt_natCast,BitVec.add_neg_eq_sub]
  exact BitVec.sub_add_cancel _ _

theorem outsideStore {P : BitVec 64 → Prop} (img : Image) (t : StateSnap)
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
      (IsaWitness.Forms.Impl.LdstKit.storeData 64 STORE_REG (IsaWitness.Release.Export.KitL1.onGpr t.g))).extractLsb' (8*j) 8)
    q away
"""

JOIN = """  obtain ⟨u,r0,c0,b0,h0⟩ := path0.body l good det s P a s cur snap
  have bot : (path0.out img a).sp = base a.sp 16 := by
    dsimp only [path0.out,path0.after1,path0.after0]
    rw [base,Saved.addr,BitVec.ofInt_neg,BitVec.ofInt_natCast,BitVec.add_neg_eq_sub]
  have zero : (path0.out img a).g[2].toNat = 0 := by
    simp only [path0.out,path0.after1,Vector.getElem_setIfInBounds_self]
    rfl
  have same : (path0.out img a).g[1] = a.g[1] := by simp [path0.out,path0.after1,path0.after0]
  have arg : (path0.out img a).g[0] = a.g[0] := by simp [path0.out,path0.after1,path0.after0]
  have saved := keepEntry img a
  have entryV : (path0.out img a).V = a.V := rfl
  generalize path0.out img a = t at b0 bot zero same arg saved entryV
  have init : Live t.V a.sp 16 16 2 (prefixValues (stored a.g[1]) 0) :=
    start t.V below low (Nat.le_refl _) (by decide)
  obtain ⟨sp0,p0,al0,g0,next,first⟩ :=
    visit grant cover img t 0 (by decide) bot zero same init
  obtain ⟨v,r1,c1,b1,h1⟩ :=
    path1.body l good det s P t sp0 p0 al0 g0 u c0 b0
  have same1 : (path1.out img t).g[1] = a.g[1] := by
    simpa [path1.out,path1.after5,path1.after4,path1.after3,path1.after2] using same
  have arg1 : (path1.out img t).g[0] = a.g[0] := by
    simpa [path1.out,path1.after5,path1.after4,path1.after3,path1.after2] using arg
  have saved1 := keepBack img t
  have bot1 : (path1.out img t).sp = base a.sp 16 := bot
  have outside0 := outsideStore img t sp0
  generalize path1.out img t = w at b1 next first same1 arg1 saved1 bot1 outside0
  obtain ⟨sp1,p1,al1,g1,_,full⟩ :=
    visit grant cover img w 1 (by decide) bot1 next same1 first
  obtain ⟨sp2,p2,al2⟩ := lookup grant cover img w bot1 arg1 full
  let d := stored a.g[1] (a.g[0] &&& 1#64).toNat
  let z := path2.out img w d
  have preserved (j : Nat) (high : 3 ≤ j) (hj : j < 31) : z.g[j] = s.regs.gpr[j] := by
    rw [snap.2.1]
    exact (keepExit img w d j high hj).trans
      ((saved1 j high hj).trans (saved j high hj))
  refine path2.finish l good det s P w d sp1 p1 al1 g1 sp2 p2 al2
    (r0.append r1) (h0.append h1) c1 b1 retLow lr (preserved 30 (by decide) (by decide)) ?_
  intro dst done
  have restore : z.sp = a.sp := restoreSP img w d a.sp bot1
  have result : z.g[0] = scalarValue a.g[0] a.g[1] :=
    (resultWord img w d).trans (picked _ _)
"""
