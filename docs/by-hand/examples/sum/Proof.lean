module
public import OpenDoor.sum
public import OpenDoor.sum.Paths
public import CertiFFI.Card.Entry.CallSafety.WorksWrite
public import CertiFFI.Card.Entry.CallSafety.TransferOps
public import CertiFFI.Card.Entry.CallSafety.CompareValue
public import CertiFFI.Card.Entry.CallSafety.LoopEnd

@[expose] public noncomputable section
namespace OpenDoor.sum
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Entry.CallSafety.Claim (memory reg Kept)
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.sum

/-! ## 1. The claim: the library's words, the numbers of this function -/

/-- x0 points to a struct of 16 bytes at a multiple of 8: item, 8 bytes at 0; count, 4 bytes at 8; room, 4 bytes at 12. Only read. -/
abbrev outer : Block := ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 4, 1, []⟩, ⟨12, 4, 1, []⟩], .read, false, false⟩
/-- THE ARRAY. Its elements have 4 bytes. It starts where the field at 0 points. Their number is the unsigned 4-byte number in the
field at 8. Both are read when the function is called. The array is only read. -/
abbrev items : ArrayArg := ⟨4, .stored (.reg 0) 0, .stored (.reg 0) 8 4, .read⟩
abbrev Header := Contents outer.parts

/-- The sum of the first `i` elements, modulo 2^64. Each element counts as an unsigned number of 32 bits. -/
def upTo (xs : List (BitVec (4 * 8))) : Nat → BitVec 64
  | 0 => 0#64
  | i + 1 => upTo xs i + (xs[i]?.getD 0).setWidth 64
/-- What the function returns: the sum of all elements. -/
def model (xs : List (BitVec (4 * 8))) : BitVec 64 := upTo xs xs.length
def value : State → Ins [outer] → Rows [items] → (.bits 0 0 64 : Answer).Value × Outs [outer] × Results [items] :=
  fun _ _ ys => (model ys.1, ((), ()), ((), ()))
/-- Four instructions for each element, and 7 around them; 4 in all if there is no element. -/
def stepCount (n : Nat) : Nat := if n = 0 then 4 else 4 * n + 7
def steps : State → Ins [outer] → Rows [items] → Nat := fun _ _ ys => stepCount ys.1.length

/-! ## 2. From instructions to registers -/

/-- `count` in x3 has 32 bits; times 4, it is the number of bytes. -/
theorem scaled (d : BitVec 32) (n : Nat) (h : d.toNat = n) :
    (((d.setWidth 64).setWidth 32).setWidth 64) <<< (2 : Nat) = BitVec.ofNat 64 (4 * n) := by
  have small := d.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- `ldr w` clears the upper half of the register. -/
theorem loaded32 (d : BitVec 32) : IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth d) = d.setWidth 64 :=
  Transfer.loadW d (by decide)

/-- After the instructions before the loop: x1 is the start, x3 the end of the array, x0 is 0. -/
theorem before (t : StateSnap) (count : BitVec 32) (start : BitVec 64) : (path1.out image t count start).g =
    (((t.g.setIfInBounds 3 (count.setWidth 64)).setIfInBounds 1 start).setIfInBounds 0 0#64).setIfInBounds 3
      (start + (((count.setWidth 64).setWidth 32).setWidth 64) <<< (2 : Nat)) := by
  have w3 : (path1.after3 image t count start).g =
      ((t.g.setIfInBounds 3 (count.setWidth 64)).setIfInBounds 1 start).setIfInBounds 0 0#64 := by
    change ((t.g.setIfInBounds 3 _).setIfInBounds 1 _).setIfInBounds 0 _ = _
    rw [Transfer.loadW count (by decide), Transfer.loadX, Transfer.zeroX]
  have add (g : Vector (BitVec 64) 31) (sp : BitVec 64) :
      (extendedValue false (AddSubExtend.Add.operands (⟨1, 3, 2, 2, 1, 3⟩)) g sp).1 = g[1] + ((g[3].setWidth 32).setWidth 64) <<< (2 : Nat) := by
    change (ArmFull.Functions.AddWithCarry g[1] (AddSubImm.opnd2 false (AddSubExtend.regValue (AddSubExtend.kind 2) 2 g[3])) (AddSubImm.cin false)).1 = _
    rw [KitL1.awc_add64, CompareValue.uxtw (by decide)]
  change (path1.after3 image t count start).g.setIfInBounds 3 _ = _
  rw [add, w3]
  simp

/-- One round: x2 is the element, x1 the next address, x0 the new sum. -/
theorem round (t : StateSnap) (d : BitVec 32) : (path2.after7 image t d).g =
    ((t.g.setIfInBounds 2 (d.setWidth 64)).setIfInBounds 1 (t.g[1] + 4#64)).setIfInBounds 0 (t.g[0] + d.setWidth 64) := by
  have w6 : (path2.after6 image t d).g = (t.g.setIfInBounds 2 (d.setWidth 64)).setIfInBounds 1 (t.g[1] + 4#64) := by
    change (t.g.setIfInBounds 2 _).setIfInBounds 1 _ = _
    rw [Transfer.loadW d (by decide)]
    rfl
  change (path2.after6 image t d).g.setIfInBounds 0
    (AddSubShift.result false false ⟨1, 0, 2, 0, 0, 0⟩ (KitL1.onGpr (path2.after6 image t d).g)).1 = _
  rw [Scalar.addLslX _ 2 0 0 0 (by decide) (by decide), w6]
  simp

theorem after0 (t : StateSnap) (d : BitVec 32) : (path2.out image t d).g[0] = t.g[0] + d.setWidth 64 := by
  change ((path2.after7 image t d).g.setIfInBounds 31 _)[0] = _
  rw [round]; simp
theorem after1 (t : StateSnap) (d : BitVec 32) : (path2.out image t d).g[1] = t.g[1] + 4#64 := by
  change ((path2.after7 image t d).g.setIfInBounds 31 _)[1] = _
  rw [round]; simp
theorem others (t : StateSnap) (d : BitVec 32) (j : Nat) (hj : j < 31) (hi : 3 ≤ j) : (path2.out image t d).g[j] = t.g[j] := by
  change ((path2.after7 image t d).g.setIfInBounds 31 _)[j] = _
  rw [round]
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]

/-- The branch back is taken exactly when the next address is not the end. -/
theorem again (t : StateSnap) (d : BitVec 32) :
    ∃ fl, (path2.after8 image t d).fl = some fl ∧ condHolds 1 fl = decide (t.g[1] + 4#64 ≠ t.g[3]) := by
  refine ⟨_, rfl, ?_⟩
  change condHolds 1#4 (FlagValue.arithmetic true (KitL1.rd64G 1 (path2.after7 image t d).g)
    (KitL1.rd64G 3 (path2.after7 image t d).g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, WordResult.read64 (path2.after7 image t d).g 1 (by decide), WordResult.read64 (path2.after7 image t d).g 3 (by decide),
    CompareValue.sub_ne (.inr rfl), round]
  simp

/-! ## 3. The loop -/

/-- The bytes that the function may touch: the stack (0 bytes), the struct, the array of `n` elements. -/
abbrev touched (s : State) (n : Nat) : List Area := [⟨true, below s 0, 0⟩, ⟨false, outer.base s, 16⟩, ⟨false, items.place.address s, 4 * n⟩]

/-- `k + 1` rounds are left, so `n - (k + 1)` elements are done. x1 is the address of the next one, x3 the end, x0 the sum so far. -/
def Inv (s : State) (xs : List (BitVec (4 * 8))) (k : Nat) (u : State) : Prop :=
  ∃ t, atSnap s t u ∧ t.sp = s.regs.SP_EL0 ∧ t.V = memory s ∧ Kept 4 s t.g ∧ k + 1 ≤ xs.length ∧
    t.g[1] = items.place.address s + BitVec.ofNat 64 (4 * (xs.length - (k + 1))) ∧
    t.g[3] = items.place.address s + BitVec.ofNat 64 (4 * xs.length) ∧ t.g[0] = upTo xs (xs.length - (k + 1))
/-- What holds before the return. -/
def Done (s : State) (xs : List (BitVec (4 * 8))) (u : State) : Prop :=
  ∃ t, atSnap s t u ∧ t.sp = s.regs.SP_EL0 ∧ t.V = memory s ∧ Kept 4 s t.g ∧ t.g[0] = model xs

/-- The address of element `i + 1` is the end exactly when `i` was the last one. This needs that the array ends below 2^55. -/
theorem ends (p : BitVec 64) (n i : Nat) (low : p.toNat + 4 * n ≤ 2^55) (hi : i < n) :
    (p + BitVec.ofNat 64 (4 * i) + 4#64 ≠ p + BitVec.ofNat 64 (4 * n)) ↔ i + 1 ≠ n := by
  constructor
  · intro ne e
    exact ne (by rw [← e, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · intro ne e
    have e := congrArg BitVec.toNat e
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e
    omega

section
variable {plan : AccessPlan} {E : Env} (l : Loaded image plan E) (good : E.Safe) (det : CodeDet E.code)
  {s : State} {xs : List (BitVec (4 * 8))} (given : ArrayGiven items E s xs)
include l good det given

theorem back (k : Nat) : RecordedContractN plan E (InAreas (touched s xs.length)) 4 (site image 6) (site image 6)
    (Inv s xs (k + 1)) (Inv s xs k) := by
  intro u here ⟨t, snap, sp, mem, same, le, cur, stop, val⟩
  have hi : xs.length - (k + 1 + 1) < xs.length := by omega
  have low : (items.place.address s).toNat + 4 * xs.length ≤ 2^55 := given.low
  have at6 : baseOf t.g t.sp 1 = items.place.address s + BitVec.ofNat 64 (4 * (xs.length - (k + 1 + 1))) := cur
  obtain ⟨fl, some, holds⟩ := again t (xs[xs.length - (k + 1 + 1)]?.getD 0)
  obtain ⟨v, path, there, snap', log⟩ := path2.body (img := image) l good det s (InAreas (touched s xs.length)) t
    (xs[xs.length - (k + 1 + 1)]?.getD 0) (by rw [at6]; exact given.span (.tail _ (.tail _ (.head _))) hi)
    (by rw [at6, mem]; exact given.loadNow (.inl rfl) hi ((given.read (.inl rfl)).2 _ hi))
    ⟨fl, some, by rw [holds, cur, stop]; exact decide_eq_true ((ends _ _ _ low hi).mpr (by omega))⟩ u here snap
  refine ⟨v, path, there, ⟨_, snap', sp, mem, fun j hj h => (others t _ j hj (by omega)).trans (same j hj h), by omega, ?_, ?_, ?_⟩, log⟩
  · rw [after1, cur, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [others t _ 3 (by decide) (by decide)]; exact stop
  · rw [after0, val, show xs.length - (k + 1) = xs.length - (k + 1 + 1) + 1 by omega]
    rfl

theorem last : RecordedContractN plan E (InAreas (touched s xs.length)) 4 (site image 6) (site image 10)
    (Inv s xs 0) (Done s xs) := by
  intro u here ⟨t, snap, sp, mem, same, le, cur, stop, val⟩
  have hi : xs.length - (0 + 1) < xs.length := by omega
  have low : (items.place.address s).toNat + 4 * xs.length ≤ 2^55 := given.low
  have at6 : baseOf t.g t.sp 1 = items.place.address s + BitVec.ofNat 64 (4 * (xs.length - (0 + 1))) := cur
  obtain ⟨fl, some, holds⟩ := again t (xs[xs.length - (0 + 1)]?.getD 0)
  obtain ⟨v, path, there, snap', log⟩ := path3.body (img := image) l good det s (InAreas (touched s xs.length)) t
    (xs[xs.length - (0 + 1)]?.getD 0) (by rw [at6]; exact given.span (.tail _ (.tail _ (.head _))) hi)
    (by rw [at6, mem]; exact given.loadNow (.inl rfl) hi ((given.read (.inl rfl)).2 _ hi))
    ⟨fl, some, by rw [holds, cur, stop]; exact decide_eq_false fun ne => (ends _ _ _ low hi).mp ne (by omega)⟩ u here snap
  refine ⟨v, path, there, ⟨_, snap', sp, mem, fun j hj h => (others t _ j hj (by omega)).trans (same j hj h), ?_⟩, log⟩
  change (path2.out image t _).g[0] = _
  rw [after0, val, model]
  conv => rhs; rw [show xs.length = xs.length - (0 + 1) + 1 by omega]
  rfl
end

/-! ## 4. The whole function -/

theorem result : Works code [] [outer] [items] [] [] false 4 (.bits 0 0 64) [] (fun _ _ _ => True) (fun _ _ _ => 0) (some steps) value := by
  intro plan E s l good det start _ x given ys supply _ _ _ _ _ low lr
  replace l : Loaded image plan E := l
  obtain ⟨q, ⟨⟩⟩ := x
  obtain ⟨xs, ⟨⟩⟩ := ys
  have g0 : BlockGiven outer E s q := given.1
  have g1 : ArrayGiven items E s xs := supply.1
  have item : Versions.wordView (memory s) (outer.base s + BitVec.ofNat 64 0) 8 q.1[0] := (g0.holds (.inl rfl)).1 0 (by decide)
  have count : Versions.wordView (memory s) (outer.base s + BitVec.ofNat 64 8) 4 q.2.1[0] := (g0.holds (.inl rfl)).2.1 0 (by decide)
  -- THE TWO STEPS THAT ARE NEW: the number in the field `item` is the start of the array, the number in `count` is its length.
  have there : items.place.address s = q.1[0] := g0.pointer item
  have length : BitVec.toNat q.2.1[0] = xs.length := g1.count_field g0 count
  have mem0 : (⟨false, outer.base s, 16⟩ : Area) ∈ touched s xs.length := .tail _ (.head _)
  have at0 : baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 8 = outer.base s + BitVec.ofNat 64 8 := rfl
  have span0 : SpanAt (InAreas (touched s xs.length)) (baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 8) 4 4 := by
    rw [at0]; exact g0.span mem0 (by decide) (by decide) (by decide)
  have load0 : ReadOK s (initial s).V (baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 8) 4 q.2.1[0] := by
    rw [at0]; exact g0.loadNow (.inl rfl) (by decide) count
  have x3 : (path1.after0 image (initial s) q.2.1[0]).g[3] = BitVec.setWidth 64 (q.2.1[0] : BitVec 32) := by
    change ((initial s).g.setIfInBounds 3 _)[3] = _
    refine (congrArg (fun z => ((initial s).g.setIfInBounds 3 z)[3]) (loaded32 q.2.1[0])).trans ?_
    exact Vector.getElem_setIfInBounds_self (by decide)
  have test : cbzIsZero 0 3 (path1.after0 image (initial s) q.2.1[0]).g = decide (xs.length = 0) := by
    refine (CompareValue.cbzW _ 3 (by decide) x3).trans (decide_eq_decide.mpr ?_)
    rw [← length]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simpa using congrArg BitVec.toNat h
    · apply BitVec.eq_of_toNat_eq; simpa using h
  have whole : ∃ (i k : Nat) (u : State), Run E k s u ∧ At E (site image i) u ∧ Layout.retOK listing i = true ∧ k + 1 = stepCount xs.length ∧
      Done s xs u ∧ Recorded plan E (InAreas (touched s xs.length)) k s u := by
    by_cases none : xs.length = 0
    · -- No element: the function returns 0 and does not look at `item`.
      obtain ⟨u, path, here, snap, log⟩ := path0.body (img := image) l good det s _ (initial s) q.2.1[0] span0 load0
        (test.trans (decide_eq_true none)) s start (startSnap s)
      have regs : (path0.out image (initial s) q.2.1[0]).g =
          ((initial s).g.setIfInBounds 3 (BitVec.setWidth 64 (q.2.1[0] : BitVec 32))).setIfInBounds 0 0#64 := by
        change ((initial s).g.setIfInBounds 3 _).setIfInBounds 0 _ = _
        rw [Transfer.zeroX]
        exact congrArg (fun z => ((initial s).g.setIfInBounds 3 z).setIfInBounds 0 0#64) (loaded32 q.2.1[0])
      refine ⟨12, 3, u, path, here, by decide +kernel, by simp [stepCount, none], ⟨_, snap, rfl, rfl, ?_, ?_⟩, log⟩
      · intro j hj h
        rw [regs]
        simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
        rfl
      · rw [regs, model, none]; simp [upTo]
    · have at2 : baseOf (path1.after1 image (initial s) q.2.1[0]).g (path1.after1 image (initial s) q.2.1[0]).sp 0 + BitVec.ofInt 64 0
          = outer.base s + BitVec.ofNat 64 0 := by
        refine congrArg (fun z => z + BitVec.ofNat 64 0) ?_
        change ((initial s).g.setIfInBounds 3 _)[0] = _
        rw [Vector.getElem_setIfInBounds_ne (by decide) (by decide)]
        rfl
      have enter : RecordedContractN plan E (InAreas (touched s xs.length)) 6 (site image 0) (site image 6)
          (atSnap s (initial s)) (Inv s xs (xs.length - 1)) := by
        intro v here snap
        obtain ⟨u, path, there', snap', log⟩ := path1.body (img := image) l good det s _ (initial s) q.2.1[0] q.1[0] span0 load0
          (test.trans (decide_eq_false none)) (by rw [at2]; exact g0.span mem0 (by decide) (by decide) (by decide))
          (by rw [at2]; exact g0.loadNow (.inl rfl) (by decide) item) v here snap
        refine ⟨u, path, there', ⟨_, snap', rfl, rfl, ?_, by omega, ?_, ?_, ?_⟩, log⟩
        · intro j hj h
          rw [before]
          simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
          rfl
        · rw [before, there, show xs.length - (xs.length - 1 + 1) = 0 by omega]; simp
        · rw [before, there, scaled _ _ length]; simp
        · rw [before, show xs.length - (xs.length - 1 + 1) = 0 by omega]; simp [upTo]
      have all := enter.seq (RecordedContractN.dowhile (Inv s xs) (xs.length - 1) 4
        (fun k _ => back l good det g1 k) (last l good det g1))
      obtain ⟨u, path, here, done, log⟩ := all s start (startSnap s)
      exact ⟨10, _, u, path, here, by decide +kernel, by simp only [stepCount, none, if_false]; omega, done, log⟩
  obtain ⟨i, k, u, path, here, ret, cost, ⟨t, snap, sp, mem, same, val⟩, log⟩ := whole
  refine Finish.atRet (i := i) (out := t) l good det ret path here snap log low lr (same 30 (by decide) (by decide)) (fun v h => ?_) cost
  refine ⟨t.g, memory s, ?_, same, val, (fun _ no => nomatch no), OthersUnchanged.start s _, ⟨.inl rfl, trivial⟩, ⟨trivial, trivial⟩⟩
  rw [← sp, ← mem]; exact ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.2⟩

end OpenDoor.sum
end

#print axioms OpenDoor.sum.result
