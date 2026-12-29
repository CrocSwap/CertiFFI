module
public import OpenDoor.draw
public import OpenDoor.draw.Paths
public import CertiFFI.Card.Entry.CallSafety.StructRead
public import CertiFFI.Card.Entry.CallSafety.CompareValue
public import CertiFFI.Card.Entry.CallSafety.LoopScalar

@[expose] public noncomputable section
namespace OpenDoor.draw
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.draw

/-! ## 1. The claim: the library's words, the numbers of this function -/

/-- x0 points to a struct of 16 bytes at a multiple of 8. Field seed: 8 bytes at 0. Field count: 8 bytes at 8. -/
abbrev block : Claim.Block := ⟨0, 16, 8, [⟨0, 8, 1⟩, ⟨8, 8, 1⟩], false⟩

/-- One round, modulo 2^64. -/
def next (x : BitVec 64) : BitVec 64 := x * 5 + 1

/-- What the function returns: `count` rounds, starting from `seed`. -/
def model (seed count : BitVec 64) : BitVec 64 := Nat.repeat next count.toNat seed


/-! ## 2. From instructions to registers: one round of the loop -/

theorem after0 (t : StateSnap) : (path2.out image t).g[0] = next t.g[0] := by
  change ((((t.g.setIfInBounds 0 (AddSubShift.result false false ⟨1, 0, 0, 2, 0, 0⟩ (KitL1.onGpr t.g)).1).setIfInBounds 1
    _).setIfInBounds 0 (KitL1.addSubImmU false ⟨1, 0, 0, 1, 0⟩ (snapRegs _ _ _ 0#4)).1))[0] = _
  rw [Scalar.written _ (by decide) rfl, Transfer.addImm _ _ _ _ _ _ (by decide)]
  change ((t.g.setIfInBounds 0 _).setIfInBounds 1 _)[0] + 1#64 = _
  rw [Scalar.kept _ (by decide) (by decide), Scalar.written _ (by decide) rfl,
    Scalar.addLslX _ _ _ _ _ (by decide) (by decide)]
  change t.g[0] + t.g[0] <<< 2 + 1#64 = t.g[0] * 5 + 1
  bv_omega

theorem after1 (t : StateSnap) : (path2.out image t).g[1] = t.g[1] - 1 := by
  change (((t.g.setIfInBounds 0 _).setIfInBounds 1
    (KitL1.addSubImmU true ⟨1, 1, 1, 1, 0⟩ (snapRegs _ (t.g.setIfInBounds 0 _) _ 0#4)).1).setIfInBounds 0 _)[1] = _
  rw [Scalar.kept _ (by decide) (by decide), Scalar.written _ (by decide) rfl, Scalar.subX _ _ _ _ _ _ (by decide)]
  change (t.g.setIfInBounds 0 _)[1] - 1#64 = _
  rw [Scalar.kept _ (by decide) (by decide)]
  rfl

theorem others (t : StateSnap) (j : Nat) (hj : j < 31) (hi : 2 ≤ j) : (path2.out image t).g[j] = t.g[j] := by
  change (((t.g.setIfInBounds 0 _).setIfInBounds 1 _).setIfInBounds 0 _)[j] = _
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]

/-- SUBS x1, x1, #1 sets the flags of the comparison of x1 with 1. -/
theorem flags (g : Vector (BitVec 64) 31) (pc sp : BitVec 64) :
    (KitL1.addSubImmU true ⟨1, 1, 1, 1, 0⟩ (snapRegs pc g sp 0#4)).2 = FlagValue.arithmetic true g[1] 1#64 := by
  rfl

/-- The branch back is taken exactly when x1 was not 1. -/
theorem again (t : StateSnap) :
    ∃ fl, (path2.after4 image t).fl = some fl ∧ condHolds 1 fl = decide (t.g[1] ≠ 1#64) := by
  refine ⟨_, rfl, ?_⟩
  rw [flags]
  change condHolds 1#4 _ = _
  rw [CompareValue.sub_ne (.inr rfl)]
  change decide ((t.g.setIfInBounds 0 _)[1] ≠ 1#64) = _
  rw [Scalar.kept _ (by decide) (by decide)]

/-! ## 3. The loop: what holds before each round -/

/-- `k + 1` rounds are left. x1 holds that number, and x0 the value after the rounds done so far. -/
def Inv (s : State) (seed count : BitVec 64) (k : Nat) (u : State) : Prop :=
  ∃ t, atSnap s t u ∧ t.sp = s.regs.SP_EL0 ∧ t.V = Claim.memory s ∧ Claim.Kept 2 s t.g ∧
    t.g[1].toNat = k + 1 ∧ k + 1 ≤ count.toNat ∧ t.g[0] = Nat.repeat next (count.toNat - (k + 1)) seed

/-- What holds before the return. -/
def Done (s : State) (seed count : BitVec 64) (u : State) : Prop :=
  ∃ t, atSnap s t u ∧ t.sp = s.regs.SP_EL0 ∧ t.V = Claim.memory s ∧ Claim.Kept 2 s t.g ∧ t.g[0] = model seed count

section
variable {plan : AccessPlan} {E : Env} (l : Loaded image plan E) (good : E.Safe) (det : CodeDet E.code)
  (s : State) (P : BitVec 64 → Prop) (seed count : BitVec 64)
include l good det

theorem back (k : Nat) : RecordedContractN plan E P 4 (site image 2) (site image 2)
    (Inv s seed count (k + 1)) (Inv s seed count k) := by
  intro u here ⟨t, snap, sp, mem, same, left, le, val⟩
  have ne : t.g[1] ≠ 1#64 := by bv_omega
  obtain ⟨fl, some, holds⟩ := again t
  obtain ⟨v, path, there, snap', log⟩ := path2.body l good det s P t ⟨fl, some, by rw [holds]; exact decide_eq_true ne⟩ u here snap
  refine ⟨v, path, there, ⟨_, snap', sp, mem, fun j hj hi => (others t j hj hi).trans (same j hj hi), ?_, by omega, ?_⟩, log⟩
  · rw [after1]; bv_omega
  · rw [after0, val, show count.toNat - (k + 1) = count.toNat - (k + 1 + 1) + 1 by omega]
    rfl

theorem last : RecordedContractN plan E P 4 (site image 2) (site image 6)
    (Inv s seed count 0) (Done s seed count) := by
  intro u here ⟨t, snap, sp, mem, same, left, le, val⟩
  have eq : t.g[1] = 1#64 := by bv_omega
  obtain ⟨fl, some, holds⟩ := again t
  obtain ⟨v, path, there, snap', log⟩ := path3.body l good det s P t ⟨fl, some, by rw [holds]; exact decide_eq_false (by simp [eq])⟩ u here snap
  refine ⟨v, path, there, ⟨_, snap', sp, mem, fun j hj hi => (others t j hj hi).trans (same j hj hi), ?_⟩, log⟩
  change (path2.out image t).g[0] = _
  rw [after0, val, model]
  conv => rhs; rw [show count.toNat = count.toNat - (0 + 1) + 1 by omega]
  rfl
end

/-! ## 4. The whole function -/

theorem result : Claim.ReadsBlocks 64 code [block] 2 0 (fun _ x => 3 + 4 * x.1.2.1[0].toNat)
    (fun _ x => model x.1.1[0] x.1.2.1[0]) := by
  intro plan E s l good det start x given low lr
  replace l : Loaded image plan E := l
  replace given : Claim.BlockGiven block s x.1 := given.1
  have x0 : Claim.arg 64 s 0 = s.regs.gpr[0] := by simp [Claim.arg, Claim.reg]
  have inside : ∀ p, Claim.bytes (Claim.arg 64 s block.reg) block.size p →
      Claim.InAreas (Claim.areas s [block] x) p := fun _ h => ⟨_, .head _, h⟩
  have a := given.holds.1 0 (by decide)
  have b := given.holds.2.1 0 (by decide)
  have addr : baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 0 =
      Claim.arg 64 s 0 + BitVec.ofNat 64 0 := by rw [x0]; rfl
  have span : SpanAt (Claim.InAreas (Claim.areas s [block] x))
      (baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 0) 16 8 := by
    rw [addr]; exact given.span inside (by decide) (by decide) (by decide)
  have grant : ReadOK s (initial s).V (baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 0) 16
      (SvebM1b.pair16 x.1.1[0] x.1.2.1[0]) := by
    rw [addr]; exact given.load (by decide) (Claim.pairX a b)
  dsimp only
  generalize x.1.1[0] = seed at *
  generalize x.1.2.1[0] = count at *
  have test : cbzIsZero 1 1 (path1.after0 image (initial s) seed count).g = decide (count = 0#64) :=
    CompareValue.cbzX _ 1 (by decide) (by
      change (((initial s).g.setIfInBounds 0 seed).setIfInBounds 1 count)[1] = _
      exact Scalar.written _ (by decide) rfl _)
  have same : Claim.Kept 2 s (path1.out image (initial s) seed count).g := by
    intro j hj hi
    change (((initial s).g.setIfInBounds 0 seed).setIfInBounds 1 count)[j] = _
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    rfl
  have g0 : (path1.out image (initial s) seed count).g[0] = seed := by
    change (((initial s).g.setIfInBounds 0 seed).setIfInBounds 1 count)[0] = _
    rw [Scalar.kept _ (by decide) (by decide), Scalar.written _ (by decide) rfl]
  have g1 : (path1.out image (initial s) seed count).g[1] = count := by
    change (((initial s).g.setIfInBounds 0 seed).setIfInBounds 1 count)[1] = _
    exact Scalar.written _ (by decide) rfl _
  have whole : ∃ u, Run E (2 + 4 * count.toNat) s u ∧ At E (site image 6) u ∧ Done s seed count u ∧
      Recorded plan E (Claim.InAreas (Claim.areas s [block] x)) (2 + 4 * count.toNat) s u := by
    by_cases none : count = 0#64
    · obtain ⟨u, path, there, snap, log⟩ := path0.body l good det s _ (initial s) seed count span grant
        (test.trans (decide_eq_true none)) s start (startSnap s)
      subst none
      exact ⟨u, path, there, ⟨_, snap, rfl, rfl, same, g0⟩, log⟩
    · have enter : RecordedContractN plan E (Claim.InAreas (Claim.areas s [block] x)) 2 (site image 0) (site image 2)
          (atSnap s (initial s)) (Inv s seed count (count.toNat - 1)) := by
        intro v here snap
        obtain ⟨u, path, there, snap', log⟩ := path1.body l good det s _ (initial s) seed count span grant
          (test.trans (decide_eq_false none)) v here snap
        refine ⟨u, path, there, ⟨_, snap', rfl, rfl, same, ?_, by bv_omega, ?_⟩, log⟩
        · rw [g1]; bv_omega
        · rw [g0, show count.toNat - (count.toNat - 1 + 1) = 0 by bv_omega]; rfl
      have all := enter.seq (RecordedContractN.dowhile (Inv s seed count) (count.toNat - 1) 4
        (fun k _ => back l good det s _ seed count k) (last l good det s _ seed count))
      rw [show (count.toNat - 1 + 1) * 4 = 4 * count.toNat by bv_omega] at all
      exact all s start (startSnap s)
  obtain ⟨u, path, there, ⟨t, snap, sp, mem, same, val⟩, log⟩ := whole
  refine Finish.atRet (i := 6) (out := t) l good det (by decide +kernel)
    path there snap log low lr (same 30 (by decide) (by decide)) (fun v h => ?_) (by omega)
  refine ⟨t.g, ?_, same, ?_⟩
  · rw [← sp, ← mem]; exact ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.2⟩
  · simpa [Claim.reg] using val

end OpenDoor.draw
end

#print axioms OpenDoor.draw.result
