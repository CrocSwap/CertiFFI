import OpenDoor.list_find.Goal
import OpenDoor.list_find.Paths
import CertiFFI.Card.Entry.CallSafety.ListMemory
noncomputable section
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
set_option maxHeartbeats 1200000
namespace OpenDoor.list_find
open Steps.list_find Linked
abbrev G := Vector (BitVec 64) 31
abbrev addr (s : State) (i : Nat) := (links.place i).address s
abbrev scope (s : State) (n : Nat) := InAreas (footprint links cell s n)
def Inv (s : State) (i : Nat) (u : State) : Prop :=
  ∃ t, atSnap s t u ∧ t.sp = s.regs.SP_EL0 ∧ t.V = memory s ∧ Kept 3 s t.g ∧
    t.g[0] = addr s i ∧ t.g[1] = s.regs.gpr[1]
def Done (s : State) (ns : List Item) (u : State) : Prop :=
  ∃ t, atSnap s t u ∧ t.sp = s.regs.SP_EL0 ∧ t.V = memory s ∧ Kept 3 s t.g ∧
    Points links cell s ns.length t.g[0] (position s ns)


theorem cmp (g : G) :
    condHolds 1 (AddSubShift.result true true ⟨1,0,1,0,2,31⟩ (KitL1.onGpr g)).2 =
    decide (g[2] ≠ g[1]) := by
  change condHolds 1#4 (FlagValue.arithmetic true (KitL1.rd64G 2 g)
    (KitL1.rd64G 1 g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, WordResult.read64 g 2 (by decide),
    WordResult.read64 g 1 (by decide), CompareValue.sub_ne (.inr rfl)]
  rfl

theorem compareKey (t : StateSnap) (d : BitVec 64) :
    ∃ fl, (path2.after5 image t d).fl = some fl ∧ condHolds 1 fl = decide (d ≠ t.g[1]) := by
  dsimp only [path2.after5,path2.after4]
  refine ⟨_,rfl,?_⟩
  rw [cmp,Transfer.loadX]
  simp

theorem preserved (t : StateSnap) (d : BitVec 64) (j : Nat) (hj : j < 31) (ne : j ≠ 2) :
    (path2.after6 image t d).g[j] = t.g[j] := by
  dsimp only [path2.after6,path2.after5,path2.after4]
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]

theorem nextReg (t : StateSnap) (d p : BitVec 64) :
    (path2.after2 image t d p).g[0] = p := by
  dsimp only [path2.after2]
  rw [Transfer.loadX]; simp

theorem nextOthers (t : StateSnap) (d p : BitVec 64) (j : Nat) (hj : j < 31) (nz : j ≠ 0) (ne : j ≠ 2) :
    (path2.after2 image t d p).g[j] = t.g[j] := by
  dsimp only [path2.after2]
  rw [Vector.getElem_setIfInBounds_ne hj (by omega)]
  exact preserved t d j hj ne

theorem readKey {s : State} {E : Env} {ns : List Item}
    {i : Nat} (hi : i < ns.length) (g : BlockGiven (links.node cell i) E s ns[i])
    {t : StateSnap} (mem : t.V = memory s) (cur : t.g[0] = addr s i) :
    let a := baseOf t.g t.sp 0 + BitVec.ofInt 64 8
    SpanAt (scope s ns.length) a 8 8 ∧ ReadOK s t.V a 8 (key ns[i]) := by
  have word : Versions.wordView (memory s) ((links.node cell i).base s + BitVec.ofNat 64 8) 8 (key ns[i]) :=
    (g.holds (.inl rfl)).2.1 0 (by decide)
  change SpanAt _ (t.g[0] + BitVec.ofNat 64 8) _ _ ∧ ReadOK s t.V (t.g[0] + BitVec.ofNat 64 8) _ _
  rw [cur, mem]
  exact ⟨g.span (member (c := links) (b := cell) hi) (off := 8) (show 8 + 8 ≤ 24 by decide) (show 8 % 8 = 0 by decide) (by decide),
    g.loadNow (.inl rfl) (off := 8) (show 8 + 8 ≤ 24 by decide) word⟩

theorem readNext {s : State} {E : Env} {ns : List Item}
    {i : Nat} (hi : i < ns.length) (g : BlockGiven (links.node cell i) E s ns[i])
    (live : addr s i ≠ 0) {t : StateSnap} (mem : t.V = memory s) (cur : t.g[0] = addr s i) :
    let z := path2.after6 image t (key ns[i])
    let a := baseOf z.g z.sp 0 + BitVec.ofInt 64 0
    SpanAt (scope s ns.length) a 8 8 ∧ ReadOK s z.V a 8 (addr s (i+1)) := by
  have loc := (preserved t (key ns[i]) 0 (by decide) (by decide)).trans cur
  have f := Linked.followAt (c := links) (b := cell) hi g live (.inl rfl) (by decide) (by decide) (by decide)
  dsimp only
  unfold addr at loc
  rw [← loc, ← mem] at f
  exact f

theorem mismatch {s : State} {ns : List Item} {i : Nat} (hi : i < ns.length)
    (before : i < index s ns) {t : StateSnap} (wanted : t.g[1] = s.regs.gpr[1]) :
    ∃ fl, (path2.after5 image t (key ns[i])).fl = some fl ∧ condHolds 1 fl = true := by
  have miss : (key ns[i] == s.regs.gpr[1]) = false :=
    List.not_of_lt_findIdx (p := fun x => key x == s.regs.gpr[1]) (xs := ns) before
  obtain ⟨fl, hf, eq⟩ := compareKey t (key ns[i])
  refine ⟨fl, hf, eq.trans (decide_eq_true ?_)⟩
  rw [wanted]
  simpa using miss

section
variable {plan : AccessPlan} {E : Env} (l : Loaded image plan E) (good : E.Safe) (det : CodeDet E.code)
  {s : State} {ns : List Item} (ends : links.Ends s ns.length)
  (given : ∀ i (hi : i < ns.length), BlockGiven (links.node cell i) E s ns[i])
include l good det ends given

theorem back (i : Nat) (hi : i+1 < ns.length) (before : i < index s ns) :
    RecordedContractN plan E (scope s ns.length) 5 (site image 4) (site image 4) (Inv s i) (Inv s (i+1)) := by
  intro u here ⟨t, snap, sp, mem, same, cur, wanted⟩
  have h : i < ns.length := by omega
  obtain ⟨span, perm⟩ := readKey (ns := ns) h (given i h) mem cur
  obtain ⟨span', perm'⟩ := readNext (ns := ns) h (given i h) (ends.1 i h) mem cur
  have test := CompareValue.cbzX _ 0 (by decide) (nextReg t (key ns[i]) (addr s (i+1)))
  obtain ⟨v, go, there, out, log⟩ := path3.body (img := image) l good det s _ t (key ns[i]) (addr s (i+1))
    span perm (mismatch h before wanted) span' perm' (test.trans (decide_eq_false (ends.1 _ hi))) u here snap
  refine ⟨v, go, there, ⟨_, out, sp, mem, ?_, nextReg t _ _, ?_⟩, log⟩
  · intro j hj hj'
    exact (nextOthers t (key ns[i]) (addr s (i+1)) j hj (by omega) (by omega)).trans (same j hj hj')
  · exact (nextOthers t (key ns[i]) (addr s (i+1)) 1 (by decide) (by decide) (by decide)).trans wanted

theorem reach (m : Nat) (hm : m < ns.length) (before : m ≤ index s ns) :
    RecordedContractN plan E (scope s ns.length) (1 + m * 5) (site image 0) (site image 4)
      (atSnap s (initial s)) (Inv s m) := by
  refine advance (Inv s) m ?_ (fun i hi => back l good det ends given i (by omega) (by omega))
  intro u here snap
  have test : cbzIsZero 1 0 (initial s).g = decide (addr s 0 = 0#64) := CompareValue.cbzX (initial s).g 0 (by decide) (v := addr s 0) rfl
  obtain ⟨v, go, there, out, log⟩ := path0.body (img := image) l good det s (scope s ns.length) (initial s)
    (by rw [test.trans (decide_eq_false (ends.1 0 (by omega)))]; rfl) u here snap
  exact ⟨v, go, there, ⟨_, out, rfl, rfl, fun _ _ _ => rfl, rfl, rfl⟩, log⟩

omit ends in
theorem hit (hi : index s ns < ns.length) :
    RecordedContractN plan E (scope s ns.length) 3 (site image 4) (site image 7)
      (Inv s (index s ns)) (Done s ns) := by
  intro u here ⟨t, snap, sp, mem, same, cur, wanted⟩
  obtain ⟨span, perm⟩ := readKey (ns := ns) hi (given _ hi) mem cur
  have found : (key ns[index s ns] == s.regs.gpr[1]) = true :=
    List.findIdx_getElem (p := fun x => key x == s.regs.gpr[1]) (xs := ns) (w := hi)
  have eq : key ns[index s ns] = t.g[1] := (beq_iff_eq.mp found).trans wanted.symm
  obtain ⟨fl, hf, test⟩ := compareKey t (key ns[index s ns])
  obtain ⟨v, go, there, out, log⟩ := path4.body (img := image) l good det s _ t (key ns[index s ns])
    span perm ⟨fl, hf, by rw [test, eq]; simp⟩ u here snap
  refine ⟨v, go, there, ⟨_, out, sp, mem, ?_, ?_⟩, log⟩
  · intro j hj h
    exact (preserved t (key ns[index s ns]) j hj (by omega)).trans (same j hj h)
  · rw [position, ite_eq_left hi]
    exact ⟨hi, (preserved t (key ns[index s ns]) 0 (by decide) (by decide)).trans cur⟩

theorem miss (m : Nat) (hm : m+1 = ns.length) (no : ¬index s ns < ns.length) :
    RecordedContractN plan E (scope s ns.length) 6 (site image 4) (site image 9) (Inv s m) (Done s ns) := by
  intro u here ⟨t, snap, sp, mem, same, cur, wanted⟩
  have h : m < ns.length := by omega
  obtain ⟨span, perm⟩ := readKey (ns := ns) h (given m h) mem cur
  obtain ⟨span', perm'⟩ := readNext (ns := ns) h (given m h) (ends.1 m h) mem cur
  have zero : addr s (m+1) = 0 := hm.symm ▸ ends.2
  have test := CompareValue.cbzX _ 0 (by decide) (nextReg t (key ns[m]) (addr s (m+1)))
  obtain ⟨v, go, there, out, log⟩ := path2.body (img := image) l good det s _ t (key ns[m]) (addr s (m+1))
    span perm (mismatch h (by omega) wanted) span' perm' (test.trans (decide_eq_true zero)) u here snap
  refine ⟨v, go, there, ⟨_, out, sp, mem, ?_, ?_⟩, log⟩
  · intro j hj hj'
    dsimp only [path2.out,path2.after8,path2.after3]
    rw [Vector.getElem_setIfInBounds_ne hj (by omega)]
    exact (nextOthers t _ _ j hj (by omega) (by omega)).trans (same j hj hj')
  · rw [position, ite_eq_right no]
    dsimp only [Points,path2.out,path2.after8,path2.after3]
    rw [Transfer.zeroX]; simp
end

theorem result : Goal := by
  intro plan E s l good det start _ x _ ns ends given _ _ _ low lr
  replace l : Loaded image plan E := l
  have whole : ∃ (i k : Nat) (u : State), Run E k s u ∧ At E (site image i) u ∧ Layout.retOK listing i = true ∧
      k+1 = cost s ns ∧ Done s ns u ∧ Recorded plan E (scope s ns.length) k s u := by
    by_cases hi : index s ns < ns.length
    · have all := (reach l good det ends given _ hi (Nat.le_refl _)).seq (hit l good det given hi)
      obtain ⟨u, go, here, done, log⟩ := all s start (startSnap s)
      exact ⟨7, _, u, go, here, by decide +kernel, by simp only [cost, hi, ite_true]; omega, done, log⟩
    by_cases h : ns.length = 0
    · have z : addr s 0 = 0 := h ▸ ends.2
      have test : cbzIsZero 1 0 (initial s).g = decide (addr s 0 = 0#64) := CompareValue.cbzX (initial s).g 0 (by decide) (v := addr s 0) rfl
      obtain ⟨u, go, here, out, log⟩ := path1.body (img := image) l good det s (scope s ns.length) (initial s)
        (by rw [test.trans (decide_eq_true z)]; rfl) s start (startSnap s)
      refine ⟨7, 2, u, go, here, by decide +kernel, by rw [cost, ite_eq_right hi, h],
        ⟨_, out, rfl, rfl, fun _ _ _ => rfl, ?_⟩, log⟩
      rw [position, ite_eq_right hi]
      exact z
    · have all := (reach l good det ends given (ns.length-1) (by omega) (by omega)).seq
        (miss l good det ends given _ (by omega) hi)
      obtain ⟨u, go, here, done, log⟩ := all s start (startSnap s)
      exact ⟨9, _, u, go, here, by decide +kernel, by rw [cost, ite_eq_right hi]; omega, done, log⟩
  obtain ⟨i,k,u,go,here,ret,steps,⟨t,snap,sp,mem,same,val⟩,log⟩ := whole
  refine Finish.atRet (i := i) (out := t) l good det ret go here snap log low lr
    (same 30 (by decide) (by decide)) (fun v hv => ?_) steps
  have clean := finishSnap hv sp
  rw [mem] at clean
  exact ⟨t.g, memory s, clean, same, trivial, (fun _ h => nomatch h), val,
    OthersUnchanged.start s _, trivial, rfl⟩
end OpenDoor.list_find
end

