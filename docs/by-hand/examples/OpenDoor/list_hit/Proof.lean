import OpenDoor.list_hit.Goal
import OpenDoor.list_hit.Paths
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
namespace OpenDoor.list_hit
open Steps.list_hit Linked
abbrev G := Vector (BitVec 64) 31
abbrev addr (s : State) (i : Nat) := (links.place i).address s
abbrev scope (s : State) (n : Nat) := InAreas (footprint links cell s n)
def Inv (s : State) (i : Nat) (u : State) : Prop :=
  ∃ t, atSnap s t u ∧ t.sp = s.regs.SP_EL0 ∧ t.V = memory s ∧ Kept 3 s t.g ∧
    t.g[2] = addr s i ∧ t.g[1] = s.regs.gpr[1]
def RightMem (s : State) (ns : List Item) (V : Bytes) : Prop :=
  OthersUnchanged s (footprint links cell s ns.length) V ∧
  let ys := output (index s ns) ns
  ys.length = ns.length ∧ ∀ i (hi : i < ys.length), WrittenBlock s (links.node cell i) V ys[i]
def Done (s : State) (ns : List Item) (u : State) : Prop :=
  ∃ t, atSnap s t u ∧ t.sp = s.regs.SP_EL0 ∧ Kept 3 s t.g ∧
    t.g[0] = (if index s ns < ns.length then 1#64 else 0#64) ∧ RightMem s ns t.V

theorem updated (x : Item) :
    Updated 16 4 (count x + 1) cell.parts x (bump x) := by
  apply Updated.miss (by decide)
  apply Updated.miss (by decide)
  apply Updated.field
  apply Updated.miss (by decide)
  trivial

theorem cmp (g : G) :
    condHolds 1 (AddSubShift.result true true ⟨1,0,1,0,0,31⟩ (KitL1.onGpr g)).2 =
    decide (g[0] ≠ g[1]) := by
  change condHolds 1#4 (FlagValue.arithmetic true (KitL1.rd64G 0 g)
    (KitL1.rd64G 1 g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, WordResult.read64 g 0 (by decide),
    WordResult.read64 g 1 (by decide), CompareValue.sub_ne (.inr rfl)]
  rfl

theorem compareKey (t : StateSnap) (d : BitVec 64) :
    ∃ fl, (path2.after6 image t d).fl = some fl ∧ condHolds 1 fl = decide (d ≠ t.g[1]) := by
  dsimp only [path2.after6,path2.after5]
  refine ⟨_, rfl, ?_⟩
  rw [cmp, Transfer.loadX]
  simp

theorem preserved (t : StateSnap) (d : BitVec 64) (j : Nat) (hj : j < 31) (ne : j ≠ 0) :
    (path2.after7 image t d).g[j] = t.g[j] := by
  dsimp only [path2.after7,path2.after6,path2.after5]
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]

theorem nextReg (t : StateSnap) (d p : BitVec 64) :
    (path2.after3 image t d p).g[2] = p := by
  dsimp only [path2.after3]
  rw [Transfer.loadX]
  simp

theorem nextOthers (t : StateSnap) (d p : BitVec 64) (j : Nat) (hj : j < 31) (nz : j ≠ 0) (ne : j ≠ 2) :
    (path2.after3 image t d p).g[j] = t.g[j] := by
  dsimp only [path2.after3]
  rw [Vector.getElem_setIfInBounds_ne hj (by omega), preserved _ _ _ hj nz]

theorem entry (t : StateSnap) : (path0.after0 image t).g = t.g.setIfInBounds 2 t.g[0] := by
  dsimp only [path0.after0]
  rw [Transfer.copyX _ _ _ (by decide)]
  rfl

theorem zeroW (g : G) : KitL1.moveWideG .MoveWideOp_Z ⟨0,0,0,0⟩ g = 0#64 := by
  change KitL1.moveWideG .MoveWideOp_Z ⟨0,0,0,0⟩ (Vector.replicate 31 0) = 0#64
  decide +kernel
theorem oneW (g : G) : KitL1.moveWideG .MoveWideOp_Z ⟨0,0,1,0⟩ g = 1#64 := by
  change KitL1.moveWideG .MoveWideOp_Z ⟨0,0,1,0⟩ (Vector.replicate 31 0) = 1#64
  decide +kernel

theorem addW (g : G) :
    (AddSubShift.result false false ⟨0,0,0,0,1,1⟩ (KitL1.onGpr g)).1 =
      (g[1].setWidth 32 + g[0].setWidth 32).setWidth 64 := by
  change BitVec.setWidth 64 (ArmFull.Functions.AddWithCarry (KitL1.rd32G 1 g) (AddSubImm.opnd2 false (KitL1.rd32G 0 g <<< (0 : Nat))) (AddSubImm.cin false)).1 = _
  rw [KitL1.awc_add32,BitVec.shiftLeft_zero,WordResult.read g 1 (by decide),WordResult.read g 0 (by decide)]
  unfold WordResult.low
  rw [low_bits,low_bits]
  rfl

theorem loadW (d : BitVec 32) :
    IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth d) = d.setWidth 64 := by
  rw [KitLoad.castWidth_same]
  apply BitVec.eq_of_toNat_eq
  rw [KitLoad.loadVal_w_zx (by decide), BitVec.toNat_setWidth]
  exact (Nat.mod_eq_of_lt (by have := d.isLt; omega)).symm

theorem rightMiss {s : State} {E : Env} {ns : List Item}
    (ends : links.Ends s ns.length)
    (given : ∀ i (hi : i < ns.length), BlockGiven (links.node cell i) E s ns[i])
    (no : ¬index s ns < ns.length) : RightMem s ns (memory s) := by
  refine ⟨OthersUnchanged.start s _,?_⟩
  rw [output,dite_eq_right no]
  exact toWritten ends (fromCall ends given (.inr rfl)) (fun _ _ => PaddingKept.start s _)

theorem rightHit {s : State} {E : Env} {ns : List Item}
    (ends : links.Ends s ns.length)
    (given : ∀ i (hi : i < ns.length), BlockGiven (links.node cell i) E s ns[i])
    (sep : ApartAll [] (footprint links cell s ns.length))
    (hi : index s ns < ns.length) :
    RightMem s ns (patch (memory s) (addr s (index s ns) + BitVec.ofNat 64 16) 4
      (fun j => (count ns[index s ns] + 1).extractLsb' (8*j) 8)) := by
  have ok : Fits (layout links cell) := ⟨by decide,by decide⟩
  have out := writeCall (more := []) ends given sep rfl hi ok
    (o := 16) (w := 4) (by decide) (by decide) (fun _ => by decide)
    (updated _) (valid_free _ (by decide) _)
    (Versions.Effect.ofWord _ _ _ _) (Versions.wordView.ofPatch _ _ _ _ (by decide))
  unfold RightMem
  rw [output,dite_eq_left hi]
  exact out.2

theorem entryTest (s : State) :
    cbzIsZero 1 0 (path0.after0 image (initial s)).g = decide (addr s 0 = 0#64) := by
  rw [entry]
  apply CompareValue.cbzX _ 0 (by decide)
  simp
  rfl
theorem readKey {s : State} {E : Env} {ns : List Item}
    {i : Nat} (hi : i < ns.length) (g : BlockGiven (links.node cell i) E s ns[i])
    {t : StateSnap} (mem : t.V = memory s) (cur : t.g[2] = addr s i) :
    let a := baseOf t.g t.sp 2 + BitVec.ofInt 64 8
    SpanAt (scope s ns.length) a 8 8 ∧ ReadOK s t.V a 8 (key ns[i]) := by
  have word : Versions.wordView (memory s) ((links.node cell i).base s + BitVec.ofNat 64 8) 8 (key ns[i]) :=
    (g.holds (.inr rfl)).2.1 0 (by decide)
  change SpanAt _ (t.g[2] + BitVec.ofNat 64 8) _ _ ∧ ReadOK s t.V (t.g[2] + BitVec.ofNat 64 8) _ _
  rw [cur, mem]
  exact ⟨g.span (member (c := links) (b := cell) hi) (off := 8) (show 8 + 8 ≤ 24 by decide) (show 8 % 8 = 0 by decide) (by decide),
    g.loadNow (.inr rfl) (off := 8) (show 8 + 8 ≤ 24 by decide) word⟩

theorem readNext {s : State} {E : Env} {ns : List Item}
    {i : Nat} (hi : i < ns.length) (g : BlockGiven (links.node cell i) E s ns[i])
    (live : addr s i ≠ 0) {t : StateSnap} (mem : t.V = memory s) (cur : t.g[2] = addr s i) :
    let z := path2.after7 image t (key ns[i])
    let a := baseOf z.g z.sp 2 + BitVec.ofInt 64 0
    SpanAt (scope s ns.length) a 8 8 ∧ ReadOK s z.V a 8 (addr s (i+1)) := by
  have loc := (preserved t (key ns[i]) 2 (by decide) (by decide)).trans cur
  have f := Linked.followAt (c := links) (b := cell) hi g live (.inr rfl) (by decide) (by decide) (by decide)
  dsimp only
  unfold addr at loc
  rw [← loc, ← mem] at f
  exact f

theorem mismatch {s : State} {ns : List Item} {i : Nat} (hi : i < ns.length)
    (before : i < index s ns) {t : StateSnap} (wanted : t.g[1] = s.regs.gpr[1]) :
    ∃ fl, (path2.after6 image t (key ns[i])).fl = some fl ∧ condHolds 1 fl = true := by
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
    RecordedContractN plan E (scope s ns.length) 5 (site image 5) (site image 5) (Inv s i) (Inv s (i+1)) := by
  intro u here ⟨t, snap, sp, mem, same, cur, wanted⟩
  have h : i < ns.length := by omega
  obtain ⟨span, perm⟩ := readKey (ns := ns) h (given i h) mem cur
  obtain ⟨span', perm'⟩ := readNext (ns := ns) h (given i h) (ends.1 i h) mem cur
  have test := CompareValue.cbzX _ 2 (by decide) (nextReg t (key ns[i]) (addr s (i+1)))
  obtain ⟨v, go, there, out, log⟩ := path3.body (img := image) l good det s _ t (key ns[i]) (addr s (i+1))
    span perm (mismatch h before wanted) span' perm' (test.trans (decide_eq_false (ends.1 _ hi))) u here snap
  refine ⟨v, go, there, ⟨_, out, sp, mem, ?_, nextReg t _ _, ?_⟩, log⟩
  · intro j hj hj'
    exact (nextOthers t (key ns[i]) (addr s (i+1)) j hj (by omega) (by omega)).trans (same j hj hj')
  · exact (nextOthers t (key ns[i]) (addr s (i+1)) 1 (by decide) (by decide) (by decide)).trans wanted

theorem reach (m : Nat) (hm : m < ns.length) (before : m ≤ index s ns) :
    RecordedContractN plan E (scope s ns.length) (2 + m * 5) (site image 0) (site image 5)
      (atSnap s (initial s)) (Inv s m) := by
  refine advance (Inv s) m ?_ (fun i hi => back l good det ends given i (by omega) (by omega))
  intro u here snap
  have test := entryTest s
  obtain ⟨v, go, there, out, log⟩ := path0.body (img := image) l good det s (scope s ns.length) (initial s)
    (by rw [test.trans (decide_eq_false (ends.1 0 (by omega)))]; rfl) u here snap
  refine ⟨v, go, there, ⟨_, out, rfl, rfl, ?_, ?_, ?_⟩, log⟩
  · intro j hj h
    dsimp only [path0.out,path0.after1]
    rw [entry,Vector.getElem_setIfInBounds_ne hj (by omega)]
    rfl
  · dsimp only [path0.out,path0.after1]
    rw [entry,Vector.getElem_setIfInBounds_self (by decide)]
    rfl
  · dsimp only [path0.out,path0.after1]
    rw [entry,Vector.getElem_setIfInBounds_ne (by decide) (by decide)]
    rfl

end

theorem storeVal (g : G) :
    Sail.BitVec.castWidth (m := 4*8) (IsaWitness.Forms.Impl.LdstKit.storeData 32 1 (KitL1.onGpr g)) =
      g[1].setWidth 32 := by
  rw [KitLoad.castWidth_same,stored_w _ _ (by decide),low_bits]
  rfl

theorem hitRegs (t : StateSnap) (d : BitVec 64) (w : BitVec 32) :
    let g := (path4.after10 image t d w).g
    g[0] = 1#64 ∧ g[1].setWidth 32 = w + 1 ∧
    ∀ j (hj : j < 31), 2 ≤ j → g[j] = t.g[j] := by
  dsimp only [path4.after10,path4.after9,path4.after8]
  rw [addW,oneW,loadW]
  refine ⟨by simp,?_,?_⟩
  · simp only [Vector.getElem_setIfInBounds_self,Vector.getElem_setIfInBounds_ne,
      Nat.reduceEqDiff, ne_eq, not_false_eq_true, WriteGen.back (by decide : 32 ≤ 64)]
    rfl
  · intro j hj h
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    apply preserved
    omega

theorem baseTwo (g : G) (sp : BitVec 64) : baseOf g sp 2 = g[2] := rfl

theorem hitMem (t : StateSnap) (d : BitVec 64) (w : BitVec 32) :
    (path4.out image t d w).V = patch t.V (t.g[2] + BitVec.ofNat 64 16) 4
      (fun j => (w + 1).extractLsb' (8*j) 8) := by
  have h := hitRegs t d w
  dsimp only [path4.out,path4.after11]
  simp only [storeVal,h.2.1,baseTwo,h.2.2 2 (by decide) (by decide)]
  rfl

section
variable {plan : AccessPlan} {E : Env} (l : Loaded image plan E) (good : E.Safe) (det : CodeDet E.code)
  {s : State} {ns : List Item} (ends : links.Ends s ns.length)
  (given : ∀ i (hi : i < ns.length), BlockGiven (links.node cell i) E s ns[i])
include l good det ends given

theorem hit (sep : ApartAll [] (footprint links cell s ns.length)) (hi : index s ns < ns.length) :
    RecordedContractN plan E (scope s ns.length) 7 (site image 5) (site image 12)
      (Inv s (index s ns)) (Done s ns) := by
  intro u here ⟨t, snap, sp, mem, same, cur, wanted⟩
  let i := index s ns
  let d := key ns[i]
  let w := count ns[i]
  have g := given i hi
  obtain ⟨span, perm⟩ := readKey (ns := ns) hi g mem cur
  have found : (d == s.regs.gpr[1]) = true :=
    List.findIdx_getElem (p := fun x => key x == s.regs.gpr[1]) (xs := ns) (w := hi)
  have eq : d = t.g[1] := (beq_iff_eq.mp found).trans wanted.symm
  obtain ⟨fl, hf, test⟩ := compareKey t d
  have S : SpanAt (scope s ns.length) (addr s i + BitVec.ofNat 64 16) 4 4 :=
    g.span (member (c := links) (b := cell) hi) (off := 16) (show 16+4 ≤ 24 by decide) (show 8 % 4 = 0 by decide) (by decide)
  have R : ReadOK s (memory s) (addr s i + BitVec.ofNat 64 16) 4 w :=
    g.loadNow (.inr rfl) (off := 16) (show 16+4 ≤ 24 by decide) ((g.holds (.inr rfl)).2.2.1 0 (by decide))
  have W : WriteNormalOK E s (addr s i + BitVec.ofNat 64 16) 4 :=
    g.store (show Use.update ≠ .read by decide) (off := 16) (show 16+4 ≤ 24 by decide)
  have c8 : baseOf (path4.after7 image t d).g (path4.after7 image t d).sp 2 = addr s i :=
    (preserved t d 2 (by decide) (by decide)).trans cur
  have h := hitRegs t d w
  have c11 : baseOf (path4.after10 image t d w).g (path4.after10 image t d w).sp 2 = addr s i :=
    (h.2.2 2 (by decide) (by decide)).trans cur
  have S' := S
  rw [← c8] at S R
  rw [← mem] at R
  rw [← c11] at S' W
  obtain ⟨v, go, there, out, log⟩ := path4.body (img := image) l good det s _ t d w
    span perm ⟨fl,hf,by rw [test,eq]; simp⟩ S R S' W u here snap
  refine ⟨v, go, there, ⟨_,out,sp,?_,?_,?_⟩,log⟩
  · intro j hj j3
    exact (h.2.2 j hj (by omega)).trans (same j hj j3)
  · rw [ite_eq_left hi]
    exact h.1
  · rw [hitMem,mem,cur]
    exact rightHit ends given sep hi

theorem miss (m : Nat) (hm : m+1 = ns.length) (no : ¬index s ns < ns.length) :
    RecordedContractN plan E (scope s ns.length) 6 (site image 5) (site image 14) (Inv s m) (Done s ns) := by
  intro u here ⟨t, snap, sp, mem, same, cur, wanted⟩
  have h : m < ns.length := by omega
  obtain ⟨span, perm⟩ := readKey (ns := ns) h (given m h) mem cur
  obtain ⟨span', perm'⟩ := readNext (ns := ns) h (given m h) (ends.1 m h) mem cur
  have zero : addr s (m+1) = 0 := hm.symm ▸ ends.2
  have test := CompareValue.cbzX _ 2 (by decide) (nextReg t (key ns[m]) (addr s (m+1)))
  obtain ⟨v, go, there, out, log⟩ := path2.body (img := image) l good det s _ t (key ns[m]) (addr s (m+1))
    span perm (mismatch h (by omega) wanted) span' perm' (test.trans (decide_eq_true zero)) u here snap
  refine ⟨v, go, there, ⟨_,out,sp,?_,?_,?_⟩,log⟩
  · intro j hj hj'
    dsimp only [path2.out,path2.after13,path2.after4]
    rw [Vector.getElem_setIfInBounds_ne hj (by omega), nextOthers _ _ _ j hj (by omega) (by omega)]
    exact same j hj hj'
  · dsimp only [path2.out,path2.after13]
    rw [zeroW,ite_eq_right no]
    simp
  · have view : (path2.out image t (key ns[m]) (addr s (m+1))).V = t.V := rfl
    rw [view,mem]
    exact rightMiss ends given no
end

theorem answerBits (g : G) (P : Prop) [Decidable P] (h : g[0] = if P then 1#64 else 0#64) :
    reg 32 g 0 = if P then 1#32 else 0#32 := by
  change g[0].extractLsb' 0 32 = _
  rw [h]
  split <;> rfl

theorem result : Goal := by
  intro plan E s l good det start _ x _ ns ends given _ _ sep low lr
  replace l : Loaded image plan E := l
  have whole : ∃ (i k : Nat) (u : State), Run E k s u ∧ At E (site image i) u ∧ Layout.retOK listing i = true ∧
      k+1 = cost s ns ∧ Done s ns u ∧ Recorded plan E (scope s ns.length) k s u := by
    by_cases hi : index s ns < ns.length
    · have all := (reach l good det ends given _ hi (Nat.le_refl _)).seq (hit l good det ends given sep hi)
      obtain ⟨u, go, here, done, log⟩ := all s start (startSnap s)
      exact ⟨12, _, u, go, here, by decide +kernel, by rw [cost,ite_eq_left hi]; omega, done, log⟩
    by_cases h : ns.length = 0
    · have z : addr s 0 = 0 := h ▸ ends.2
      have test : cbzIsZero 1 0 (path1.after0 image (initial s)).g = decide (addr s 0 = 0#64) := entryTest s
      obtain ⟨u, go, here, out, log⟩ := path1.body (img := image) l good det s (scope s ns.length) (initial s)
        (by rw [test.trans (decide_eq_true z)]; rfl) s start (startSnap s)
      refine ⟨14, 4, u, go, here, by decide +kernel, by rw [cost,ite_eq_right hi,ite_eq_left h],
        ⟨_,out,rfl,?_,?_,rightMiss ends given hi⟩,log⟩
      · intro j hj j3
        dsimp only [path1.out,path1.after13,path1.after2,path1.after1,path1.after0,initial]
        rw [Vector.getElem_setIfInBounds_ne hj (by omega)]
        apply Vector.getElem_setIfInBounds_ne
        change 2 ≠ j
        omega
      · dsimp only [path1.out,path1.after13]
        rw [zeroW,ite_eq_right hi]
        simp
    · have all := (reach l good det ends given (ns.length-1) (by omega) (by omega)).seq
        (miss l good det ends given _ (by omega) hi)
      obtain ⟨u, go, here, done, log⟩ := all s start (startSnap s)
      exact ⟨14, _, u, go, here, by decide +kernel, by rw [cost,ite_eq_right hi,ite_eq_right h]; omega,done,log⟩
  obtain ⟨i,k,u,go,here,ret,steps,⟨t,snap,sp,same,val,rest,nodes⟩,log⟩ := whole
  refine Finish.atRet (i := i) (out := t) l good det ret go here snap log low lr
    (same 30 (by decide) (by decide)) (fun v hv => ?_) steps
  exact ⟨t.g,t.V,finishSnap hv sp,same,answerBits t.g _ val,(fun _ h => nomatch h),rfl,
    rest,trivial,by rw [ite_eq_left (show cell.use = .update from rfl)]; exact nodes⟩
end OpenDoor.list_hit
end

