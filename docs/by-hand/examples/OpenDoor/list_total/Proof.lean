import OpenDoor.list_total.Goal
import OpenDoor.list_total.Paths
import CertiFFI.Card.Entry.CallSafety.ListMemory
import CertiFFI.Card.Entry.CallSafety.LoopScalar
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
namespace OpenDoor.list_total
open Steps.list_total Linked
abbrev G := Vector (BitVec 64) 31
abbrev addr (s : State) (i : Nat) := (links.place i).address s
abbrev scope (s : State) (n : Nat) := InAreas (footprint links cell s n)
theorem loadW (d : BitVec 32) :
    IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth d) = d.setWidth 64 := by
  rw [KitLoad.castWidth_same]
  apply BitVec.eq_of_toNat_eq
  rw [KitLoad.loadVal_w_zx (by decide), BitVec.toNat_setWidth]
  exact (Nat.mod_eq_of_lt (by have := d.isLt; omega)).symm

def Inv (s : State) (ns : List Item) (i : Nat) (u : State) : Prop :=
  ∃ t, atSnap s t u ∧ t.sp = s.regs.SP_EL0 ∧ t.V = memory s ∧ Kept 3 s t.g ∧
    t.g[1] = addr s i ∧ t.g[0] = total (ns.take i)

theorem addValue (g : G) :
    (AddSubShift.result false false ⟨1,0,2,0,0,0⟩ (KitL1.onGpr g)).1 = g[0] + g[2] := by
  rw [Scalar.addLslX _ _ _ _ _ (by decide) (by decide)]
  exact congrArg _ (BitVec.shiftLeft_zero _)

theorem startRegs (s : State) :
    (path0.after1 image (initial s)).g = (s.regs.gpr.setIfInBounds 1 (addr s 0)).setIfInBounds 0 0#64 := by
  dsimp only [path0.after1,path0.after0]
  rw [Transfer.zeroX, Transfer.copyX _ _ _ (by decide)]
  rfl

theorem roundRegs (t : StateSnap) (w : BitVec 32) (p : BitVec 64) :
    (path2.after6 image t w p).g =
      ((t.g.setIfInBounds 2 (w.setWidth 64)).setIfInBounds 1 p).setIfInBounds 0
        (t.g[0] + w.setWidth 64) := by
  dsimp only [path2.after6,path2.after5,path2.after4]
  rw [loadW,Transfer.loadX,addValue]
  simp

theorem more {ns : List Item} {i : Nat} (hi : i < ns.length) :
    total (ns.take (i+1)) = total (ns.take i) + (count ns[i]).setWidth 64 := by
  rw [List.take_add_one,List.getElem?_eq_getElem hi]
  unfold total
  rw [List.foldl_append]
  rfl

section
variable {plan : AccessPlan} {E : Env} (l : Loaded image plan E) (good : E.Safe) (det : CodeDet E.code)
  {s : State} {ns : List Item} (ends : links.Ends s ns.length)
  (given : ∀ i (hi : i < ns.length), BlockGiven (links.node cell i) E s ns[i])
include l good det ends

theorem enter (empty : Bool) (e : decide (ns.length = 0) = empty) :
    RecordedContractN plan E (scope s ns.length) (if empty then 3 else 4)
      (site image 0) (site image (if empty then 8 else 4))
      (atSnap s (initial s)) (Inv s ns 0) := by
  have reg1 : (path0.after1 image (initial s)).g[1] = addr s 0 := by rw [startRegs]; simp
  have test := CompareValue.cbzX _ 1 (by decide) reg1
  have eq : (addr s 0 = 0#64) ↔ ns.length = 0 := by
    constructor
    · intro z
      apply Classical.byContradiction
      intro n
      exact ends.1 0 (by omega) z
    · intro z
      have zz := ends.2
      rw [z] at zz
      exact zz
  have guard' : cbzIsZero 1#1 1 (path0.after1 image (initial s)).g = empty := by
    rw [test,← e]; simp only [eq]
  have body : RecordedContractN plan E (scope s ns.length) (if empty then 3 else 4)
      (site image 0) (site image (if empty then 8 else 4))
      (atSnap s (initial s)) (atSnap s (path0.out image (initial s))) := by
    cases empty
    · exact path1.body (img := image) l good det s _ _ guard'
    · exact path0.body (img := image) l good det s _ _ guard'
  intro u here snap
  obtain ⟨v,go,there,out,log⟩ := body u here snap
  refine ⟨v,go,there,⟨_,out,rfl,rfl,?_,reg1,?_⟩,log⟩
  · intro j hj h
    dsimp only [path0.out,path0.after2]
    rw [startRegs]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  · dsimp only [path0.out,path0.after2]
    rw [startRegs]
    simp [total]

include given
theorem round (i : Nat) (hi : i < ns.length) (again : Bool)
    (e : decide (i+1 < ns.length) = again) :
    RecordedContractN plan E (scope s ns.length) 4 (site image 4) (site image (if again then 4 else 8))
      (Inv s ns i) (Inv s ns (i+1)) := by
  intro u here ⟨t,snap,sp,mem,same,cur,sum⟩
  have g := given i hi
  let w := count ns[i]
  let p := addr s (i+1)
  have span : SpanAt (scope s ns.length) (addr s i + BitVec.ofNat 64 16) 4 4 :=
    g.span (member (c := links) (b := cell) hi) (off := 16) (show 16+4 ≤ 24 by decide)
      (show 8%4 = 0 by decide) (by decide)
  have perm : ReadOK s (memory s) (addr s i + BitVec.ofNat 64 16) 4 w :=
    g.loadNow (.inl rfl) (off := 16) (show 16+4 ≤ 24 by decide) ((g.holds (.inl rfl)).2.2.1 0 (by decide))
  rw [← cur] at span perm
  rw [← mem] at perm
  have f := Linked.followAt (c := links) (b := cell) hi g (ends.1 _ hi) (.inl rfl) (by decide) (by decide) (by decide)
  have loc : (path2.after4 image t w).g[1] = (links.place i).address s := by
    dsimp only [path2.after4]
    rw [Vector.getElem_setIfInBounds_ne (by decide) (by decide)]
    exact cur
  rw [← loc,← mem] at f
  have reg1 : (path2.after6 image t w p).g[1] = p := by rw [roundRegs]; simp
  have test := CompareValue.cbzX _ 1 (by decide) reg1
  have guard' : (!cbzIsZero 1#1 1 (path2.after6 image t w p).g) = again := by
    rw [test,← e]
    by_cases lt : i+1 < ns.length
    · rw [decide_eq_true lt,decide_eq_false (show p ≠ 0#64 from ends.1 _ lt)]
      rfl
    · have eq : i+1 = ns.length := by omega
      have z : p = 0#64 := by unfold p addr; rw [eq]; exact ends.2
      rw [decide_eq_false lt,decide_eq_true z]
      rfl
  have body : RecordedContractN plan E (scope s ns.length) 4 (site image 4) (site image (if again then 4 else 8))
      (atSnap s t) (atSnap s (path2.out image t w p)) := by
    cases again
    · exact path3.body (img := image) l good det s _ t w p span perm f.1 f.2 guard'
    · exact path2.body (img := image) l good det s _ t w p span perm f.1 f.2 guard'
  obtain ⟨v,go,there,out,log⟩ := body u here snap
  refine ⟨v,go,there,⟨_,out,sp,mem,?_,reg1,?_⟩,log⟩
  · intro j hj h
    dsimp only [path2.out,path2.after7]
    rw [roundRegs]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact same j hj h
  · dsimp only [path2.out,path2.after7]
    rw [roundRegs,Vector.getElem_setIfInBounds_self (by decide),more hi,sum]
end

theorem result : Goal := by
  intro plan E s l good det start _ x _ ns ends given _ _ _ low lr
  replace l : Loaded image plan E := l
  have whole : ∃ k, k+1 = cost ns.length ∧ RecordedContractN plan E (scope s ns.length) k
      (site image 0) (site image 8) (atSnap s (initial s)) (Inv s ns ns.length) := by
    by_cases h : ns.length = 0
    · refine ⟨3,by rw [cost,ite_eq_left h],?_⟩
      have a := enter l good det ends true (decide_eq_true h)
      rw [h] at a ⊢
      exact a
    · let m := ns.length-1
      have hm : m+1 = ns.length := by omega
      have a := Linked.advance (entry := 4) (stride := 4) (mid := site image 4) (Inv s ns) m
        (enter l good det ends false (decide_eq_false h))
        (fun i hi => round l good det ends given i (by omega) true (decide_eq_true (by omega)))
      have b := a.seq (round l good det ends given m (by omega) false (decide_eq_false (by omega)))
      rw [hm] at b
      exact ⟨_,by rw [cost,ite_eq_right h]; omega,b⟩
  obtain ⟨k,steps,body⟩ := whole
  obtain ⟨u,go,here,⟨t,snap,sp,mem,same,_,value⟩,log⟩ := body s start (startSnap s)
  rw [List.take_length] at value
  refine Finish.atRet (i := 8) (out := t) l good det (by decide +kernel) go here snap log low lr
    (same 30 (by decide) (by decide)) (fun v hv => ?_) steps
  have clean := finishSnap hv sp
  rw [mem] at clean
  exact ⟨t.g,memory s,clean,same,value,(fun _ h => nomatch h),rfl,OthersUnchanged.start s _,trivial,rfl⟩
end OpenDoor.list_total
end

