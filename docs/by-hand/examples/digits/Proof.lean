/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.digits.Regs

noncomputable section
namespace OpenDoor.digits
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open Claim.Memory Joint Steps.digits
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

abbrev bot (s : State) := below s 32
abbrev buf (s : State) := bot s + BitVec.ofNat 64 8
abbrev dest (s : State) := output.place.address s
abbrev allAreas (s : State) (xs : Dig) := ownAll s 32 [⟨true, dest s, 1 * xs.length⟩]
abbrev scope (s : State) (xs : Dig) := InAreas (allAreas s xs)
abbrev Here (plan : AccessPlan) (E : Env) (s : State) (xs : Dig) (i : Nat) :=
  StepsTo plan E s (scope s xs) (site image i)
abbrev chunk (xs ds : Dig) (i : Nat) := ds.reverse.take i ++ xs.drop i

structure Setup (plan : AccessPlan) (E : Env) (s : State) (xs : Dig) : Prop where
  placed : Loaded image plan E
  safe : E.Safe
  det : CodeDet E.code
  room : StackGiven 32 E s
  given : ArrayGiven output E s xs
  sep : ApartAll [] (allAreas s xs)

structure Memory (s : State) (xs ds : Dig) (i : Nat) (V : Bytes) : Prop where
  localRow : LocalRow s 32 V 8 1 ds
  out : ArrayHolds s output V xs.length (chunk xs ds i)
  rest : OthersUnchanged s (allAreas s xs) V

structure Fill (s : State) (xs ds : Dig) (t : StateSnap) : Prop where
  sp : t.sp = bot s
  kept : Claim.Kept 7 s t.g
  n : t.g[0] = BitVec.ofNat 64 ds.length
  base : t.g[5] = buf s
  ptr : t.g[6] = dest s
  mem : Memory s xs ds 0 t.V

structure Copy (s : State) (xs ds : Dig) (i : Nat) (t : StateSnap) : Prop where
  sp : t.sp = bot s
  kept : Claim.Kept 7 s t.g
  n : t.g[0] = BitVec.ofNat 64 ds.length
  cur : t.g[1] = BitVec.ofNat 64 i
  top : t.g[3] = buf s + BitVec.ofNat 64 ds.length
  last : t.g[4] = BitVec.ofNat 64 (ds.length - 1)
  ptr : t.g[6] = dest s - 1#64
  mem : Memory s xs ds i t.V

variable {s : State} {xs ds : Dig} {i : Nat} {t : StateSnap} {plan : AccessPlan} {E : Env}
  {V U : Bytes}

theorem Setup.len (c : Setup plan E s xs) : xs.length = 20 := c.given.count

theorem written (hi : i < ds.length) (ho : i < xs.length) :
    (chunk xs ds i).set i ds[ds.length - 1 - i] = chunk xs ds (i+1) := by
  have hr : i < ds.reverse.length := by simpa using hi
  have len : (ds.reverse.take i).length = i := by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hr)]
  unfold chunk
  rw [List.set_append_right i _ (Nat.le_of_eq len), len, Nat.sub_self, List.drop_eq_getElem_cons ho,
    List.take_succ_eq_append_getElem hr, List.getElem_reverse, List.append_assoc]
  rfl

theorem Memory.saveByte (m : Memory s xs ds i V) (c : Setup plan E s xs)
    (hi : i < ds.length) (ho : i < xs.length) {p : W} {d : B}
    (addr : p = dest s + BitVec.ofNat 64 (1 * i)) (data : d = ds[ds.length - 1 - i])
    (view : U = patch V p 1 (fun j => d.extractLsb' (8 * j) 8)) :
    Memory s xs ds (i+1) U := by
  subst U
  obtain ⟨out, rest, eff⟩ := rowStore (k := 1) m.out m.rest addr data rfl c.given.low ho (by decide)
  rw [written hi ho] at out
  have far := c.sep.store (i := 1) (j := 0) (by change 1 < 2; decide) (by change 0 < 2; decide)
    (by decide) rfl (fun _ => ⟨List.not_mem_nil, List.not_mem_nil⟩)
    c.given.low c.room.bytes.low (off := 1 * i) (n := 1) (by change 1 * i + 1 ≤ 1 * xs.length; omega)
  have same : Versions.SameOn V _ (bot s) 32 := eff.keep far
  refine ⟨⟨m.localRow.fit, m.localRow.lane, words_same m.localRow.words ?_⟩, out, rest⟩
  exact same.slice 8 _ m.localRow.fit

abbrev localPtr (t : StateSnap) := baseOf (stage t).g (stage t).sp 3 + BitVec.ofInt 64 (-1)
abbrev loadPtr (t : StateSnap) := baseOf (fetch t).g (fetch t).sp 3 + KitL1.rd64G 5 (fetch t).g
abbrev storePtr (t : StateSnap) (d : B) :=
  baseOf (save t d).g (save t d).sp 6 + KitL1.rd64G 1 (save t d).g

theorem Fill.num (h : Fill s xs ds t) : (stage t).g[0] = BitVec.ofNat 64 (ds.length + 1) := by
  rw [stageRegs]
  simp [stageG, digitG, ptrG, h.n, BitVec.ofNat_add]

theorem Fill.top (h : Fill s xs ds t) : (stage t).g[3] = buf s + BitVec.ofNat 64 (ds.length + 1) := by
  rw [stageRegs]
  simp [stageG, digitG, ptrG, h.n, h.base, BitVec.ofNat_add]

theorem Fill.loc (h : Fill s xs ds t) :
    localPtr t = bot s + BitVec.ofNat 64 (8 + 1 * ds.length) :=
  LocalRow.sturb (k := 8) (i := ds.length) h.top

theorem Fill.value (t : StateSnap) : datum (stage t).g 2 = digit t.g[1] := by
  rw [dataEq _ 2 (by decide), stageRegs]
  simp only [stageG, digitG]
  change (((_ : G).setIfInBounds 1 _)[2]).setWidth 8 = _
  simp only [Vector.getElem_setIfInBounds_ne (by decide : 2 < 31) (by decide : 1 ≠ 2),
    Vector.getElem_setIfInBounds_self (by decide : 2 < 31)]
  exact ASCII _

theorem moreSP (t : StateSnap) : (more t).sp = t.sp := by
  dsimp only [more, path1.out, ByteAccess.storeByte, path1.after13, path1.after12, path1.after11, path1.after10, path1.after9, path1.after8, path1.after7, path1.after6, path1.after5, path1.after4]

theorem backSP (t : StateSnap) : (back t).sp = t.sp := by
  dsimp only [back, path2.out, path2.after15, path2.after14]
  exact moreSP t

theorem backView (t : StateSnap) : (back t).V = (more t).V := by
  dsimp only [back, path2.out, path2.after15, path2.after14]
  rfl

theorem Fill.advance (h : Fill s xs ds t) (c : Setup plan E s xs) (lt : ds.length < 20) :
    Fill s xs (ds ++ [digit t.g[1]]) (more t) := by
  have update := h.mem.localRow.push (U := (more t).V) c.room (by omega) h.loc (Fill.value t) rfl
  refine ⟨(moreSP t).trans h.sp, ?_, ?_, ?_, ?_, update.1, ?_, update.2.others List.mem_cons_self h.mem.rest⟩
  · intro j hj ge
    rw [moreRegs]
    simp (disch := omega) only [stageG, digitG, ptrG, Vector.getElem_setIfInBounds_ne]
    exact h.kept j hj ge
  · rw [List.length_append, List.length_singleton]
    exact h.num
  · rw [moreRegs]; simp [stageG, digitG, ptrG, h.base]
  · rw [moreRegs]; simp [stageG, digitG, ptrG, h.ptr]
  · exact update.2.array c.room c.sep (by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact c.given.low) List.mem_cons_self h.mem.out

theorem Fill.enter (h : Fill s xs ds t) (c : Setup plan E s xs) (lt : ds.length < 20) :
    Copy s xs (ds ++ [digit t.g[1]]) 0 (back t) := by
  have z := h.advance c lt
  refine ⟨(backSP t).trans h.sp, ?_, ?_, ?_, ?_, ?_, ?_, by rw [backView]; exact z.mem⟩
  · intro j hj ge
    rw [enterRegs]
    simp (disch := omega) only [stageG, digitG, ptrG, Vector.getElem_setIfInBounds_ne]
    exact h.kept j hj ge
  · rw [enterRegs]; simp [stageG, digitG, ptrG, h.n, BitVec.ofNat_add]
  · rw [enterRegs]; simp
  · rw [enterRegs]; simp [stageG, digitG, ptrG, h.n, h.base, BitVec.ofNat_add]
  · rw [enterRegs]; simp [stageG, digitG, ptrG, h.n]
  · rw [enterRegs]; simp [h.ptr]

theorem Copy.loc (h : Copy s xs ds i t) (lt : i < ds.length) :
    loadPtr t = bot s + BitVec.ofNat 64 (8 + 1 * (ds.length - 1 - i)) := by
  change (fetch t).g[3] + (fetch t).g[5] = _
  rw [fetchRegs]
  simp only [fetchG]
  simpa [fetchG, h.cur, h.top] using
    (LocalRow.reverseByte (k := 8) (n := ds.length) h.top lt)

theorem Copy.addr (h : Copy s xs ds i t) (d : B) :
    storePtr t d = dest s + BitVec.ofNat 64 (1 * i) := by
  change (save t d).g[6] + (save t d).g[1] = _
  rw [saveRegs]
  simp [fetchG, h.cur, h.ptr]
  rw [BitVec.add_comm (BitVec.ofNat 64 i), ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem Copy.value (t : StateSnap) (d : B) : datum (save t d).g 5 = d := by
  rw [dataEq _ 5 (by decide), saveRegs]
  simp

theorem Copy.advance (h : Copy s xs ds i t) (c : Setup plan E s xs)
    (lt : i < ds.length) (ho : i < xs.length) :
    Copy s xs ds (i+1) (nextS t ds[ds.length - 1 - i]) := by
  let d := ds[ds.length - 1 - i]
  have mem := h.mem.saveByte (U := (nextS t d).V) c lt ho (h.addr d) (Copy.value t d) rfl
  refine ⟨h.sp, ?_, ?_, ?_, ?_, ?_, ?_, mem⟩
  · intro j hj ge
    rw [nextRegs, saveRegs]
    simp (disch := omega) only [fetchG, Vector.getElem_setIfInBounds_ne]
    exact h.kept j hj ge
  · rw [nextRegs, saveRegs]; simp [fetchG, h.n]
  · rw [nextRegs, saveRegs]; simp [fetchG, h.cur, BitVec.ofNat_add]
  · rw [nextRegs, saveRegs]; simp [fetchG, h.top]
  · rw [nextRegs, saveRegs]; simp [fetchG, h.last]
  · rw [nextRegs, saveRegs]; simp [fetchG, h.ptr]

def Done (s : State) (xs ds : Dig) (v : State) : Prop :=
  ∃ g V, atState s g s.regs.SP_EL0 none V v ∧ Claim.Kept 7 s g ∧
    g[0] = BitVec.ofNat 64 ds.length ∧ OthersUnchanged s (allAreas s xs) V ∧
    ArrayHolds s output V xs.length (ds.reverse ++ xs.drop ds.length)

abbrev Finished (plan : AccessPlan) (E : Env) (s : State) (xs ds : Dig) :=
  Claim.Stops plan E s (scope s xs) (Done s xs ds)

theorem finish (c : Setup plan E s xs) (d : B)
    (h : Copy s xs ds ds.length (nextS t d)) (sp : t.sp = bot s)
    (here : Here plan E s xs 24 (finishS t d)) : Finished plan E s xs ds := by
  intro low lr
  have top : (finishS t d).sp = s.regs.SP_EL0 := by
    rw [up, sp, bot, below, BitVec.sub_add_cancel]
  have regs : (finishS t d).g = (nextS t d).g := rfl
  have view : (finishS t d).V = (nextS t d).V := rfl
  have ret : (finishS t d).g[30] = s.regs.gpr[30] := by
    rw [regs]; exact h.kept 30 (by decide) (by decide)
  have out := h.mem.out
  have eq : ds.reverse.take ds.length = ds.reverse := List.take_of_length_le (by simp)
  rw [chunk, eq] at out
  obtain ⟨k, v, r, cursor, snap, log⟩ := here
  refine ⟨k+1, Finish.atRet (i := 24) (out := finishS t d) c.placed c.safe c.det
    (by decide +kernel) r cursor snap log low lr ret (fun u z => ?_) rfl⟩
  refine ⟨(nextS t d).g, (nextS t d).V, ?_, h.kept, h.n, h.mem.rest, out⟩
  have f : atState s (finishS t d).g s.regs.SP_EL0 none (finishS t d).V u :=
    ⟨z.1, z.2.1, z.2.2.1.trans top, trivial, z.2.2.2.2⟩
  rw [regs, view] at f
  exact f

theorem Copy.guard (h : Copy s xs ds i t) (lt : i < ds.length) (le : ds.length ≤ 20)
    (d : B) {b : Bool} (testB : decide (i+1 ≠ ds.length) = b) :
    ∃ fl, (path3.after21 image t d).fl = some fl ∧ condHolds 1 fl = b := by
  obtain ⟨fl, eq, g⟩ := copyGuard t d
  refine ⟨fl, eq, ?_⟩
  rw [g, h.last, h.cur, ← testB]
  apply decide_eq_decide.mpr
  unfold Ne
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem fetchView (t : StateSnap) : (fetch t).V = t.V := by
  dsimp only [fetch, path3.after18, path3.after17, path3.after16]

theorem copyLoop (c : Setup plan E s xs) (le : ds.length ≤ 20)
    (fuel : Nat) (sum : i + fuel + 1 = ds.length)
    (h : Copy s xs ds i t) (here : Here plan E s xs 16 t) : Finished plan E s xs ds := by
  induction fuel generalizing i t
  all_goals
    have lt : i < ds.length := by omega
    have ho : i < xs.length := by rw [c.len]; omega
    let d := ds[ds.length - 1 - i]
    have rd := h.mem.localRow.load (mine := allAreas s xs) (i := ds.length - 1 - i)
      c.room List.mem_cons_self (by decide) (by omega) (h.loc lt)
    have perm : ReadOK s (fetch t).V (loadPtr t) 1 d := by rw [fetchView]; exact rd.2
    have wr : SpanAt (scope s xs) (storePtr t d) 1 1 ∧ WriteNormalOK E s (storePtr t d) 1 := by
      rw [h.addr]
      exact ⟨c.given.span (w := true) (.tail _ (.head _)) ho, c.given.store (by decide) ho⟩
    have step := h.advance c lt ho
  case zero =>
    have eq : i+1 = ds.length := by omega
    have testB := h.guard lt le d (b := false) (decide_eq_false (fun no => no eq))
    have path := path4.body (img := image) c.placed c.safe c.det s (scope s xs) t d
      rd.1 perm wr.1 wr.2 testB
    have last : Copy s xs ds ds.length (nextS t d) := eq ▸ step
    exact finish c d last h.sp (here.step path)
  case succ k ih =>
    have testB := h.guard lt le d (b := true) (decide_eq_true (by omega))
    have path := path3.body (img := image) c.placed c.safe c.det s (scope s xs) t d
      rd.1 perm wr.1 wr.2 testB
    exact ih (i := i+1) (by omega) step (here.step path)

theorem moreX (t : StateSnap) : (more t).g[1] = t.g[1] >>> 3 := by
  rw [moreRegs]; simp [stageG]

theorem moreGuard (h : Fill s xs ds t) (lt : ds.length < 20) {b : Bool}
    (e : decide (t.g[1] >>> 3 ≠ 0 ∧ ds.length + 1 < 20) = b) :
    ∃ fl, (path1.after12 image t).fl = some fl ∧ condHolds 9 fl = b := by
  rw [← e]
  exact goOn t _ lt h.num

theorem fillLoop (c : Setup plan E s xs) (fuel : Nat) (sum : ds.length + fuel + 1 = 20)
    (h : Fill s xs ds t) (here : Here plan E s xs 4 t) :
    Finished plan E s xs (ds ++ lowFirst (fuel+1) t.g[1]) := by
  induction fuel using Nat.strongRecOn generalizing t ds with
  | ind fuel ih =>
    have lt : ds.length < 20 := by omega
    have ac : SpanAt (scope s xs) (localPtr t) 1 1 ∧ WriteNormalOK E s (localPtr t) 1 :=
      frame_at c.room List.mem_cons_self (8 + 1 * ds.length) 1 1 (by omega) (Nat.mod_one _) (by decide) h.loc
    by_cases cont : t.g[1] >>> 3 ≠ 0 ∧ ds.length + 1 < 20
    · have g := moreGuard h lt (b := true) (decide_eq_true cont)
      have path := path1.body (img := image) c.placed c.safe c.det s (scope s xs) t ac.1 ac.2 g
      have step : Here plan E s xs 4 (more t) := here.step path
      have next := ih (fuel-1) (by omega) (ds := ds ++ [digit t.g[1]])
        (by rw [List.length_append, List.length_singleton]; omega) (h.advance c lt) step
      rw [moreX, Nat.sub_add_cancel (by omega : 1 ≤ fuel), List.append_assoc, List.singleton_append] at next
      rw [lowFirst]
      simp only [ite_eq_right cont.1]
      exact next
    · have g := moreGuard h lt (b := false) (decide_eq_false cont)
      have path := path2.body (img := image) c.placed c.safe c.det s (scope s xs) t ac.1 ac.2 g
      have step : Here plan E s xs 16 (back t) := here.step path
      have final : lowFirst (fuel+1) t.g[1] = [digit t.g[1]] := by
        rw [lowFirst]
        by_cases z : t.g[1] >>> 3 = 0
        · simp only [ite_eq_left z]
        · have no : ¬ ds.length + 1 < 20 := fun l => cont ⟨z, l⟩
          have e : fuel = 0 := by omega
          simp only [ite_eq_right z, e, lowFirst]
      rw [final]
      exact copyLoop c (by rw [List.length_append, List.length_singleton]; omega)
        ds.length (by simp) (h.enter c lt) step

theorem snapV (g : G) (p : W) (fl : Option (BitVec 4)) (V) :
    (StateSnap.mk g p fl V).V = V := rfl

theorem view0 (t : StateSnap) : (path0.after0 image t).V = t.V := snapV _ _ _ _

theorem entryView (t : StateSnap) : (path0.out image t).V = t.V := by
  simp only [path0.out, path0.after3, path0.after2, path0.after1, view0]

theorem execute (c : Setup plan E s xs) (start : At E (site image 0) s) :
    Finished plan E s xs (lowFirst 20 (Claim.arg 64 s 1)) := by
  let t := path0.out image (initial s)
  have regs : t.g = ((s.regs.gpr.setIfInBounds 6 s.regs.gpr[0]).setIfInBounds 5 (buf s)).setIfInBounds 0 0#64 :=
    firstRegs (initial s)
  have view : t.V = Claim.memory s := entryView (initial s)
  have h : Fill s xs [] t := by
    refine ⟨down (initial s), ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj ge
      rw [regs]
      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    · rw [regs]; simp
    · rw [regs]; simp
    · rw [regs]; simp; rfl
    · rw [view]
      exact ⟨LocalRow.empty (by decide) (by decide), ArrayHolds.start c.given (.inr rfl), OthersUnchanged.start _ _⟩
  have path := path0.body (img := image) c.placed c.safe c.det s (scope s xs) (initial s)
  obtain ⟨v, r, cur, snap, log⟩ := path s start (startSnap s)
  have here : Here plan E s xs 4 t := ⟨_, v, r, cur, snap, log⟩
  have eq : t.g[1] = Claim.arg 64 s 1 := by rw [regs, arg_64 _ _ (by decide)]; simp
  have done := fillLoop c 19 (ds := []) (by decide) h here
  rw [eq, List.nil_append] at done
  exact done

theorem result :
    Works code [] [] [output] [⟨1, 0, 64, []⟩] [] false 7 (.bits 0 0 64) []
      (fun _ _ _ => True) (fun _ _ _ => 32) none
      (fun s _ ys =>
        let r := model (Claim.arg 64 s 1) ys.1
        (r.1, (), (r.2, ()))) := by
  intro plan E s l good det start _ _ _ ys supply _ _ _ room sep low lr
  obtain ⟨xs, ⟨⟩⟩ := ys
  have c : Setup plan E s xs := ⟨l, good, det, room (by change 32 ≠ 0; decide), supply.1, sep⟩
  obtain ⟨n, u, r, log, pc, g, V, snap, pres, val, rest, out⟩ := execute c start low lr
  exact ⟨n, u, r, log, pc, g, V, snap, pres, val, (fun _ no => nomatch no),
    rest, trivial, ⟨out.length, out.words⟩, trivial⟩

end OpenDoor.digits
end
