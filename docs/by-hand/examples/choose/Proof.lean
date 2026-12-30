/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.choose
import OpenDoor.choose.Paths
import OpenDoor.choose.NoteProof
import OpenDoor.choose.VarAt
import CertiFFI.Card.Entry.CallSafety.JointStack
import CertiFFI.Card.Entry.CallSafety.CompareValue
/-! `choose(x)` calls `note(x)` and answers 10 or 20. The claim about `note` allows two ends for each call, so this proof goes on from both. After it `last` holds x. -/
noncomputable section
namespace OpenDoor.choose
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
open Steps.choose
open OpenDoor.note (last)

abbrev header : Header := { code := fun _ => code, reaches := fun _ => [note.code], vars := [last], free18 := false, kept := 2, answer := .bits 0 0 64 }
abbrev answers (c : header.Seen) (r : BitVec 64) : End header := .returns ⟨r, (), ⟨(), (), ((#v[c.x 0], ()), ()), (), (), ()⟩, []⟩
def value (c : header.Seen) (_ : header.Held) (e : End header) : Prop := e = answers c 20#64 ∨ e = answers c 10#64
/-- The claim about `note`, as `choose` uses it. -/
abbrev NoteWorks : Prop := WorksJoint note.header () 0 (fun _ _ => True) (fun _ _ => 16) none note.value

theorem alone : PathCall.Alone note.header := ⟨rfl, rfl, rfl, rfl⟩
/-- An address of the caller's frame as an address of its 32 bytes. -/
theorem frameIn {s : State} {q : BitVec 64} {i : Nat} (room : 32 ≤ s.regs.SP_EL0.toNat) (hi : i < 16) (e : q = s.regs.SP_EL0 - BitVec.ofNat 64 16 + BitVec.ofNat 64 i) :
    q = below s 32 + BitVec.ofNat 64 (16 + i) := by
  subst e
  apply BitVec.eq_of_toNat_eq
  have := s.regs.SP_EL0.isLt
  simp only [below, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- `mov xD, #imm`: the registers before don't matter. -/
theorem constant (g : Vector (BitVec 64) 31) (imm : BitVec 16) (rd : BitVec 5) {v : BitVec 64} (val : KitL1.moveWideG .MoveWideOp_Z ⟨1, 0, imm, rd⟩ (Vector.replicate 31 0) = v) :
    KitL1.moveWideG .MoveWideOp_Z ⟨1, 0, imm, rd⟩ g = v := val

/-- From the claim about `note` to the claim about `choose`. -/
theorem worksFrom (cert : NoteWorks) : WorksJoint header () 0 (fun _ _ => True) (fun _ _ => 32) none value := by
  refine ⟨nofun, ?_⟩
  intro plan E s loaded good det start own hid m hs prem n ours all
  show E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → _
  intro low link
  obtain ⟨placed, known⟩ := loaded
  have l : Loaded image plan E := placed
  obtain ⟨_, _, _, given, _, lent, apart, _, _, _, _⟩ := prem
  obtain ⟨_, _, _, _, _, _, _, _, vars, _⟩ := given
  obtain ⟨var, _⟩ := vars
  have stack : StackGiven (16 + 16) E s := lent (show (32 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have room : 32 ≤ s.regs.SP_EL0.toNat := stack.room
  have stackArea : (⟨true, below s 32, 32⟩ : Memory.Area) ∈ all := List.mem_cons_self ..
  have lastArea : (⟨true, last.start 0, 8⟩ : Memory.Area) ∈ all := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  let b := s.regs.SP_EL0 - BitVec.ofNat 64 16
  have inFrame : ∀ q, InFootX b 16 q → Claim.bytes (below s 32) 32 q := by
    rintro q ⟨j, hj, e⟩
    exact ⟨16 + j, by omega, frameIn room hj e⟩
  have wide : ∀ {p : BitVec 64} {k a : Nat}, CertiFFI.Card.Interrupt.SpanAt (InFootX b 16) p k a → CertiFFI.Card.Interrupt.SpanAt (InAreas all) p k a := fun h =>
    ⟨h.low, h.aligned, fun i hi => ⟨_, stackArea, inFrame _ (h.covers i hi)⟩⟩
  have sep : ∀ q, Claim.bytes (below s 32) 32 q → ¬ Claim.bytes (last.start 0) 8 q := fun q x y =>
    CertiFFI.Card.Entry.CallSafety.PathCall.apart_bytes apart (i := 0) (j := 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ (Nat.zero_lt_succ _)) (by decide) (.inl rfl) x y
  -- stp x29, x30, [sp, #-16]!; mov x29, sp
  have sp0 : (initial s).sp = b + BitVec.ofNat 64 16 := FrameSlots.top _ _
  have loc0 : (initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = b + BitVec.ofNat 64 0 := FrameSlots.move sp0 (by decide +kernel)
  have acc0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc0
  obtain ⟨u, path, here, snap, log⟩ := path0.body l good det s _ (initial s) (wide acc0.1) (FrameSlots.aligned grant 1 (by decide) sp0) acc0.2 s start (startSnap s)
  let a : StateSnap := path0.out image (initial s)
  have regsA : ∀ j (hj : j < 31), j ≠ 29 → a.g[j] = s.regs.gpr[j] := fun j hj ne => by
    change (s.regs.gpr.setIfInBounds 29 _)[j] = _
    exact Vector.getElem_setIfInBounds_ne _ (by omega)
  have spA : a.sp = b := Eq.trans (show _ = _ from loc0) (BitVec.add_zero _)
  have pair := FrameSlots.storePair (V := (initial s).V) (Versions.storeReg (initial s).g 29 (by decide)) (Versions.storeReg (initial s).g 30 (by decide)) loc0
  have slot29 : Saved.Spill a.V (b + BitVec.ofNat 64 0) 8 s.regs.gpr[29] := pair.1
  have slot30 : Saved.Spill a.V (b + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := pair.2
  have mem : Versions.Effect (memory s) a.V b 16 := by
    have e := FrameSlots.effect (V := (initial s).V) (U := (initial s).V) (j := 0) (size := 16) (n := 16) (fun _ _ => rfl) (by decide) (by decide) loc0
      (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8)
    exact e
  have keptA : ∀ q, ¬ Claim.bytes (below s 32) 32 q → a.V q = memory s q := fun q far => mem q (Nat.le_of_not_lt fun lt => far (inFrame q ⟨(q - b).toNat, lt, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]; exact (BitVec.sub_add_cancel _ _).symm⟩))
  have lastKept : ∀ j < 8, a.V (last.start 0 + BitVec.ofNat 64 j) = memory s (last.start 0 + BitVec.ofNat 64 j) := fun j hj => keptA _ fun h => sep _ h ⟨j, hj, rfl⟩
  -- bl note
  have calleeStack : ∀ {v : State}, v.regs.SP_EL0 = a.sp → below v 16 = below s 32 := fun e => by
    unfold below; rw [e, spA]; exact BitVec.sub_sub .. |>.trans rfl
  obtain ⟨v, d, k, enter, learned, ran, log1, atD⟩ := PathCall.callJointSome (H := note.header) (at_ := 0) (scope := InAreas all) l good det known (by decide) (by decide +kernel)
    (fun c hc => by rw [List.mem_singleton.mp hc]; decide +kernel) here path snap alone cert own () m
    (fun v enter => ⟨nofun, trivial, nofun,
      ⟨nofun, nofun, trivial, trivial, nofun, trivial, trivial, trivial,
        ⟨PathCall.varAt enter var (fun j hj => by rw [lastKept j hj]; exact var.read.1.present j hj) (by decide) (var.read.2.carry (size := 8) (fun j hj => lastKept j hj) _ _ (by decide)), trivial⟩, trivial, trivial, trivial⟩,
      trivial, fun _ => Joint.lend enter stack (F := 16) (show 16 + 16 ≤ 16 + 16 by decide) (by decide) (show 16 % 16 = 0 by decide) (by decide) spA,
      (by
        intro i j hi hj lt
        have hj' : j < 2 := hj
        obtain rfl : j = 1 := by omega
        obtain rfl : i = 0 := by omega
        refine .inr (.inl (PathCall.apart_iff.mpr fun i hi h => ?_))
        obtain ⟨x, hx, e⟩ := h
        refine sep _ ⟨x, by have : x < 16 := hx; omega, e.trans ?_⟩ ⟨i, hi, rfl⟩
        exact congrArg (· + BitVec.ofNat 64 x) (calleeStack enter.regs.sp)),
      nofun, nofun, nofun, nofun⟩)
    (fun v enter q h => by
      obtain ⟨x, mem, i, hi, e⟩ := h
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, stackArea, i, by have : i < 16 := hi; show i < 32; omega, e.trans (congrArg (· + BitVec.ofNat 64 i) (calleeStack enter.regs.sp))⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨_, lastArea, i, hi, e⟩
        · cases mem)
  obtain ⟨w, r, nodes, snapW, ends, left⟩ := PathCall.Learned.left alone (by decide) enter learned
  -- what `note` left: the frame of `choose`, `last`, and an answer that is one of two
  have away : ∀ q, ¬ Claim.bytes (below s 32) 16 q → ¬ Claim.bytes (last.start 0) 8 q → w.V q = a.V q := by
    intro q h1 h2
    refine left.others q fun x mem _ => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact fun h => h1 (by rw [← calleeStack enter.regs.sp]; exact h)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact h2
      · cases mem
  have upper : ∀ i < 16, ¬ Claim.bytes (below s 32) 16 (b + BitVec.ofNat 64 i) := by
    rintro i hi ⟨j, hj, e⟩
    rw [frameIn room hi rfl] at e
    have e := congrArg BitVec.toNat (BitVec.add_right_inj _ |>.mp e)
    simp only [BitVec.toNat_ofNat] at e
    omega
  have frameKept : ∀ i < 16, w.V (b + BitVec.ofNat 64 i) = a.V (b + BitVec.ofNat 64 i) := fun i hi =>
    away _ (upper i hi) (sep _ ⟨16 + i, by omega, frameIn room hi rfl⟩)
  have low29 : Saved.Spill w.V (b + BitVec.ofNat 64 0) 8 s.regs.gpr[29] := slot29.carry fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact frameKept _ (by omega)
  have low30 : Saved.Spill w.V (b + BitVec.ofNat 64 (0 + 8)) 8 s.regs.gpr[30] := slot30.carry fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact frameKept _ (by omega)
  -- cmp x0, #0; mov x1, #20; mov x0, #10; ldp x29, x30, [sp], #16; csel x0, x1, x0, eq
  have spW : (path1.after5 image w).sp = b + BitVec.ofNat 64 0 := (show _ = _ from left.sp.trans spA).trans (BitVec.add_zero _).symm
  have acc6 := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) spW
  obtain ⟨z, path2, atZ, snapZ, log2⟩ := path1.body l good det s _ w s.regs.gpr[29] s.regs.gpr[30] (wide acc6.1) (FrameSlots.aligned grant 0 (by decide) spW) (FrameSlots.readPair grant (by decide) spW low29 low30) d atD snapW
  let o : StateSnap := path1.out image w s.regs.gpr[29] s.regs.gpr[30]
  have spO : o.sp = s.regs.SP_EL0 := (FrameSlots.move spW (by decide +kernel)).trans (FrameSlots.top _ _).symm
  have keeps : ∀ j (hj : j < 31), 2 ≤ j → o.g[j] = s.regs.gpr[j] := by
    intro j hj ge
    change ((((((w.g.setIfInBounds 31 _).setIfInBounds 1 _).setIfInBounds 0 _).setIfInBounds 29 _).setIfInBounds 30 _).setIfInBounds 0 _)[j] = _
    rw [Vector.getElem_setIfInBounds_ne _ (by omega)]
    by_cases e30 : j = 30
    · subst e30; simp
    rw [Vector.getElem_setIfInBounds_ne _ (by omega)]
    by_cases e29 : j = 29
    · subst e29; simp
    rw [Vector.getElem_setIfInBounds_ne _ (by omega), Vector.getElem_setIfInBounds_ne _ (by omega), Vector.getElem_setIfInBounds_ne _ (by omega), Vector.getElem_setIfInBounds_ne _ (by omega)]
    exact (left.saved j hj ge e30 nofun).trans (regsA j hj e29)
  have picked : o.g[0] = if w.g[0] = 0#64 then 20#64 else 10#64 := by
    have flags : condHolds 0#4 (KitL1.addSubImmU true (⟨1, 31, 0, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site image 3) w.g w.sp 0#4)).2 = decide (w.g[0] = 0#64) := CompareValue.sub_eq (.inr rfl) w.g[0] 0#64
    change (Vector.setIfInBounds _ 0 (KitL1.selectU false false (Conditional.Csel.operands ⟨1, 0, 0, 1, 0⟩) (snapRegs (site image 7) _ _ _)))[0] = _
    rw [Vector.getElem_setIfInBounds_self, FlagValue.select_eq]
    refine (CompareValue.cselX (p := w.g[0] = 0#64) flags _ _).trans (ite_congr rfl (fun _ => ?_) (fun _ => ?_))
    · change (((((w.g.setIfInBounds 31 _).setIfInBounds 1 (KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 20, 1⟩ : MoveWide.Fields) _)).setIfInBounds 0 _).setIfInBounds 29 _).setIfInBounds 30 _)[1] = _
      rw [Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_self]
      exact constant _ 20 1 (by decide +kernel)
    · change (((((w.g.setIfInBounds 31 _).setIfInBounds 1 _).setIfInBounds 0 (KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 10, 0⟩ : MoveWide.Fields) _)).setIfInBounds 29 _).setIfInBounds 30 _)[0] = _
      rw [Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_self]
      exact constant _ 10 0 (by decide +kernel)
  obtain ⟨t, ranAll, logAll, stop, holds⟩ := Finish.atRet (i := 8) (out := o) l good det (by decide +kernel) ((path.append ran).append path2) atZ snapZ ((log.append log1).append log2) low link
    (keeps 30 (by decide) (by decide)) (Q := fun t => atSnap s o t) (fun _ h => h) rfl
  refine ⟨_, t, ranAll, logAll, stop, nofun, ?_⟩
  have others : ∀ q, (∀ x ∈ all, x.written = true → ¬ Claim.bytes x.start x.size q) → o.V q = memory s q := fun q far =>
    (away q (fun ⟨i, hi, e⟩ => far _ stackArea rfl ⟨i, by show i < 32; omega, e⟩) (far _ lastArea rfl)).trans (keptA q (far _ stackArea rfl))
  have argV : (note.header.seen v []).x 0 = (header.seen s []).x 0 := (enter.regs.regs 0 (by decide) (by decide)).trans (regsA 0 (by decide) (by decide))
  -- `last` holds x, also in the snapshot of `choose`
  have lastNow : r.left.vars.1.1 = #v[(note.header.seen v []).x 0] → Holds w.V (last.start 0) last.parts (#v[(header.seen s []).x 0], ()) := by
    intro is
    obtain ⟨V, plain, held⟩ := left.written
    have now : Holds V (last.start 0) last.parts r.left.vars.1 := held.2.2.1.1.1
    have e : r.left.vars.1 = (#v[(header.seen s []).x 0], ()) := Prod.ext (is.trans (by rw [argV])) rfl
    rw [e] at now
    refine Holds.carry (size := 8) (fun j hj => plain _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_)) _ _ (by decide) now
    have : (last.start 0).toNat = 0x10091988 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, this]
    omega
  have fin : ∀ x : BitVec 64, o.g[0] = x → r.left.vars.1.1 = #v[(note.header.seen v []).x 0] → header.Holds 0 s own m 32 all [] [] t (answers (header.seen s []) x) := by
    intro x e is
    refine ⟨o.g, o.V, rfl, ⟨holds.1, holds.2.1, holds.2.2.1.trans spO, trivial, holds.2.2.2.2⟩, keeps, by simp [AllPoint], ?_, nofun, trivial, trivial, others, trivial, trivial, ⟨⟨lastNow is, ?_⟩, trivial⟩, trivial, trivial, trivial⟩
    · change reg 64 o.g 0 = x
      rw [← e]; simp [reg]
    · intro j hj no
      exact absurd ⟨_, List.mem_cons_self .., Nat.zero_le _, hj⟩ no
  -- THE TWO ENDS that the claim about `note` allows: the proof goes on from each
  have result : w.g[0] = r.result := by
    have h : reg 64 w.g 0 = r.result := left.result
    simpa [reg] using h
  rcases ends with is | is
  · have is := (End.returns.inj is).1
    subst is
    exact ⟨_, .inl rfl, nofun, fin _ (by rw [picked, result]; rfl) rfl⟩
  · have is := (End.returns.inj is).1
    subst is
    exact ⟨_, .inr rfl, nofun, fin _ (by rw [picked, result]; rfl) rfl⟩

/-- With the proof about `note` put in. -/
theorem works : WorksJoint header () 0 (fun _ _ => True) (fun _ _ => 32) none value := worksFrom note.works

end OpenDoor.choose
