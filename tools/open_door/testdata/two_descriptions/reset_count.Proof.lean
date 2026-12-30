module
public import OpenDoor.reset_count
public import OpenDoor.reset_count.Paths
public import OpenDoor.reset_count.Memory
public import OpenDoor.zero_count.Proof
public import CertiFFI.Card.Entry.CallSafety.FrameSlots
public import CertiFFI.Card.Entry.CallSafety.JointCallBlocks
public import CertiFFI.Card.Entry.CallSafety.JointPathAfter
public import CertiFFI.Card.Entry.CallSafety.WorksVectorCall

@[expose] public noncomputable section
namespace OpenDoor.reset_count
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open Steps.reset_count

/-- `n` and `last` are 0 afterwards, `id` stays. -/
def model (m : Mem) : Mem := { m with c := { m.c with n := 0, last := 0 } }
abbrev mine (s : State) : List Area := [⟨true, below s 16, 16⟩, ⟨true, cBlock.base s, 12⟩]
abbrev next : BitVec 64 := Layout.pc code.pc listing 2 + 4#64
variable {plan : AccessPlan} {E : Env} {s v : State} {w : StateSnap}

theorem stack_c (h : ApartAll [] (mine s)) : Versions.Apart (below s 16) 16 (cBlock.base s) 12 := by
  rcases h 0 1 (show 0 < 2 by decide) (show 1 < 2 by decide) (by decide) with ⟨no, _⟩ | sep | ⟨no, _⟩ | no
  · exact absurd (show true = false from no) (by decide)
  · exact sep
  · exact absurd no List.not_mem_nil
  · exact absurd no List.not_mem_nil

abbrev ahead (s : State) : StateSnap := path0.out image (initial s)
theorem top (s : State) : (initial s).sp = below s 16 + BitVec.ofNat 64 16 := FrameSlots.top _ _
theorem sp0 (s : State) : (initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = below s 16 + BitVec.ofNat 64 0 :=
  FrameSlots.move (top s) (by decide)
theorem ahead_sp (s : State) : (ahead s).sp = below s 16 + BitVec.ofNat 64 0 := sp0 s
theorem ahead_memory (s : State) : ∃ f, (ahead s).V = patch (Claim.memory s) ((initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 f := by
  dsimp only [ahead, path0.out, path0.after1, path0.after0, ByteAccess.savePair]; exact ⟨_, rfl⟩
theorem ahead_regs (s : State) (j : Nat) (hj : j < 31) (ne : j ≠ 29) : (ahead s).g[j] = s.regs.gpr[j] := by
  dsimp only [ahead, path0.out, path0.after1, path0.after0, ByteAccess.savePair]
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne] <;> rfl
theorem ahead_effect (s : State) : Versions.Effect (Claim.memory s) (ahead s).V (below s 16) 16 := by
  obtain ⟨f, h⟩ := ahead_memory s
  rw [h]
  exact FrameSlots.effect (j := 0) (fun _ _ => rfl) (by decide) (by decide) (sp0 s) f
theorem saved (s : State) : Saved.Spill (ahead s).V (below s 16 + BitVec.ofNat 64 0) 8 s.regs.gpr[29] ∧
    Saved.Spill (ahead s).V (below s 16 + BitVec.ofNat 64 8) 8 s.regs.gpr[30] :=
  FrameSlots.storePair (V := (initial s).V) (IsaWitness.Release.Export.Entry.CallSafety.Versions.storeReg _ 29 (by decide)) (IsaWitness.Release.Export.Entry.CallSafety.Versions.storeReg _ 30 (by decide)) (sp0 s)

abbrev Entered (E : Env) (s v : State) : Prop :=
  PathCall.Entry E (Layout.pc OpenDoor.zero_count.code.pc OpenDoor.zero_count.code.text 0) (Layout.pc code.pc listing 2) s (ahead s) v
theorem c_same (enter : Entered E s v) : cBlock.base v = cBlock.base s := by
  refine (enter.argAt (r := 0) (by decide) 64).trans ?_
  show Claim.reg 64 (ahead s).g 0 = Claim.reg 64 s.regs.gpr 0
  simp [Claim.reg, ahead_regs s 0 (by decide) (by decide)]

/-- The struct for `zero_count`: the two saved registers lie apart from it, so it still holds what it held at the start. -/
theorem give_c {y : Contents cBlock.parts} {fs : List Claim.Code} {n : BitVec 64} (enter : Entered E s v) (given : BlockGiven cBlock E s y)
    (apart : ApartAll [] (mine s)) : BlockGiven OpenDoor.zero_count.cBlock (Claim.only E fs n) v y := by
  have now : BlockHolds s cBlock (ahead s).V y := (BlockHolds.start given (.inr rfl)).away (ahead_effect s) (stack_c apart) (by decide)
  refine PathCall.passNow (off := 0) (r := 0) enter given (.inr rfl) now rfl (fun _ => by decide) rfl (by decide) ?_ (by decide) (by decide)
    (by decide) (by decide) ?_ (given.read (.inr rfl)).2.2
  · rw [BitVec.add_zero]
    exact ((enter.argAt (r := 0) (by decide) 64).symm.trans (c_same enter))
  · rw [BitVec.add_zero]
    exact now.parts
theorem give_apart (s : State) (xs : Ins blocks) : ApartAll [] (PathCall.calleeAreas OpenDoor.zero_count.blocks [] 0 s xs ()) := by
  intro i j hi hj lt
  have two : j < 2 := hj
  obtain rfl : i = 0 := by omega
  exact Or.inr (Or.inl fun _ _ => Nat.zero_le _)
theorem give_inside (enter : Entered E s v) (xs : Ins blocks) (q : BitVec 64)
    (h : InAreas (PathCall.calleeAreas OpenDoor.zero_count.blocks [] 0 v xs ()) q) : InAreas (mine s) q := by
  obtain ⟨a, mem, b⟩ := h
  rcases List.mem_cons.mp mem with rfl | mem
  · obtain ⟨j, hj, _⟩ := b
    exact absurd hj (Nat.not_lt_zero _)
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨⟨true, cBlock.base s, 12⟩, List.Mem.tail _ (List.Mem.head _), c_same enter ▸ b⟩
  · exact absurd mem List.not_mem_nil

/-- What `zero_count.result` says about this call. -/
abbrev After (s v : State) (w : StateSnap) (xs : Ins blocks) : Prop :=
  PathCall.Left OpenDoor.zero_count.blocks [] .void [] false 18 0 next v (ahead s) w xs () (OpenDoor.zero_count.value OpenDoor.zero_count.model v xs ())
theorem stack_kept {xs : Ins blocks} (enter : Entered E s v) (left : After s v w xs) (apart : ApartAll [] (mine s)) :
    Versions.SameOn (ahead s).V w.V (below s 16) 16 := by
  refine left.away fun a mem written => ?_
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · refine ⟨by show 12 ≤ 2^64; decide, ?_⟩
    show Versions.Apart (cBlock.base v) 12 (below s 16) 16
    rw [c_same enter]
    exact PathCall.apartTurn (stack_c apart)
  · exact absurd mem List.not_mem_nil
theorem others_kept {xs : Ins blocks} (enter : Entered E s v) (left : After s v w xs) : OthersUnchanged s (mine s) w.V := by
  intro q far
  refine (left.others q fun a mem written => ?_).trans (ahead_effect s q (Nat.le_of_not_lt fun near => ?_))
  · intro b
    exact far ⟨true, cBlock.base s, 12⟩ (List.Mem.tail _ (List.Mem.head _)) rfl <| by
      rcases List.mem_cons.mp mem with rfl | mem
      · obtain ⟨j, hj, _⟩ := b
        exact absurd hj (Nat.not_lt_zero _)
      rcases List.mem_cons.mp mem with rfl | mem
      · exact c_same enter ▸ b
      · exact absurd mem List.not_mem_nil
  · refine far ⟨true, below s 16, 16⟩ (List.Mem.head _) rfl ⟨(q - below s 16).toNat, near, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact (BitVec.sub_add_cancel q _).symm.trans (BitVec.add_comm _ _)
/-- The new contents come from the theorem of `zero_count`: its model, not its instructions. -/
theorem zeroed {xs : Ins blocks} (enter : Entered E s v) (left : After s v w xs) (given : BlockGiven cBlock E s xs.1)
    (apart : ApartAll [] (mine s)) : BlockHolds s cBlock w.V (cCells (model (view s xs ())).c) := by
  obtain ⟨V, eq, after, _⟩ := left.written
  obtain ⟨fields, padding⟩ := PathCall.wrote enter (c := cBlock) (y := cCells (model (view s xs ())).c) after.1 eq (c_same enter) given.low (by decide) rfl
  exact ⟨fields, fun tight j hj pad => (padding j hj pad).trans
    (((PaddingKept.start s cBlock).away (ahead_effect s) (stack_c apart)) tight j hj pad)⟩
theorem load {xs : Ins blocks} (room : StackGiven 16 E s) (enter : Entered E s v) (left : After s v w xs) (apart : ApartAll [] (mine s)) :
    ReadOK s w.V w.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 s.regs.gpr[29] s.regs.gpr[30]) := by
  have same := stack_kept enter left apart
  have carry {k : Nat} {d : BitVec 64} (fit : k + 8 ≤ 16) (h : Saved.Spill (ahead s).V (below s 16 + BitVec.ofNat 64 k) 8 d) :
      Saved.Spill w.V (below s 16 + BitVec.ofNat 64 k) 8 d := h.carry fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same (k + i) (by omega)
  exact FrameSlots.readPair (k := 0) room.bytes (by decide) (left.sp.trans (ahead_sp s)) (carry (by decide) (saved s).1) (carry (by decide) (saved s).2)

/-- For EVERY call that meets the conditions: `n` and `last` are 0 afterwards, and `id` is as before. 16 bytes of stack. -/
theorem result : Works code [OpenDoor.zero_count.code] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 16) none (value model) := by
  intro plan E s loaded good det start _ xs given ys _ _ n all lent apart low lr
  have l : Loaded image plan E := loaded.1
  have room : StackGiven 16 E s := lent (show 16 ≠ 0 by decide)
  have apart : ApartAll [] (mine s) := apart
  have wide {p : BitVec 64} {n al : Nat} (h : SpanAt (IsaWitness.Release.Export.KitMem.InFootX (below s 16) 16) p n al) : SpanAt (InAreas (mine s)) p n al :=
    ⟨h.low, h.aligned, fun i hi => ⟨_, List.Mem.head _, h.covers i hi⟩⟩
  have slot := FrameSlots.grantAt room.bytes 0 16 16 (by decide) (by decide) (by decide) (sp0 s)
  obtain ⟨u, first, atCall, here, log1⟩ := path0.body l good det s _ (initial s) (wide slot.1) (FrameSlots.aligned room.bytes 1 (by decide) (top s)) slot.2 s start (startSnap s)
  obtain ⟨v, d, w, k, enter, mid, log2, back, snap, left⟩ :=
    PathCall.callWorksSome (i := 2) (base := code.pc) (t := listing) (scope := InAreas (mine s)) l good det (f := OpenDoor.zero_count.code) (reaches := []) loaded.2
      (by decide) (by decide +kernel) (by decide +kernel) atCall first here OpenDoor.zero_count.result (by decide) xs ()
      (fun v enter => ⟨fun _ h => (nomatch h), ⟨give_c enter given.1 apart, trivial⟩, trivial, trivial, fun no => absurd rfl no, give_apart v _⟩)
      (fun v enter => give_inside enter _)
  have low16 := FrameSlots.grantAt room.bytes 0 16 8 (by decide) (by decide) (by decide) (left.sp.trans (ahead_sp s))
  have here3 : Layout.pc code.pc listing 2 + 4#64 = site image 3 := by decide +kernel
  rw [here3] at back
  obtain ⟨e, last, atRet, there, log3⟩ := path1.body l good det s _ w s.regs.gpr[29] s.regs.gpr[30] (wide low16.1)
      (FrameSlots.aligned room.bytes 0 (by decide) (left.sp.trans (ahead_sp s))) (load room enter left apart) d back snap
  have regs (j : Nat) (hj : j < 31) (from18 : 18 ≤ j) : (path1.out image w s.regs.gpr[29] s.regs.gpr[30]).g[j] = s.regs.gpr[j] := by
    dsimp only [path1.out, path1.after3]
    by_cases a : j = 30
    · subst a; simp only [Vector.getElem_setIfInBounds_self]
    by_cases b : j = 29
    · subst b; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact (left.saved j hj from18 a (fun h => nomatch h)).trans (ahead_regs s j hj b)
  have spEnd : (path1.out image w s.regs.gpr[29] s.regs.gpr[30]).sp = s.regs.SP_EL0 :=
    (FrameSlots.move (left.sp.trans (ahead_sp s)) (by decide) : w.sp + BitVec.ofInt 64 16 = below s 16 + BitVec.ofNat 64 16).trans (top s).symm
  obtain ⟨t, whole, log, stop, h⟩ := Finish.atRet (i := 4) (Q := atSnap s (path1.out image w s.regs.gpr[29] s.regs.gpr[30])) l good det (by decide +kernel)
    ((first.append mid).append last) atRet there ((log1.append log2).append log3) low lr (regs 30 (by decide) (by decide)) (fun _ h => h) rfl
  refine ⟨_, t, whole, log, stop, _, w.V, ⟨h.1, h.2.1, h.2.2.1.trans spEnd, trivial, h.2.2.2.2⟩, regs, trivial, (fun _ h => nomatch h),
    others_kept enter left, ⟨(zeroed enter left given.1 apart).written (valid_free _ (by decide) _), trivial⟩, trivial⟩
end OpenDoor.reset_count
end
