module
public import OpenDoor.copy4_ok
public import OpenDoor.copy4_ok.Paths
public import OpenDoor.copy4.Proof
public import CertiFFI.Card.Entry.CallSafety.FrameSlots
public import CertiFFI.Card.Entry.CallSafety.JointCallBlocks
public import CertiFFI.Card.Entry.CallSafety.SimdLift
public import CertiFFI.Card.Entry.CallSafety.SimdReturn
public import CertiFFI.Card.Entry.CallSafety.WorksVectorCall
public import CertiFFI.Card.Entry.CallSafety.WorksWrite

/-! A function that calls a function with vector registers: stp x29, x30, [sp, #-16]!; mov x29, sp; bl copy4; mov w0, #0; ldp x29, x30, [sp], #16; ret.
It has no vector instruction of its own. But `copy4` changes q0 and q1, so this function can't have `Works` either. It needs `WorksVector`. -/
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
@[expose] public noncomputable section
namespace OpenDoor.copy4_ok
open Claim.Memory Claim.Memory.WriteGen Steps.copy4_ok

/-! ## 1. The statement. The two structs lie in the same registers as in `copy4`, so its two descriptions fit here, too.
`result` must name the code of `copy4` as `OpenDoor.copy4.code`. With a name of your own for it, `check` refuses the statement. -/

abbrev four := OpenDoor.copy4.four
abbrev To : Block := OpenDoor.copy4.To
abbrev From : Block := OpenDoor.copy4.From
/-- It returns 0, and `to` holds what `from` held at the start. -/
def value : State → Ins [To, From] → Rows [] → (Answer.bits 0 0 32).Value × Outs [To, From] × Results [] :=
  fun _ xs _ => ((0#32 : BitVec 32), (xs.2.1, (), ()), ())
/-- The memory of this function: 16 bytes of stack, and the two structs. -/
abbrev mine (s : State) : List Area := [⟨true, below s 16, 16⟩, ⟨true, To.base s, 32⟩, ⟨false, From.base s, 32⟩]
/-- The address behind the BL. -/
abbrev next : BitVec 64 := Layout.pc code.pc listing 2 + 4#64

variable {plan : AccessPlan} {E : Env} {s v : State} {w : StateSnap}

/-- What must lie apart. Nothing is asked about `to` and `from`: these two may overlap in any way. -/
theorem stack_to (h : ApartAll [(1, 2, .any)] (mine s)) : Versions.Apart (below s 16) 16 (To.base s) 32 := by
  rcases h 0 1 (show 0 < 3 by decide) (show 1 < 3 by decide) (by decide) with ⟨no, _⟩ | sep | ⟨no, _⟩ | no
  · exact absurd (show true = false from no) (by decide)
  · exact sep
  · exact absurd (List.mem_singleton.mp no) (by decide)
  · exact absurd (List.mem_singleton.mp no) (by decide)
theorem stack_from (h : ApartAll [(1, 2, .any)] (mine s)) : Versions.Apart (below s 16) 16 (From.base s) 32 := by
  rcases h 0 2 (show 0 < 3 by decide) (show 2 < 3 by decide) (by decide) with ⟨no, _⟩ | sep | ⟨no, _⟩ | no
  · exact absurd (show true = false from no) (by decide)
  · exact sep
  · exact absurd (List.mem_singleton.mp no) (by decide)
  · exact absurd (List.mem_singleton.mp no) (by decide)

/-! ## 2. Before the call. `ahead s` is the state at the BL: x29 and x30 are saved, x29 is new, everything else is as at the start. -/

abbrev ahead (s : State) : StateSnap := path0.out image (initial s)
theorem top (s : State) : (initial s).sp = below s 16 + BitVec.ofNat 64 16 := FrameSlots.top _ _
theorem sp0 (s : State) : (initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = below s 16 + BitVec.ofNat 64 0 :=
  FrameSlots.move (top s) (by decide)
theorem ahead_sp (s : State) : (ahead s).sp = below s 16 + BitVec.ofNat 64 0 := sp0 s
theorem ahead_memory (s : State) : ∃ f, (ahead s).V = patch (Claim.memory s) ((initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 f := by
  dsimp only [ahead, path0.out, path0.after1, path0.after0, ByteAccess.savePair]; exact ⟨_, rfl⟩
/-- Every register but x29. -/
theorem ahead_regs (s : State) (j : Nat) (hj : j < 31) (ne : j ≠ 29) : (ahead s).g[j] = s.regs.gpr[j] := by
  dsimp only [ahead, path0.out, path0.after1, path0.after0, ByteAccess.savePair]
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne] <;> rfl
/-- Only the 16 bytes of stack have changed. -/
theorem ahead_effect (s : State) : Versions.Effect (Claim.memory s) (ahead s).V (below s 16) 16 := by
  obtain ⟨f, h⟩ := ahead_memory s
  rw [h]
  exact FrameSlots.effect (j := 0) (fun _ _ => rfl) (by decide) (by decide) (sp0 s) f
/-- SAVE: the two slots hold x29 and x30 of the caller. -/
theorem saved (s : State) : Saved.Spill (ahead s).V (below s 16 + BitVec.ofNat 64 0) 8 s.regs.gpr[29] ∧
    Saved.Spill (ahead s).V (below s 16 + BitVec.ofNat 64 8) 8 s.regs.gpr[30] :=
  FrameSlots.storePair (V := (initial s).V) (Versions.storeReg _ 29 (by decide)) (Versions.storeReg _ 30 (by decide)) (sp0 s)

/-! ## 3. What this function owes `copy4`. `v` is the state at the first instruction of `copy4`. -/

/-- The entry of `copy4` from here. -/
abbrev Entered (E : Env) (s v : State) : Prop := PathCall.Entry E (Layout.pc OpenDoor.copy4.code.pc OpenDoor.copy4.code.text 0) (Layout.pc code.pc listing 2) s (ahead s) v

theorem to_same (enter : Entered E s v) : To.base v = To.base s := by
  refine (enter.argAt (r := 0) (by decide) 64).trans ?_
  show Claim.reg 64 (ahead s).g 0 = Claim.reg 64 s.regs.gpr 0
  simp [Claim.reg, ahead_regs s 0 (by decide) (by decide)]
theorem from_same (enter : Entered E s v) : From.base v = From.base s := by
  refine (enter.argAt (r := 1) (by decide) 64).trans ?_
  show Claim.reg 64 (ahead s).g 1 = Claim.reg 64 s.regs.gpr 1
  simp [Claim.reg, ahead_regs s 1 (by decide) (by decide)]

/-- `to` for `copy4`: it may write where this function may. `copy4` has `to` as `.fill`, so it asks nothing about the old contents. For such a struct
the lemma is `passFill`. For one that the called function reads or updates it is `passNow`, see `give_from`. -/
theorem give_to {x : Contents four} {fs : List Claim.Code} {n : BitVec 64} (enter : Entered E s v) (to : BlockGiven To E s x) :
    BlockGiven To (Claim.only E fs n) v x :=
  PathCall.passFill (off := 0) (r := 0) enter to (by decide) rfl rfl (by decide)
    (by rw [BitVec.add_zero]; exact (enter.argAt (r := 0) (by decide) 64).symm.trans (to_same enter)) (by decide) (by decide) (by decide)

/-- `from` for `copy4`: the two saved registers lie apart from it, so it still holds what it held at the start. -/
theorem give_from {y : Contents four} {fs : List Claim.Code} {n : BitVec 64} (enter : Entered E s v) (from' : BlockGiven From E s y)
    (apart : ApartAll [(1, 2, .any)] (mine s)) : BlockGiven From (Claim.only E fs n) v y := by
  have now : BlockHolds s From (ahead s).V y := (BlockHolds.start from' (.inl rfl)).away (ahead_effect s) (stack_from apart) (by decide)
  refine PathCall.passNow (off := 0) (r := 1) enter from' (.inl rfl) now rfl (fun no => absurd rfl no) rfl (by decide) ?_ (by decide) (by decide)
    (by decide) (by decide) ?_ (from'.read (.inl rfl)).2.2
  · rw [BitVec.add_zero]
    exact ((enter.argAt (r := 1) (by decide) 64).symm.trans (from_same enter))
  · rw [BitVec.add_zero]
    exact now.parts

/-- `copy4` uses no stack, and `to` and `from` may overlap in its claim, too. -/
theorem give_apart (s : State) (xs : Ins [To, From]) : ApartAll [(1, 2, .any)] (PathCall.calleeAreas [To, From] [] 0 s xs ()) :=  by
  intro i j hi hj lt
  have three : j < 3 := hj
  rcases (by omega : i = 0 ∨ (i = 1 ∧ j = 2)) with rfl | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl fun _ _ => Nat.zero_le _)
  · exact Or.inr (Or.inr (Or.inr (List.mem_singleton.mpr rfl)))

/-- All that `copy4` touches is memory of this function. -/
theorem give_inside (enter : Entered E s v) (xs : Ins [To, From]) (q : BitVec 64)
    (h : InAreas (PathCall.calleeAreas [To, From] [] 0 v xs ()) q) : InAreas (mine s) q := by
  obtain ⟨a, mem, b⟩ := h
  rcases List.mem_cons.mp mem with rfl | mem
  · obtain ⟨j, hj, _⟩ := b
    exact absurd hj (Nat.not_lt_zero _)
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨⟨true, To.base s, 32⟩, List.Mem.tail _ (List.Mem.head _), to_same enter ▸ b⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨⟨false, From.base s, 32⟩, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), from_same enter ▸ b⟩
  · exact absurd mem List.not_mem_nil

/-! ## 4. After the call. `Left` is what `copy4` has left, `w` the registers and the memory of this function behind the BL. -/

abbrev AfterCopy (s v : State) (w : StateSnap) (xs : Ins [To, From]) : Prop :=
  PathCall.Left [To, From] [] .void [] false 0 0 next v (ahead s) w xs () (OpenDoor.copy4.value v xs ())

/-- KEEP: `copy4` writes only `to`, so the 16 bytes of stack are as before the call. -/
theorem stack_kept {xs : Ins [To, From]} (enter : Entered E s v) (left : AfterCopy s v w xs) (apart : ApartAll [(1, 2, .any)] (mine s)) :
    Versions.SameOn (ahead s).V w.V (below s 16) 16 := by
  refine left.away fun a mem written => ?_
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · refine ⟨by show 32 ≤ 2^64; decide, ?_⟩
    show Versions.Apart (To.base v) 32 (below s 16) 16
    rw [to_same enter]
    exact PathCall.apartTurn (stack_to apart)
  rcases List.mem_cons.mp mem with rfl | mem
  · exact absurd (show false = true from written) (by decide)
  · exact absurd mem List.not_mem_nil

/-- Outside the stack and `to` everything is as at the start. -/
theorem others_kept {xs : Ins [To, From]} (enter : Entered E s v) (left : AfterCopy s v w xs) : OthersUnchanged s (mine s) w.V := by
  intro q far
  refine (left.others q fun a mem written => ?_).trans (ahead_effect s q (Nat.le_of_not_lt fun near => ?_))
  · intro b
    exact far ⟨true, To.base s, 32⟩ (List.Mem.tail _ (List.Mem.head _)) rfl <| by
      rcases List.mem_cons.mp mem with rfl | mem
      · obtain ⟨j, hj, _⟩ := b
        exact absurd hj (Nat.not_lt_zero _)
      rcases List.mem_cons.mp mem with rfl | mem
      · exact to_same enter ▸ b
      rcases List.mem_cons.mp mem with rfl | mem
      · exact absurd (show false = true from written) (by decide)
      · exact absurd mem List.not_mem_nil
  · refine far ⟨true, below s 16, 16⟩ (List.Mem.head _) rfl ⟨(q - below s 16).toNat, near, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact (BitVec.sub_add_cancel q _).symm.trans (BitVec.add_comm _ _)

/-- `to` holds what `from` held. -/
theorem copied {x y : Contents four} (enter : Entered E s v) (left : AfterCopy s v w (x, y, ())) (to : BlockGiven To E s x)
    (apart : ApartAll [(1, 2, .any)] (mine s)) : BlockHolds s To w.V y := by
  obtain ⟨V, eq, after, _⟩ := left.written
  obtain ⟨fields, padding⟩ := PathCall.wrote enter (c := To) (y := y) after.1 eq (to_same enter) to.low (by decide) rfl
  exact ⟨fields, fun tight j hj pad => (padding j hj pad).trans
    (((PaddingKept.start s To).away (ahead_effect s) (stack_to apart)) tight j hj pad)⟩

/-- RESTORE: the last load reads the two slots. -/
theorem load {xs : Ins [To, From]} (room : StackGiven 16 E s) (enter : Entered E s v) (left : AfterCopy s v w xs)
    (apart : ApartAll [(1, 2, .any)] (mine s)) :
    ReadOK s (path1.after3 image w).V (path1.after3 image w).sp 16 (SvebM1b.pair16 s.regs.gpr[29] s.regs.gpr[30]) := by
  have same := stack_kept enter left apart
  have carry {k : Nat} {d : BitVec 64} (fit : k + 8 ≤ 16) (h : Saved.Spill (ahead s).V (below s 16 + BitVec.ofNat 64 k) 8 d) :
      Saved.Spill w.V (below s 16 + BitVec.ofNat 64 k) 8 d := h.carry fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same (k + i) (by omega)
  exact FrameSlots.readPair (k := 0) room.bytes (by decide) (left.sp.trans (ahead_sp s)) (carry (by decide) (saved s).1) (carry (by decide) (saved s).2)

/-! ## 5. The whole function -/

theorem whole {x y : Contents four} (loaded : Claim.Loaded plan E [code, OpenDoor.copy4.code]) (good : E.Safe) (det : CodeDet E.code)
    (start : At E (Layout.pc code.pc listing 0) s) (enabled : Simd.Enabled s) (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret)
    (to : BlockGiven To E s x) (from' : BlockGiven From E s y) (room : StackGiven 16 E s) (apart : ApartAll [(1, 2, .any)] (mine s)) :
    ∃ t, SimdRecord.Log plan E (InAreas (mine s)) 9 s t ∧ t.regs._PC = E.ret ∧ Simd.Frame (Simd.bank s) (Simd.bank t) ∧ Simd.Enabled t ∧
      ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ Claim.Kept 1 s g ∧ g[0] = 0#64 ∧ OthersUnchanged s (mine s) V ∧ BlockHolds s To V y := by
  have l : Loaded image plan E := loaded.1
  have wide {p : BitVec 64} {n al : Nat} (h : SpanAt (KitMem.InFootX (below s 16) 16) p n al) : SpanAt (InAreas (mine s)) p n al :=
    ⟨h.low, h.aligned, fun i hi => ⟨_, List.Mem.head _, h.covers i hi⟩⟩
  -- the way to the BL, brought into the form with vector registers
  have slot := FrameSlots.grantAt room.bytes 0 16 16 (by decide) (by decide) (by decide) (sp0 s)
  obtain ⟨u, first, atCall, here⟩ := SimdRecord.Contract.lift l keeps
    (fun _ l => path0.body l good det s _ (initial s) (wide slot.1) (FrameSlots.aligned room.bytes 1 (by decide) (top s)) slot.2)
    (Simd.bank s) s start ⟨startSnap s, rfl, enabled⟩
  -- the call: BL, the three instructions of `copy4`
  obtain ⟨v, d, w, n, enter, count, mid, back, snap, frame, still, left⟩ :=
    PathCall.callWorksVector (i := 2) (base := code.pc) (t := listing) (scope := InAreas (mine s)) l good det (f := OpenDoor.copy4.code) (reaches := []) loaded.2
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) atCall here OpenDoor.copy4.result (by decide) (x, y, ()) ()
      (fun v enter => ⟨fun _ h => (nomatch h), ⟨give_to enter to, give_from enter from' apart, trivial⟩, trivial, trivial, fun no => absurd rfl no, give_apart v _⟩)
      (fun v enter => give_inside enter _)
  obtain rfl : n = 3 := count 3 rfl
  -- the way from the BL to the RET
  have low16 := FrameSlots.grantAt room.bytes 0 16 8 (by decide) (by decide) (by decide) (left.sp.trans (ahead_sp s))
  have here3 : Layout.pc code.pc listing 2 + 4#64 = site image 3 := by decide +kernel
  rw [here3] at back
  obtain ⟨e, last, atRet, there⟩ := SimdRecord.Contract.lift l keeps
    (fun _ l => path1.body l good det s _ w s.regs.gpr[29] s.regs.gpr[30] (wide low16.1)
      (FrameSlots.aligned room.bytes 0 (by decide) (left.sp.trans (ahead_sp s))) (load room enter left apart))
    (Simd.bank d) d back (PathCall.nextSnap snap still)
  -- the RET
  have regs (j : Nat) (hj : j < 31) (from1 : 1 ≤ j) : (path1.out image w s.regs.gpr[29] s.regs.gpr[30]).g[j] = s.regs.gpr[j] := by
    dsimp only [path1.out, path1.after4, path1.after3]
    by_cases a : j = 30
    · subst a; simp only [Vector.getElem_setIfInBounds_self]
    by_cases b : j = 29
    · subst b; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact (left.saved j hj (Nat.zero_le _) a (fun h => nomatch h)).trans (ahead_regs s j hj b)
  have zero : (path1.out image w s.regs.gpr[29] s.regs.gpr[30]).g[0] = 0#64 := by
    dsimp only [path1.out, path1.after4, path1.after3]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
    change KitL1.moveWideG .MoveWideOp_Z ⟨0, 0, 0, 0⟩ (Vector.replicate 31 0) = 0#64
    decide +kernel
  have spEnd : (path1.out image w s.regs.gpr[29] s.regs.gpr[30]).sp = s.regs.SP_EL0 :=
    (FrameSlots.move (left.sp.trans (ahead_sp s)) (by decide) : w.sp + BitVec.ofInt 64 16 = below s 16 + BitVec.ofNat 64 16).trans (top s).symm
  obtain ⟨t, log, stop, kept, on, h⟩ := SimdRecord.finish (i := 5) (Q := atSnap s (path1.out image w s.regs.gpr[29] s.regs.gpr[30])) l good det
    (by decide +kernel) atRet there ((first.append mid).append last) low lr (regs 30 (by decide) (by decide)) frame (fun _ h => h)
  exact ⟨t, log, stop, kept, on, _, w.V, ⟨h.1, h.2.1, h.2.2.1.trans spEnd, trivial, h.2.2.2.2⟩, regs, zero, others_kept enter left, copied enter left to apart⟩

/-- Nine instructions, the three of `copy4` among them. Afterwards `to` holds what `from` held at the start, and w0 is 0. -/
theorem result : WorksVector code [OpenDoor.copy4.code] [To, From] [] [] [(1, 2, .any)] false 1 (.bits 0 0 32) [] (fun _ _ _ => True) (fun _ _ _ => 16)
    (some fun _ _ _ => 9) value := by
  intro plan E s loaded good det start _ xs given ys _ _ n all room apart enabled low lr
  obtain ⟨t, log, stop, frame, still, g, V, last, kept, zero, rest, holds⟩ :=
    whole loaded good det start enabled low lr given.1 given.2.1 (room (show 16 ≠ 0 by decide)) apart
  refine ⟨9, t, (fun _ h => Option.some.inj h), log, stop, frame, still, g, V, last, kept, ?_, (fun _ h => nomatch h), rest,
    ⟨holds.written (valid_free _ (by decide) _), .inl rfl, trivial⟩, trivial⟩
  show Claim.reg 32 g 0 = 0#32
  simp [Claim.reg, zero]

end OpenDoor.copy4_ok
end

#print axioms OpenDoor.copy4_ok.result
