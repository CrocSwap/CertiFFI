module
public import OpenDoor.touch
public import OpenDoor.touch.Paths
public import CertiFFI.Card.Entry.CallSafety.WorksWrite
public import CertiFFI.Card.Entry.CallSafety.TransferOps
public import CertiFFI.Card.Entry.CallSafety.CompareValue

@[expose] public noncomputable section
namespace OpenDoor.touch
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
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
open Steps.touch

/-! ## 1. The claim: the library's words, the numbers of this function -/

/-- x0 points to a struct of 24 bytes at a multiple of 8. Three fields of 8 bytes: len at 0, slot at 8, seen at 16. Read and written. -/
abbrev outer : Block := ⟨.reg 0, 24, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩, ⟨16, 8, 1, []⟩], .update, false, false⟩
/-- THE FOLLOWED POINTER, AND IT MAY BE NULL (the first `true`). The field 8 bytes behind the start of `outer` holds, at the call, 0 or
the address of a second struct of 24 bytes: pos at 0 and cap at 8 with 8 bytes, kind at 16 and err at 20 with 4 bytes. Read and written. -/
abbrev inner : Block := ⟨.stored (.reg 0) 8, 24, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩, ⟨16, 4, 1, []⟩, ⟨20, 4, 1, []⟩], .update, true, false⟩
abbrev Queue := Contents outer.parts
abbrev Slot := Contents inner.parts

def counted (q : Queue) : Queue := (q.1, q.2.1, #v[q.2.2.1[0] + 1#64], ())
def marked (p : Slot) : Slot := (p.1, p.2.1, p.2.2.1, #v[3#32], ())
/-- `none`: the pointer is NULL. Then the function returns 0 and only counts. Else it returns `pos`, counts, and sets `err` to 3. -/
def model (q : Queue) : Option Slot → BitVec 64 × Queue × Option Slot
  | none => (0#64, counted q, none)
  | some p => (p.1[0], counted q, some (marked p))
def value : State → Ins [outer, inner] → Rows [] → (.bits 0 0 64 : Answer).Value × Outs [outer, inner] × Results [] :=
  fun _ x _ => let y := model x.1 x.2.1; (y.1, (y.2.1, y.2.2, ()), ())
def steps : State → Ins [outer, inner] → Rows [] → Nat := fun _ x _ => match (x.2.1 : Option Slot) with | none => 6 | some _ => 9

/-! ## 2. From instructions to registers. `slot` and `seen` are the two numbers that the first instruction loads. -/

theorem registers1 (t : StateSnap) (slot seen : BitVec 64) : (path1.after1 image t slot seen).g =
    ((t.g.setIfInBounds 2 slot).setIfInBounds 1 seen).setIfInBounds 1 (seen + 1#64) := by
  refine congrArg (fun z => ((t.g.setIfInBounds 2 slot).setIfInBounds 1 seen).setIfInBounds 1 z)
    ((Transfer.addImm _ _ _ 1 1 1 (by decide)).trans ?_)
  exact congrArg (fun z => z + 1#64) (Vector.getElem_setIfInBounds_self (by decide))

theorem registers4 (t : StateSnap) (slot seen : BitVec 64) : (path1.after4 image t slot seen).g =
    (((t.g.setIfInBounds 2 slot).setIfInBounds 1 seen).setIfInBounds 1 (seen + 1#64)).setIfInBounds 0 0#64 :=
  (congrArg (fun z => (path1.after1 image t slot seen).g.setIfInBounds 0 z) (Transfer.zeroX _ _)).trans
    (congrArg (fun g => g.setIfInBounds 0 0#64) (registers1 t slot seen))

theorem registers6 (t : StateSnap) (slot seen pos : BitVec 64) : (path1.after6 image t slot seen pos).g =
    ((path1.after4 image t slot seen).g.setIfInBounds 0 pos).setIfInBounds 1 3#64 := by
  have three (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_Z ⟨0, 0, 3, 1⟩ g = 3#64 := by
    change KitL1.moveWideG .MoveWideOp_Z ⟨0, 0, 3, 0⟩ (Vector.replicate 31 0) = 3#64
    decide +kernel
  change ((path1.after4 image t slot seen).g.setIfInBounds 0 _).setIfInBounds 1 _ = _
  rw [Transfer.loadX, three]

/-- At the return, if the pointer is not NULL: the registers of `after6`, because the last store changes none. -/
theorem registers7 (t : StateSnap) (slot seen pos : BitVec 64) : (path1.out image t slot seen pos).g =
    (((((t.g.setIfInBounds 2 slot).setIfInBounds 1 seen).setIfInBounds 1 (seen + 1#64)).setIfInBounds 0 0#64).setIfInBounds 0 pos).setIfInBounds 1 3#64 :=
  (registers6 t slot seen pos).trans
    (congrArg (fun g => (g.setIfInBounds 0 pos).setIfInBounds 1 3#64) (registers4 t slot seen))

/-- The last store: the memory of `after4`, with 4 new bytes. -/
theorem memory7 (t : StateSnap) (slot seen pos : BitVec 64) : (path1.out image t slot seen pos).V =
    patch (path1.after4 image t slot seen).V
      (baseOf (path1.after6 image t slot seen pos).g (path1.after6 image t slot seen pos).sp 2 + BitVec.ofInt 64 20) 4
      (fun j => (Sail.BitVec.castWidth (m := 4 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 32 1
        (KitL1.onGpr (path1.after6 image t slot seen pos).g))).extractLsb' (8 * j) 8) := rfl

theorem kept7 (s : State) (slot seen pos : BitVec 64) : Kept 3 s (path1.out image (initial s) slot seen pos).g := by
  intro j hj hi
  rw [registers7]
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  rfl

theorem answer7 (t : StateSnap) (slot seen pos : BitVec 64) : reg 64 (path1.out image t slot seen pos).g 0 = pos := by
  simp only [reg, registers7, dite_true, show (0 : Nat) < 31 by decide]
  simp

/-! ## 3. The proof -/

/-- The bytes that the function may touch: the stack (0 bytes here), then one entry for each struct. If the pointer is NULL,
the second struct has `n` = 0 bytes. -/
abbrev touched (s : State) (n : Nat) : List Area := [⟨true, below s 0, 0⟩, ⟨true, outer.base s, 24⟩, ⟨true, inner.base s, n⟩]

/-- Instructions 0 to 2 are the same on both ways: load `slot` and `seen`, store `seen + 1`. -/
theorem first {E : Env} {s : State} {q : Queue} (g0 : BlockGiven outer E s q) (n : Nat) :
    let t0 := initial s
    let t1 := path1.after1 image t0 q.2.1[0] q.2.2.1[0]
    let t2 := path1.after2 image t0 q.2.1[0] q.2.2.1[0]
    SpanAt (InAreas (touched s n)) (baseOf t0.g t0.sp 0 + BitVec.ofInt 64 8) 16 8 ∧
    ReadOK s t0.V (baseOf t0.g t0.sp 0 + BitVec.ofInt 64 8) 16 (SvebM1b.pair16 q.2.1[0] q.2.2.1[0]) ∧
    SpanAt (InAreas (touched s n)) (baseOf t1.g t1.sp 0 + BitVec.ofInt 64 16) 8 8 ∧
    WriteNormalOK E s (baseOf t1.g t1.sp 0 + BitVec.ofInt 64 16) 8 ∧
    BlockHolds s outer t2.V (counted q) ∧ OthersUnchanged s (touched s n) t2.V ∧
    Versions.Effect (memory s) t2.V (outer.base s + BitVec.ofNat 64 16) 8 := by
  intro t0 t1 t2
  have slot : Versions.wordView (memory s) (outer.base s + BitVec.ofNat 64 8) 8 q.2.1[0] := (g0.holds (.inr rfl)).2.1 0 (by decide)
  have seen : Versions.wordView (memory s) (outer.base s + BitVec.ofNat 64 16) 8 q.2.2.1[0] := (g0.holds (.inr rfl)).2.2.1 0 (by decide)
  have mem : (⟨true, outer.base s, 24⟩ : Area) ∈ touched s n := .tail _ (.head _)
  have at0 : baseOf t0.g t0.sp 0 + BitVec.ofInt 64 8 = outer.base s + BitVec.ofNat 64 8 := rfl
  have x0 : t1.g[0] = outer.base s := by
    rw [show t1.g = _ from registers1 _ _ _]
    simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]
    rfl
  have x1 : t1.g[1] = q.2.2.1[0] + 1#64 := by
    rw [show t1.g = _ from registers1 _ _ _]; exact Vector.getElem_setIfInBounds_self (by decide)
  have at2 : baseOf t1.g t1.sp 0 + BitVec.ofInt 64 16 = outer.base s + BitVec.ofNat 64 16 := congrArg (fun z => z + BitVec.ofNat 64 16) x0
  have data := data_x t1.g 1 (by decide) x1
  have stored := struct_store (b := outer) (x := q) (y := counted q) (off := 16) at2 data (BlockHolds.start g0 (.inr rfl))
    (OthersUnchanged.start s (touched s n)) mem (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
    (Updated.miss (by decide) (Updated.miss (by decide) (Updated.field trivial)))
  refine ⟨?_, ?_, ?_, ?_, stored.1, stored.2, ?_⟩
  · rw [at0]; exact g0.span mem (by decide) (by decide) (by decide)
  · rw [at0]
    exact g0.loadNow (.inr rfl) (by decide) (two_longs slot (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact seen))
  · rw [at2]; exact g0.span mem (by decide) (by decide) (by decide)
  · rw [at2]; exact g0.store (by decide) (by decide)
  · rw [← at2]
    have view : t2.V = patch t1.V (baseOf t1.g t1.sp 0 + BitVec.ofInt 64 16) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8)
      (IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (KitL1.onGpr t1.g))).extractLsb' (8 * j) 8) := rfl
    rw [view]
    exact Versions.Effect.ofPatch t1.V _ 8 _

theorem result : Works code [] [outer, inner] [] [] [] false 3 (.bits 0 0 64) [] (fun _ _ _ => True) (fun _ _ _ => 0)
    (some steps) value := by
  intro plan E s l good det start _ x
  obtain ⟨q, p, ⟨⟩⟩ := x
  -- THE STEP THAT FOLLOWS THE POINTER, for both cases: the number in the field, now in x2, is the place of the second struct.
  have x2 (g0 : BlockGiven outer E s q) : (path1.after3 image (initial s) q.2.1[0] q.2.2.1[0]).g[2] = inner.base s := by
    have there : inner.base s = q.2.1[0] := g0.pointer ((g0.holds (.inr rfl)).2.1 0 (by decide))
    rw [there, show (path1.after3 image (initial s) q.2.1[0] q.2.2.1[0]).g = _ from registers4 _ _ _]
    simp
  cases p with
  | none =>
    -- CASE NULL. The caller gives no second struct. All we know, and all we need, is that the pointer is 0.
    intro given _ _ _ _ _ _ _ low lr
    have g0 : BlockGiven outer E s q := given.1
    replace x2 := x2 g0
    have null : inner.base s = 0#64 := given.2.1
    obtain ⟨span0, load0, span2, store2, holds, rest, _⟩ := first g0 0
    have guard : cbzIsZero 1 2 (path0.after3 image (initial s) q.2.1[0] q.2.2.1[0]).g = true :=
      (CompareValue.cbzX _ 2 (by decide) x2).trans (decide_eq_true null)
    obtain ⟨u, path, here, snap, log⟩ := path0.body (img := image) l good det s (InAreas (touched s 0)) (initial s) q.2.1[0] q.2.2.1[0]
      span0 load0 span2 store2 guard s start (startSnap s)
    have regs : (path0.out image (initial s) q.2.1[0] q.2.2.1[0]).g = _ := registers4 _ _ _
    have kept : Kept 3 s (path0.out image (initial s) q.2.1[0] q.2.2.1[0]).g := by
      intro j hj hi
      rw [regs]
      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
      rfl
    have answer : reg 64 (path0.out image (initial s) q.2.1[0] q.2.2.1[0]).g 0 = 0#64 := by
      simp only [reg, regs, dite_true, show (0 : Nat) < 31 by decide]
      simp
    refine Finish.atRet (i := 8) (out := path0.out image (initial s) q.2.1[0] q.2.2.1[0]) l good det (by decide +kernel)
      path here snap log low lr (kept 30 (by decide) (by decide)) (fun t h => ?_) rfl
    exact ⟨_, _, ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.2⟩, kept, answer, (fun _ no => nomatch no), rest,
      ⟨holds.written (valid_free _ (by decide) _), rfl, trivial⟩, trivial⟩
  | some p =>
    -- CASE NOT NULL. Now the caller gives the second struct, and it lies apart from the first one, because both are written.
    intro given _ _ _ _ _ _ sep low lr
    have g0 : BlockGiven outer E s q := given.1
    replace x2 := x2 g0
    have g1 : BlockGiven inner E s p := given.2.1
    have low0 : (outer.base s).toNat + 24 ≤ 2^55 := g0.low
    have low1 : (inner.base s).toNat + 24 ≤ 2^55 := g1.low
    replace sep : ApartAll [] (touched s 24) := sep
    have apart0 : Versions.Apart (outer.base s + BitVec.ofNat 64 16) 8 (inner.base s) 24 :=
      sep.store (i := 1) (j := 2) (by show 1 < 3; decide) (by show 2 < 3; decide) (by decide) rfl (fun _ => ⟨nofun, nofun⟩) low0 low1 (by show 16 + 8 ≤ 24; decide)
    have apart1 : Versions.Apart (inner.base s + BitVec.ofNat 64 20) 4 (outer.base s) 24 :=
      sep.store (i := 2) (j := 1) (by show 2 < 3; decide) (by show 1 < 3; decide) (by decide) rfl (fun _ => ⟨nofun, nofun⟩) low1 low0 (by show 20 + 4 ≤ 24; decide)
    obtain ⟨span0, load0, span2, store2, holds, rest, effect⟩ := first g0 24
    have some0 : inner.base s ≠ 0#64 := g1.some
    have guard : cbzIsZero 1 2 (path1.after3 image (initial s) q.2.1[0] q.2.2.1[0]).g = false :=
      (CompareValue.cbzX _ 2 (by decide) x2).trans (decide_eq_false some0)
    -- The store into the first struct has not changed the second one.
    have holds1 : BlockHolds s inner (path1.after4 image (initial s) q.2.1[0] q.2.2.1[0]).V p :=
      (BlockHolds.start g1 (.inr rfl)).away effect apart0 (by decide)
    have pos : Versions.wordView (path1.after4 image (initial s) q.2.1[0] q.2.2.1[0]).V (inner.base s + BitVec.ofNat 64 0) 8 p.1[0] :=
      holds1.parts.1 0 (by decide)
    have mem : (⟨true, inner.base s, 24⟩ : Area) ∈ touched s 24 := .tail _ (.tail _ (.head _))
    -- ldr x0, [x2]
    have at5 : baseOf (path1.after4 image (initial s) q.2.1[0] q.2.2.1[0]).g (path1.after4 image (initial s) q.2.1[0] q.2.2.1[0]).sp 2
        + BitVec.ofInt 64 0 = inner.base s + BitVec.ofNat 64 0 := congrArg (fun z => z + BitVec.ofNat 64 0) x2
    -- str w1, [x2, #20]
    have y2 : (path1.after6 image (initial s) q.2.1[0] q.2.2.1[0] p.1[0]).g[2] = inner.base s := by
      rw [registers6]
      simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]
      exact x2
    have y1 : (path1.after6 image (initial s) q.2.1[0] q.2.2.1[0] p.1[0]).g[1] = 3#64 := by
      rw [registers6]; exact Vector.getElem_setIfInBounds_self (by decide)
    have at7 : baseOf (path1.after6 image (initial s) q.2.1[0] q.2.2.1[0] p.1[0]).g
        (path1.after6 image (initial s) q.2.1[0] q.2.2.1[0] p.1[0]).sp 2 + BitVec.ofInt 64 20 = inner.base s + BitVec.ofNat 64 20 :=
      congrArg (fun z => z + BitVec.ofNat 64 20) y2
    have data := data_w (path1.after6 image (initial s) q.2.1[0] q.2.2.1[0] p.1[0]).g 1 (by decide) y1
    have stored : BlockHolds s inner (path1.out image (initial s) q.2.1[0] q.2.2.1[0] p.1[0]).V (marked p) ∧
        OthersUnchanged s (touched s 24) (path1.out image (initial s) q.2.1[0] q.2.2.1[0] p.1[0]).V := by
      rw [memory7]
      exact struct_store (b := inner) (x := p) (y := marked p) (off := 20) at7 data holds1 rest mem (by decide) (by decide)
        (by decide) (by decide) (fun _ => by decide)
        (Updated.miss (by decide) (Updated.miss (by decide) (Updated.miss (by decide) (Updated.field trivial))))
    -- The store into the second struct has not changed the first one.
    have effect1 : Versions.Effect (path1.after4 image (initial s) q.2.1[0] q.2.2.1[0]).V
        (path1.out image (initial s) q.2.1[0] q.2.2.1[0] p.1[0]).V (inner.base s + BitVec.ofNat 64 20) 4 := by
      rw [← at7, memory7]
      exact Versions.Effect.ofPatch _ _ _ _
    have holds0 : BlockHolds s outer (path1.out image (initial s) q.2.1[0] q.2.2.1[0] p.1[0]).V (counted q) :=
      holds.away (p := inner.base s + BitVec.ofNat 64 20) (n := 4) effect1
        apart1 (by decide)
    obtain ⟨u, path, here, snap, log⟩ := path1.body (img := image) l good det s (InAreas (touched s 24)) (initial s) q.2.1[0] q.2.2.1[0] p.1[0]
      span0 load0 span2 store2 guard
      (by rw [at5]; exact g1.span mem (by decide) (by decide) (by decide)) (by rw [at5]; exact g1.loadNow (.inr rfl) (by decide) pos)
      (by rw [at7]; exact g1.span mem (by decide) (by decide) (by decide)) (by rw [at7]; exact g1.store (by decide) (by decide))
      s start (startSnap s)
    have kept : Kept 3 s (path1.out image (initial s) q.2.1[0] q.2.2.1[0] p.1[0]).g := kept7 s q.2.1[0] q.2.2.1[0] p.1[0]
    have answer : reg 64 (path1.out image (initial s) q.2.1[0] q.2.2.1[0] p.1[0]).g 0 = p.1[0] := answer7 (initial s) q.2.1[0] q.2.2.1[0] p.1[0]
    refine Finish.atRet (i := 8) (out := path1.out image (initial s) q.2.1[0] q.2.2.1[0] p.1[0]) l good det (by decide +kernel)
      path here snap log low lr (kept 30 (by decide) (by decide)) (fun t h => ?_) rfl
    exact ⟨(path1.out image (initial s) q.2.1[0] q.2.2.1[0] p.1[0]).g, (path1.out image (initial s) q.2.1[0] q.2.2.1[0] p.1[0]).V,
      ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.2⟩, kept, answer, (fun _ no => nomatch no), stored.2,
      ⟨holds0.written (valid_free _ (by decide) _), stored.1.written (valid_free _ (by decide) _), trivial⟩, trivial⟩

end OpenDoor.touch
end

#print axioms OpenDoor.touch.result
