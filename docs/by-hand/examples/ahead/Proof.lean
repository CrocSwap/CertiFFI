module
public import OpenDoor.ahead
public import OpenDoor.ahead.Paths
public import CertiFFI.Card.Entry.CallSafety.WorksWrite
public import CertiFFI.Card.Entry.CallSafety.TransferOps
public import CertiFFI.Card.Entry.CallSafety.CompareValue

@[expose] public noncomputable section
namespace OpenDoor.ahead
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
open Steps.ahead

/-! ## 1. The claim: the library's words, the numbers of this function -/

/-- x0 points to a struct of 24 bytes at a multiple of 8. Three fields of 8 bytes: len at 0, slot at 8, seen at 16. Only read. -/
abbrev outer : Block := ⟨.reg 0, 24, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩, ⟨16, 8, 1, []⟩], .read, false, false⟩
/-- THE FOLLOWED POINTER. The field 8 bytes behind the start of `outer` holds, at the call, the address of a second struct of 24 bytes:
pos at 0 and cap at 8 with 8 bytes, kind at 16 and err at 20 with 4 bytes. Only read, and never NULL. -/
abbrev inner : Block := ⟨.stored (.reg 0) 8, 24, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩, ⟨16, 4, 1, []⟩, ⟨20, 4, 1, []⟩], .read, false, false⟩
abbrev Queue := Contents outer.parts
abbrev Slot := Contents inner.parts

/-- What the function returns: `len` of the first struct plus `pos` of the second, modulo 2^64. -/
def model (q : Queue) (p : Slot) : BitVec 64 := q.1[0] + p.1[0]
def value : State → Ins [outer, inner] → Rows [] → (.bits 0 0 64 : Answer).Value × Outs [outer, inner] × Results [] :=
  fun _ x _ => (model x.1 x.2.1, ((), (), ()), ())

/-! ## 2. From instructions to registers -/

theorem registers (t : StateSnap) (len p pos : BitVec 64) : (path0.out image t len p pos).g =
    (((t.g.setIfInBounds 0 len).setIfInBounds 1 p).setIfInBounds 1 pos).setIfInBounds 0 (pos + len) := by
  have w1 : (path0.after1 image t len p pos).g = ((t.g.setIfInBounds 0 len).setIfInBounds 1 p).setIfInBounds 1 pos :=
    congrArg (fun z => ((t.g.setIfInBounds 0 len).setIfInBounds 1 p).setIfInBounds 1 z) (Transfer.loadX _)
  change (path0.after1 image t len p pos).g.setIfInBounds 0
    (AddSubShift.result false false ⟨1, 0, 0, 0, 1, 0⟩ (KitL1.onGpr (path0.after1 image t len p pos).g)).1 = _
  rw [Scalar.addLslX _ 0 1 0 0 (by decide) (by decide), w1]
  simp

/-! ## 3. The proof -/

/-- The bytes that the function may touch: the stack (0 bytes here), then one entry for each struct. -/
abbrev touched (s : State) : List Area := [⟨true, below s 0, 0⟩, ⟨false, outer.base s, 24⟩, ⟨false, inner.base s, 24⟩]

theorem result : Works code [] [outer, inner] [] [] [] false 2 (.bits 0 0 64) [] (fun _ _ _ => True) (fun _ _ _ => 0)
    (some fun _ _ _ => 4) value := by
  intro plan E s l good det start _ x given _ _ _ _ _ _ _ low lr
  obtain ⟨q, p, ⟨⟩⟩ := x
  have g0 : BlockGiven outer E s q := given.1
  have g1 : BlockGiven inner E s p := given.2.1
  -- What the fields hold at the call. The number of `.2` is the number of the field.
  have len : Versions.wordView (memory s) (outer.base s + BitVec.ofNat 64 0) 8 q.1[0] := (g0.holds (.inl rfl)).1 0 (by decide)
  have slot : Versions.wordView (memory s) (outer.base s + BitVec.ofNat 64 8) 8 q.2.1[0] := (g0.holds (.inl rfl)).2.1 0 (by decide)
  have pos : Versions.wordView (memory s) (inner.base s + BitVec.ofNat 64 0) 8 p.1[0] := (g1.holds (.inl rfl)).1 0 (by decide)
  -- THE STEP THAT FOLLOWS THE POINTER: the number in the field is the start of the second struct.
  have there : inner.base s = q.2.1[0] := g0.pointer slot
  -- The first load, ldp x0, x1, [x0]
  have at0 : baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 0 = outer.base s + BitVec.ofNat 64 0 := rfl
  have span0 : SpanAt (InAreas (touched s)) (baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 0) 16 8 := by
    rw [at0]; exact g0.span (.tail _ (.head _)) (by decide) (by decide) (by decide)
  have load0 : ReadOK s (initial s).V (baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 0) 16
      (SvebM1b.pair16 q.1[0] q.2.1[0]) := by
    rw [at0]
    exact g0.loadNow (.inl rfl) (by decide) (two_longs len (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact slot))
  -- The second load, ldr x1, [x1]. Its address is the number just loaded, so it is the start of the second struct.
  have at1 : baseOf (path0.after0 image (initial s) q.1[0] q.2.1[0]).g (path0.after0 image (initial s) q.1[0] q.2.1[0]).sp 1
      + BitVec.ofInt 64 0 = inner.base s + BitVec.ofNat 64 0 := by
    rw [there]
    exact congrArg (fun z => z + BitVec.ofNat 64 0) (Vector.getElem_setIfInBounds_self (by decide))
  have span1 : SpanAt (InAreas (touched s)) (baseOf (path0.after0 image (initial s) q.1[0] q.2.1[0]).g
      (path0.after0 image (initial s) q.1[0] q.2.1[0]).sp 1 + BitVec.ofInt 64 0) 8 8 := by
    rw [at1]; exact g1.span (.tail _ (.tail _ (.head _))) (by decide) (by decide) (by decide)
  have load1 : ReadOK s (path0.after0 image (initial s) q.1[0] q.2.1[0]).V (baseOf (path0.after0 image (initial s) q.1[0] q.2.1[0]).g
      (path0.after0 image (initial s) q.1[0] q.2.1[0]).sp 1 + BitVec.ofInt 64 0) 8 p.1[0] := by
    rw [at1]; exact g1.loadNow (.inl rfl) (by decide) pos
  -- The way through the code, and the return
  obtain ⟨u, path, here, snap, log⟩ := path0.body l good det s (InAreas (touched s)) (initial s) q.1[0] q.2.1[0] p.1[0]
    span0 load0 span1 load1 s start (startSnap s)
  have kept : Kept 2 s (path0.out image (initial s) q.1[0] q.2.1[0] p.1[0]).g := by
    intro j hj hi
    rw [registers]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    rfl
  have answer : reg 64 (path0.out image (initial s) q.1[0] q.2.1[0] p.1[0]).g 0 = model q p := by
    simp only [reg, registers, model, dite_true, show (0 : Nat) < 31 by decide]
    simp [BitVec.add_comm]
  refine Finish.atRet (i := 3) (out := path0.out image (initial s) q.1[0] q.2.1[0] p.1[0]) l good det (by decide +kernel)
    path here snap log low lr (kept 30 (by decide) (by decide)) (fun t h => ?_) rfl
  -- At the return: registers, result, nothing written, and nothing to say about two structs that are only read
  exact ⟨_, _, ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.2⟩, kept, answer, (fun _ no => nomatch no), OthersUnchanged.start s _,
    ⟨.inl rfl, .inl rfl, trivial⟩, trivial⟩

end OpenDoor.ahead
end

#print axioms OpenDoor.ahead.result
