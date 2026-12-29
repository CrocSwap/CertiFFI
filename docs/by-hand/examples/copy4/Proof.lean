module
public import OpenDoor.copy4
public import OpenDoor.copy4.Paths
public import CertiFFI.Card.Entry.CallSafety.SimdReturn
public import CertiFFI.Card.Entry.CallSafety.WorksVector
public import CertiFFI.Card.Entry.CallSafety.WorksWrite

/-! A struct of 32 bytes is copied through two vector registers: ldp q0, q1, [x1]; stp q0, q1, [x0]; ret.
`Works` can't be proved for this function, `WorksVector` can: q0 and q1 are changed. -/
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
@[expose] public noncomputable section
namespace OpenDoor.copy4
open Claim.Memory Claim.Memory.WriteGen Steps.copy4

theorem rows : Layout.rowsOK listing width = true := by decide +kernel

abbrev four : List Part := [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩, ⟨16, 8, 1, []⟩, ⟨24, 8, 1, []⟩]
/-- `to` is written, its old contents are unknown; `from` is only read. -/
abbrev To : Block := ⟨.reg 0, 32, 8, four, .fill, false, false⟩
abbrev From : Block := ⟨.reg 1, 32, 8, four, .read, false, false⟩
def value : State → Ins [To, From] → Rows [] → (Answer.void).Value × Outs [To, From] × Results [] := fun _ xs _ => ((), (xs.2.1, (), ()), ())
abbrev mine (s : State) : List Area := [⟨true, below s 0, 0⟩, ⟨true, To.base s, 32⟩, ⟨false, From.base s, 32⟩]

variable {plan : AccessPlan} {E : Env} {s : State}
abbrev site (i : Nat) : BitVec 64 := Layout.pc code.pc listing i
abbrev start (s : State) : Simd.Snap := ⟨⟨s.regs.gpr, s.regs.SP_EL0, none, Claim.memory s⟩, Simd.bank s⟩

/-- What one register of the pair holds after the load, seen by the store. -/
theorem low_bits (d : BitVec (16 * 8)) : (d.zeroExtend 128).extractLsb' 0 128 = d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem whole {old z : Contents four} (l : Layout.Placed plan E code.pc listing width) (good : E.Safe) (det : CodeDet E.code)
    (enter : At E (site 0) s) (enabled : Simd.Enabled s) (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret)
    (to : BlockGiven To E s old) (from' : BlockGiven From E s z) :
    ∃ t, SimdRecord.Log plan E (InAreas (mine s)) 3 s t ∧ t.regs._PC = E.ret ∧ Simd.Frame (Simd.bank s) (Simd.bank t) ∧ Simd.Enabled t ∧
      ∃ V, atState s s.regs.gpr s.regs.SP_EL0 none V t ∧ OthersUnchanged s (mine s) V ∧ BlockHolds s To V z := by
  let lo := SvebM1b.pair16 z.1[0] z.2.1[0]
  let hi := SvebM1b.pair16 z.2.2.1[0] z.2.2.2.1[0]
  have off0 (p : BitVec 64) : p + BitVec.ofInt 64 0 = p + BitVec.ofNat 64 0 := rfl
  have off16 (p : BitVec 64) : p + BitVec.ofInt 64 0 + BitVec.ofNat 64 16 = p + BitVec.ofNat 64 16 := by rw [off0, BitVec.add_zero]
  -- the load
  have held := from'.holds (Or.inl rfl)
  have viewLo : Versions.wordView (Claim.memory s) (From.base s + BitVec.ofNat 64 0) 16 lo := by
    refine two_longs (held.1 0 (by decide)) ?_
    rw [BitVec.add_zero]
    exact held.2.1 0 (by decide)
  have viewHi : Versions.wordView (Claim.memory s) (From.base s + BitVec.ofNat 64 16) 16 hi := by
    refine two_longs (held.2.2.1 0 (by decide)) ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact held.2.2.2.1 0 (by decide)
  have readLo : ReadOK s (Claim.memory s) (From.base s + BitVec.ofNat 64 0) 16 lo := from'.loadNow (Or.inl rfl) (by decide) viewLo
  have readHi : ReadOK s (Claim.memory s) (From.base s + BitVec.ofNat 64 16) 16 hi := from'.loadNow (Or.inl rfl) (by decide) viewHi
  have span0 := from'.span (all := mine s) (w := false) (off := 0) (n := 32) (al := 1) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    (by decide) (by decide) (by decide)
  let x1 := Simd.withLoad (Simd.withLoad (start s) 0 lo) 1 hi
  have run0 := vector0.step (img := image) l good det s (InAreas (mine s)) (start s) lo hi span0 readLo
    (by show ReadOK s (Claim.memory s) (From.base s + BitVec.ofInt 64 0 + BitVec.ofNat 64 16) 16 hi; rw [off16]; exact readHi)
  -- the store
  have span1 := to.span (all := mine s) (w := true) (off := 0) (n := 32) (al := 1) (List.Mem.tail _ (List.Mem.head _))
    (by decide) (by decide) (by decide)
  let x2 := Simd.withStore (Simd.withStore x1 .quad 0 (To.base s + BitVec.ofInt 64 0)) .quad 1 (To.base s + BitVec.ofInt 64 0 + BitVec.ofNat 64 16)
  have run1 := vector1.step (img := image) l good det s (InAreas (mine s)) x1 span1 ((to.write (by decide)).sub 0 32 (by decide))
  obtain ⟨u, log, at2, snap⟩ := (run0.seq run1) s enter ⟨startSnap s, rfl, enabled⟩
  -- what the memory holds now
  have dataLo : Simd.storeValue x1 .quad 0 = lo := by
    show (Simd.read (Simd.put (Simd.put (Simd.bank s) 0 (lo.zeroExtend 128)) 1 (hi.zeroExtend 128)) 0).extractLsb' 0 128 = lo
    rw [Simd.read_other _ (by decide), Simd.read_put]
    exact low_bits lo
  have dataHi : Simd.storeValue x1 .quad 1 = hi := by
    show (Simd.read (Simd.put (Simd.put (Simd.bank s) 0 (lo.zeroExtend 128)) 1 (hi.zeroExtend 128)) 1).extractLsb' 0 128 = hi
    rw [Simd.read_put]
    exact low_bits hi
  let W0 := patch (Claim.memory s) (To.base s + BitVec.ofNat 64 0) 16 (fun j => (Simd.storeValue x1 .quad 0).extractLsb' (8 * j) 8)
  let W1 := patch W0 (To.base s + BitVec.ofNat 64 16) 16 (fun j => (Simd.storeValue x1 .quad 1).extractLsb' (8 * j) 8)
  have memory : x2.core.V = W1 := by
    show Simd.storeBytes (Simd.storeBytes (Claim.memory s) (To.base s + BitVec.ofInt 64 0) 16 (Simd.storeValue x1 .quad 0))
      (To.base s + BitVec.ofInt 64 0 + BitVec.ofNat 64 16) 16 (Simd.storeValue x1 .quad 1) = W1
    rw [off16, off0]
    rfl
  have eff0 : Versions.Effect (Claim.memory s) W0 (To.base s + BitVec.ofNat 64 0) 16 := Versions.Effect.ofWord _ _ 16 _
  have eff1 : Versions.Effect W0 W1 (To.base s + BitVec.ofNat 64 16) 16 := Versions.Effect.ofWord _ _ 16 _
  have new0 : Versions.wordView W0 (To.base s + BitVec.ofNat 64 0) 16 lo := stored_view _ _ 16 dataLo (by decide)
  have new1 : Versions.wordView W1 (To.base s + BitVec.ofNat 64 16) 16 hi := stored_view _ _ 16 dataHi (by decide)
  have still0 : Versions.wordView W1 (To.base s + BitVec.ofNat 64 0) 16 lo :=
    Versions.wordView.carry new0 (eff1.keep (apart_within (To.base s) (size := 32) (by decide) (by decide) (by decide) (Or.inl (by decide))))
  have half {o : Nat} {d : BitVec (16 * 8)} (v : Versions.wordView W1 (To.base s + BitVec.ofNat 64 o) 16 d) (k : Nat) (h : k + 8 ≤ 16) :
      Versions.wordView W1 (To.base s + BitVec.ofNat 64 (o + k)) 8 (d.extractLsb' (8 * k) (8 * 8)) := by
    have e := v.lane k 8 h
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at e
  have holds : BlockHolds s To x2.core.V z := by
    rw [memory]
    have pad := ((PaddingKept.start s To).store eff0 (by decide) (by decide) (fun _ => by decide)).store eff1 (by decide) (by decide) (fun _ => by decide)
    refine ⟨⟨?_, ?_, ?_, ?_, trivial⟩, pad⟩ <;> intro i hi' <;> obtain rfl : i = 0 := Nat.lt_one_iff.mp hi'
    · have h := half still0 0 (by decide)
      rw [show lo.extractLsb' (8 * 0) (8 * 8) = z.1[0] from two_x_lo _ _] at h
      exact h
    · have h := half still0 8 (by decide)
      rw [show lo.extractLsb' (8 * 8) (8 * 8) = z.2.1[0] from two_x_hi _ _] at h
      exact h
    · have h := half new1 0 (by decide)
      rw [show hi.extractLsb' (8 * 0) (8 * 8) = z.2.2.1[0] from two_x_lo _ _] at h
      exact h
    · have h := half new1 8 (by decide)
      rw [show hi.extractLsb' (8 * 8) (8 * 8) = z.2.2.2.1[0] from two_x_hi _ _] at h
      exact h
  have rest : OthersUnchanged s (mine s) x2.core.V := by
    rw [memory]
    exact ((OthersUnchanged.start s _).store (a := ⟨true, To.base s, 32⟩) (List.Mem.tail _ (List.Mem.head _)) rfl (by show 0 + 16 ≤ 32; decide) eff0).store
      (a := ⟨true, To.base s, 32⟩) (List.Mem.tail _ (List.Mem.head _)) rfl (by show 16 + 16 ≤ 32; decide) eff1
  have frame : Simd.Frame (Simd.bank s) x2.v :=
    ((Simd.Frame.refl _).put 0 _ (fun l h => absurd (And.intro l h) (by decide))).put 1 _ (fun l h => absurd (And.intro l h) (by decide))
  obtain ⟨t, log', stop, kept, still, V, post⟩ := SimdRecord.finish (i := 2) (Q := fun t => ∃ V, atState s s.regs.gpr s.regs.SP_EL0 none V t ∧
      OthersUnchanged s (mine s) V ∧ BlockHolds s To V z) l good det (by decide +kernel) at2 snap log low lr rfl frame
    (fun _ h => ⟨_, h, rest, holds⟩)
  exact ⟨t, log', stop, kept, still, V, post⟩

/-- Three instructions, and afterwards `to` holds what `from` held at the start. `to` and `from` may overlap in any way: everything is read before
anything is written. -/
theorem result : WorksVector code [] [To, From] [] [] [(1, 2, .any)] false 0 .void [] (fun _ _ _ => True) (fun _ _ _ => 0) (some fun _ _ _ => 3) value := by
  intro plan E s loaded good det enter _ xs given ys _ _ n all _ _ enabled low lr
  obtain ⟨t, log, stop, frame, still, V, last, rest, holds⟩ := whole loaded good det enter enabled low lr given.1 given.2.1
  exact ⟨3, t, (fun _ h => Option.some.inj h), log, stop, frame, still, _, V, last, (fun _ _ _ => rfl), trivial, (fun _ h => nomatch h), rest,
    ⟨holds.written (valid_free _ (by decide) _), Or.inl rfl, trivial⟩, trivial⟩

end OpenDoor.copy4
end

#print axioms OpenDoor.copy4.result
