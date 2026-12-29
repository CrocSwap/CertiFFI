module
public import OpenDoor.clear8
public import OpenDoor.clear8.Paths
public import CertiFFI.Card.Entry.CallSafety.SimdReturn
public import CertiFFI.Card.Entry.CallSafety.WorksVectorEnd
public import CertiFFI.Card.Entry.CallSafety.WorksWrite

/-! A struct of 64 bytes is cleared through one vector register: movi v0.4s, #0; stp q0, q0, [x0]; stp q0, q0, [x0, #32]; ret.
`Works` can't be proved for this function, `WorksVector` can: q0 is changed. -/
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
@[expose] public noncomputable section
namespace OpenDoor.clear8
open Claim.Memory Claim.Memory.WriteGen Steps.clear8

theorem rows : Layout.rowsOK listing width = true := by decide +kernel

/-- The struct: 8 numbers of 64 bits. Nothing is asked about its old contents. -/
abbrev fields : List Part := [⟨0, 8, 8, []⟩]
abbrev Eight : Block := ⟨.reg 0, 64, 8, fields, .fill, false, false⟩
def zeros : Contents fields := ((Vector.replicate 8 0 : Vector (BitVec (8 * 8)) 8), ())
def value : State → Ins [Eight] → Rows [] → (Answer.void).Value × Outs [Eight] × Results [] := fun _ _ _ => ((), (zeros, ()), ())
abbrev mine (s : State) : List Area := [⟨true, below s 0, 0⟩, ⟨true, Eight.base s, 64⟩]

variable {plan : AccessPlan} {E : Env} {s : State}
abbrev site (i : Nat) : BitVec 64 := Layout.pc code.pc listing i
abbrev start (s : State) : Simd.Snap := ⟨⟨s.regs.gpr, s.regs.SP_EL0, none, Claim.memory s⟩, Simd.bank s⟩

/-- The first `k` pieces of 16 bytes are 0, q0 is 0, and everything else is as at the start. -/
structure Cleared (s : State) (k : Nat) (x : Simd.Snap) : Prop where
  regs : x.core.g = s.regs.gpr
  sp : x.core.sp = s.regs.SP_EL0
  flags : x.core.fl = none
  zero : IsaWitness.Std.Simd.read x.v 0 = 0#128
  frame : Simd.Frame (Simd.bank s) x.v
  pieces : ∀ i < k, Versions.wordView x.core.V (Eight.base s + BitVec.ofNat 64 (16 * i)) 16 (0 : BitVec (16 * 8))
  others : OthersUnchanged s (mine s) x.core.V
  padding : PaddingKept s Eight x.core.V

theorem covered : ∀ k < 4, coveredBy fields (16 * k) 16 = true := by decide +kernel

/-- One more piece of 16 bytes. -/
theorem Cleared.next {k : Nat} {x : Simd.Snap} (h : Cleared s k x) (fit : k < 4) {p : BitVec 64}
    (place : p = Eight.base s + BitVec.ofNat 64 (16 * k)) : Cleared s (k + 1) (Simd.withStore x .quad 0 p) := by
  subst place
  have data : Simd.storeValue x .quad 0 = (0 : BitVec (16 * 8)) := by
    show (IsaWitness.Std.Simd.read x.v 0).extractLsb' 0 128 = 0#128
    rw [h.zero]
    decide
  have eff : Versions.Effect x.core.V (Simd.withStore x .quad 0 (Eight.base s + BitVec.ofNat 64 (16 * k))).core.V
      (Eight.base s + BitVec.ofNat 64 (16 * k)) 16 := Versions.Effect.ofWord _ _ 16 _
  have new : Versions.wordView (Simd.withStore x .quad 0 (Eight.base s + BitVec.ofNat 64 (16 * k))).core.V
      (Eight.base s + BitVec.ofNat 64 (16 * k)) 16 (0 : BitVec (16 * 8)) := stored_view _ _ 16 data (by decide)
  refine ⟨h.regs, h.sp, h.flags, h.zero, h.frame, ?_, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact Versions.wordView.carry (h.pieces i lt)
        (eff.keep (apart_within (Eight.base s) (size := 64) (by omega) (by omega) (by decide) (Or.inl (by omega))))
    · exact new
  · exact h.others.store (a := ⟨true, Eight.base s, 64⟩) (List.Mem.tail _ (List.Mem.head _)) rfl (by show 16 * k + 16 ≤ 64; omega) eff
  · exact h.padding.store eff (by show 16 * k + 16 ≤ 64; omega) (by decide) (fun _ => covered k fit)

/-- `i` instructions have run, and `k` pieces are cleared. -/
def Reached (plan : AccessPlan) (E : Env) (s : State) (i k : Nat) : Prop :=
  ∃ u x, SimdRecord.Log plan E (InAreas (mine s)) i s u ∧ At E (site i) u ∧ Simd.atSnap s x u ∧ Cleared s k x

theorem Reached.next {i k m : Nat} (r : Reached plan E s i k)
    (step : ∀ x, Cleared s k x → ∃ y, SimdRecord.Contract plan E (InAreas (mine s)) 1 (site i) (site (i + 1)) (Simd.atSnap s x) (Simd.atSnap s y) ∧ Cleared s m y) :
    Reached plan E s (i + 1) m := by
  obtain ⟨u, x, log, here, snap, done⟩ := r
  obtain ⟨y, go, done⟩ := step x done
  obtain ⟨t, more, there, snap⟩ := go u here snap
  exact ⟨t, y, log.append more, there, snap, done⟩

/-- The place of a store, as `paths` writes it. -/
theorem place {k : Nat} {x : Simd.Snap} (h : Cleared s k x) (off : Int) (e : BitVec.ofInt 64 off = BitVec.ofNat 64 (16 * k)) :
    Simd.address x 0 + BitVec.ofInt 64 off = Eight.base s + BitVec.ofNat 64 (16 * k) := by
  rw [e]
  refine congrArg (· + _) ?_
  show baseOf x.core.g x.core.sp 0 = baseOf s.regs.gpr s.regs.SP_EL0 0
  rw [h.regs, h.sp]

/-- One `stp q0, q0`: two pieces. `step` is the theorem that `paths` wrote for it. -/
theorem pair {i k : Nat} {old : Contents fields} (given : BlockGiven Eight E s old) (off : Int) (fit : k + 2 ≤ 4)
    (e : BitVec.ofInt 64 off = BitVec.ofNat 64 (16 * k)) (r : Reached plan E s i k)
    (step : ∀ x : Simd.Snap, SpanAt (InAreas (mine s)) (Simd.address x 0 + BitVec.ofInt 64 off) 32 1 →
      Access.WriteGrant E s (Simd.address x 0 + BitVec.ofInt 64 off) 32 →
      SimdRecord.Contract plan E (InAreas (mine s)) 1 (site i) (site (i + 1)) (Simd.atSnap s x)
        (Simd.atSnap s (Simd.withStore (Simd.withStore x .quad 0 (Simd.address x 0 + BitVec.ofInt 64 off)) .quad 0
          (Simd.address x 0 + BitVec.ofInt 64 off + BitVec.ofNat 64 16)))) : Reached plan E s (i + 1) (k + 2) := by
  refine r.next fun x h => ?_
  have at' := place h off e
  have inside : 16 * k + 32 ≤ 64 := by omega
  refine ⟨_, step x ?_ ?_, (h.next (by omega) at').next (by omega) ?_⟩
  · rw [at']
    exact given.span (all := mine s) (w := true) (off := 16 * k) (n := 32) (al := 1) (List.Mem.tail _ (List.Mem.head _)) inside (by decide) (Nat.mod_one _)
  · rw [at']
    exact (given.write (by decide)).sub (16 * k) 32 inside
  · rw [at', BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl

theorem whole {old : Contents fields} (l : Layout.Placed plan E code.pc listing width) (good : E.Safe) (det : CodeDet E.code)
    (enter : At E (site 0) s) (enabled : Simd.Enabled s) (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret)
    (given : BlockGiven Eight E s old) :
    ∃ t, SimdRecord.Log plan E (InAreas (mine s)) 4 s t ∧ t.regs._PC = E.ret ∧ Simd.Frame (Simd.bank s) (Simd.bank t) ∧ Simd.Enabled t ∧
      ∃ V, atState s s.regs.gpr s.regs.SP_EL0 none V t ∧ OthersUnchanged s (mine s) V ∧ BlockHolds s Eight V zeros := by
  -- movi v0.4s, #0
  have r1 : Reached plan E s 1 0 := by
    obtain ⟨u, log, at1, snap⟩ := vector0.step (img := image) l good det s (InAreas (mine s)) (start s) s enter ⟨startSnap s, rfl, enabled⟩
    refine ⟨u, _, log, at1, snap, rfl, rfl, rfl, ?_, ?_, fun _ h => absurd h (Nat.not_lt_zero _), OthersUnchanged.start s _, PaddingKept.start s _⟩
    · show IsaWitness.Std.Simd.read (IsaWitness.Std.Simd.put (Simd.bank s) 0 ((0x0#128).zeroExtend 128)) 0 = 0#128
      rw [IsaWitness.Std.Simd.read_put]
      decide
    · exact (Simd.Frame.refl _).put 0 _ (fun l h => absurd (And.intro l h) (by decide))
  -- the two pairs of stores
  have r2 := pair given 0 (by decide) (by decide) r1 fun x => vector1.step (img := image) l good det s _ x
  have r3 := pair given 32 (by decide) (by decide) r2 fun x => vector2.step (img := image) l good det s _ x
  obtain ⟨u, ⟨⟨g, sp, fl, V⟩, v⟩, log, at3, snap, done⟩ := r3
  obtain ⟨rfl, rfl, rfl, _, frame, pieces, rest, pad⟩ := done
  have holds : BlockHolds s Eight V zeros := by
    refine ⟨⟨fun i hi => ?_, trivial⟩, pad⟩
    have small : i < 8 := hi
    have piece := (pieces (i / 2) (by omega)).lane (8 * (i % 2)) 8 (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * (i / 2) + 8 * (i % 2) = 0 + 8 * i by omega] at piece
    have zero : (0 : BitVec (16 * 8)).extractLsb' (8 * (8 * (i % 2))) (8 * 8) = zeros.1[i]'hi := by
      show _ = (Vector.replicate 8 (0 : BitVec (8 * 8)))[i]
      rw [Vector.getElem_replicate]
      exact BitVec.extractLsb'_zero
    rwa [zero] at piece
  obtain ⟨t, log', stop, kept, still, W, post⟩ := SimdRecord.finish (i := 3) (Q := fun t => ∃ V, atState s s.regs.gpr s.regs.SP_EL0 none V t ∧
      OthersUnchanged s (mine s) V ∧ BlockHolds s Eight V zeros) l good det (by decide +kernel) at3 snap log low lr rfl frame
    (fun _ h => ⟨_, h, rest, holds⟩)
  exact ⟨t, log', stop, kept, still, W, post⟩

/-- Four instructions, and afterwards all 64 bytes are 0. -/
theorem result : WorksVector code [] [Eight] [] [] [] false 0 .void [] (fun _ _ _ => True) (fun _ _ _ => 0) (some fun _ _ _ => 4) value := by
  intro plan E s loaded good det enter _ xs given ys _ _ n all _ _ enabled low lr
  obtain ⟨t, log, stop, frame, still, V, last, rest, holds⟩ := whole loaded good det enter enabled low lr given.1
  exact ⟨4, t, (fun _ h => Option.some.inj h), log, stop, frame, still, _, V, last, (fun _ _ _ => rfl), trivial, (fun _ h => nomatch h), rest,
    ⟨holds.written (valid_free _ (by decide) _), trivial⟩, trivial⟩

/-- Every run without interruption ends so, not only one. -/
theorem every_run : type_of% (WorksVector.always result) := WorksVector.always result

end OpenDoor.clear8
end

#print axioms OpenDoor.clear8.result
#print axioms OpenDoor.clear8.every_run
