module
public import OpenDoor.jump_first.Paths
public import OpenDoor.jump_first.Memory
public import OpenDoor.clear_first.Proof
public import CertiFFI.Card.Entry.CallSafety.JointData
public import CertiFFI.Card.Entry.CallSafety.JointJumpArrays
@[expose] public noncomputable section
namespace OpenDoor.jump_first
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Joint IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
open Steps.jump_first
/-- As the function into which this one jumps. -/
def model (m : Mem) (_ : BitVec 64) : Mem := { m with d := m.d.set 0 0#64 }
variable {E : Env} {s v : State}
abbrev Entered (E : Env) (s v : State) : Prop :=
  PathCall.Entry E (Layout.pc OpenDoor.clear_first.code.pc OpenDoor.clear_first.code.text 0) (E.ret - 4#64) s (PathCall.noFlags (initial s)) v
abbrev rest (s : State) (zs : List (BitVec 64)) : List Area := [⟨true, dArray.place.address s, 8 * zs.length⟩]
/-- The whole array goes on in x0. -/
theorem hand {zs : List (BitVec 64)} (given : ArrayGiven dArray E s zs) :
    HandRow E s (rest s zs) (fun out => out.g = s.regs.gpr) dArray 0 .update 0 zs :=
  ⟨by decide, given, .inr rfl, fun _ => by decide, rfl, fun out h => by rw [h]; rfl⟩

theorem result : Works code [OpenDoor.clear_first.code] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) := by
  intro plan E s loaded good det start _ xs given ys supply _ n all lent apart low lr
  have l : Loaded image plan E := loaded.1
  obtain ⟨zs, ⟨⟩⟩ := ys
  have h := hand supply.1
  have count : (Claim.arg 64 s 1).toNat = zs.length := supply.1.count
  obtain ⟨v, d, w, k, enter, ⟨path, log, stop⟩, snap, left⟩ :=
    PathCall.jumpWorksAll (i := 0) (base := code.pc) (t := listing) (scope := InAreas all) l good det (f := OpenDoor.clear_first.code) (reaches := []) loaded.2
      (by decide) (by decide +kernel) OpenDoor.clear_first.result (by decide) start (startSnap s) lr low () (zs, ()) (fs := []) (next := 0#64)
      (fun v enter => ⟨fun _ h => (nomatch h), trivial,
        ⟨h.pass rfl enter (ArrayHolds.start supply.1 (.inr rfl)) (by show (Claim.arg 64 v 1).toNat = _; rw [enter.argAt (r := 1) (by decide) 64]; exact count), trivial⟩,
        trivial, fun no => absurd rfl no, fun i j hi hj lt => by
          have two : j < 2 := hj
          obtain rfl : i = 0 := by omega
          exact Or.inr (Or.inl fun _ _ => Nat.zero_le _)⟩)
      (fun v enter q near => by
        obtain ⟨a, mem, b⟩ := near
        rcases List.mem_cons.mp mem with rfl | mem
        · obtain ⟨j, hj, _⟩ := b; exact absurd hj (Nat.not_lt_zero _)
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨_, List.Mem.tail _ (List.Mem.head _), (h.start rfl enter) ▸ b⟩
        · exact absurd mem List.not_mem_nil)
  have regs (j : Nat) (hj : j < 31) (from18 : 18 ≤ j) : w.g[j] = s.regs.gpr[j] := by
    by_cases a : j = 30
    · subst a; exact left.link.trans ((PathCall.back4 _).trans lr.symm)
    exact left.saved j hj from18 a (fun h => nomatch h)
  have others : OthersUnchanged s all w.V := by
    refine fun q far => left.others q fun a mem written b => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨j, hj, _⟩ := b; exact absurd hj (Nat.not_lt_zero _)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact far _ (List.Mem.tail _ (List.Mem.head _)) rfl ((h.start rfl enter) ▸ b)
    · exact absurd mem List.not_mem_nil
  obtain ⟨V, eq, _, after, _⟩ := left.written
  have new := h.after rfl enter rfl eq after
  exact ⟨_, d, path, log, stop, _, w.V, ⟨snap.1, snap.2.1, snap.2.2.1.trans left.sp, trivial, snap.2.2.2.2⟩, regs, trivial, (fun _ h => nomatch h),
    others, trivial, ⟨new.length, new.words⟩, trivial⟩
end OpenDoor.jump_first
end
